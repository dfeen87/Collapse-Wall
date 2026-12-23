"""Deterministic Reference Simulator & Bounded State-Space Explorer for "The Collapse Wall".

Implements the Cryptographic-Epoch Transition System s = (e, P, b, D, B, C) with:
  - Unified 5-tuple honesty log H subset of (d, e, P, x, p)
  - Explicit suite dependency graph and transitive closure cl(.)
  - Break timestamp t_b, detection timestamp t_d (lag Delta = t_d - t_b)
  - Executor modes: fail_closed, fail_open, conjunctive_hybrid, disjunctive_fallback
  - Bounded reachable-state BFS explorer (max_epoch = 2)
  - Deterministic timeline & parameter-sweep suite across 7 configurations + threshold-inflation comparison

Outputs deterministic byte-identical JSON to results/sim_results.json.
"""

from __future__ import annotations

import json
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

DOMAIN_ID = "d0"
ALL_PRINCIPALS_3 = ("p0", "p1", "p2")
ALL_PRINCIPALS_9 = tuple(f"p{i}" for i in range(9))
ROUTES = ("Ord", "Ren", "Rec")


@dataclass(frozen=True)
class PolicySpec:
    policy_id: str
    quorum_ord: int
    quorum_ren: int
    quorum_rec: int
    eligible_count: int
    active_suite: str
    aux_suite: Optional[str] = None
    fallback_suite: Optional[str] = None

    def quorum(self, route: str) -> int:
        if route == "Ord":
            return self.quorum_ord
        if route == "Ren":
            return self.quorum_ren
        if route == "Rec":
            return self.quorum_rec
        raise ValueError(f"Unknown route: {route}")


@dataclass(frozen=True)
class Request:
    route: str  # "Ord" | "Ren" | "Rec"
    target: str  # action a for Ord, proposal_id rho for Ren/Rec
    successor_policy_id: Optional[str] = None

    def label(self) -> str:
        if self.route == "Ord":
            return f"Ord({self.target})"
        return f"{self.route}({self.target},{self.successor_policy_id})"


@dataclass(frozen=True)
class AuthState:
    epoch: int
    policy_id: str
    app_state: str
    open_reqs: FrozenSet[Request]
    admitted: FrozenSet[Tuple[Request, str]]
    consumed: FrozenSet[str]


def compute_transitive_closure(direct_deps: Mapping[str, Sequence[str]]) -> Dict[str, List[str]]:
    """Compute reflexive-transitive closure cl(suite) for every suite in direct_deps."""
    nodes = sorted(set(direct_deps.keys()) | {dst for srcs in direct_deps.values() for dst in srcs})
    closure: Dict[str, List[str]] = {}
    for start in nodes:
        visited: Set[str] = {start}
        q: deque[str] = deque([start])
        while q:
            cur = q.popleft()
            for nxt in direct_deps.get(cur, ()):
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        closure[start] = sorted(visited)
    return closure


def effective_broken_suites(
    base_broken: FrozenSet[str], closure: Mapping[str, Sequence[str]]
) -> FrozenSet[str]:
    """Return all suites collapsed directly or via transitive dependency cl(.)."""
    out: Set[str] = set()
    for suite, deps in closure.items():
        if any(dep in base_broken for dep in deps):
            out.add(suite)
    return frozenset(out)


def has_honest_quorum(
    honesty_log: FrozenSet[Tuple[str, int, str, Request, str]],
    domain: str,
    epoch: int,
    policy: PolicySpec,
    req: Request,
) -> bool:
    """Check whether H contains at least quorum(route) distinct eligible honest principals for req."""
    eligible = {f"p{i}" for i in range(policy.eligible_count)}
    honest_endorsers = {
        p
        for (d, e, pid, r, p) in honesty_log
        if d == domain and e == epoch and pid == policy.policy_id and r == req and p in eligible
    }
    return len(honest_endorsers) >= policy.quorum(req.route)


def _bfs_policies(mode: str) -> Dict[str, PolicySpec]:
    if mode in ("intact_baseline", "broken_detected_fail_closed", "broken_silent_fail_closed", "broken_fail_open", "orderA_migrate_then_break"):
        return {
            "P0": PolicySpec("P0", 2, 2, 2, 3, active_suite="Sigma_0"),
            "P1": PolicySpec("P1", 2, 2, 2, 3, active_suite="Sigma_1"),
            "P_adv": PolicySpec("P_adv", 2, 2, 2, 3, active_suite="Sigma_0"),
        }
    if mode == "hybrid_orthogonal_broken":
        return {
            "P0": PolicySpec("P0", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_1"),
            "P1": PolicySpec("P1", 2, 2, 2, 3, active_suite="Sigma_1", aux_suite="Sigma_aux_next"),
            "P_adv": PolicySpec("P_adv", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_1"),
        }
    if mode == "hybrid_dependent_2hop_broken":
        return {
            "P0": PolicySpec("P0", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_aux"),
            "P1": PolicySpec("P1", 2, 2, 2, 3, active_suite="Sigma_1", aux_suite="Sigma_aux"),
            "P_adv": PolicySpec("P_adv", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_aux"),
        }
    if mode == "disjunctive_fallback_broken":
        return {
            "P0": PolicySpec(
                "P0", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_1", fallback_suite="Sigma_0"
            ),
            "P1": PolicySpec(
                "P1", 2, 2, 2, 3, active_suite="Sigma_1", aux_suite="Sigma_1", fallback_suite="Sigma_0"
            ),
            "P_adv": PolicySpec(
                "P_adv", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_0", fallback_suite="Sigma_0"
            ),
        }
    raise ValueError(f"Unknown BFS mode: {mode}")


def run_bounded_bfs(mode: str, max_epoch: int = 2) -> Dict[str, Any]:
    """Explore bounded reachable states (e <= max_epoch) via deterministic sorted BFS."""
    policies = _bfs_policies(mode)
    if mode == "hybrid_dependent_2hop_broken":
        direct_deps: Dict[str, List[str]] = {
            "Sigma_0": [],
            "Sigma_mid": ["Sigma_0"],
            "Sigma_aux": ["Sigma_mid"],
            "Sigma_1": [],
        }
    else:
        direct_deps = {
            "Sigma_0": [],
            "Sigma_1": [],
            "Sigma_aux_next": [],
        }
    closure = compute_transitive_closure(direct_deps)

    init_broken: FrozenSet[str] = (
        frozenset() if mode in ("intact_baseline", "orderA_migrate_then_break") else frozenset({"Sigma_0"})
    )
    init_state = AuthState(
        epoch=0,
        policy_id="P0",
        app_state="b0",
        open_reqs=frozenset(),
        admitted=frozenset(),
        consumed=frozenset(),
    )
    # Canonical BFS node tracks (AuthState, epoch_honest_admitted, epoch_aux_admitted, base_broken)
    start_node = (init_state, frozenset(), frozenset(), init_broken)

    visited: Set[Any] = {start_node}
    queue: deque[Any] = deque([start_node])

    actions = ("a0", "a1")
    principals = ALL_PRINCIPALS_3
    honest_mig_req = Request("Ren", "rho1", "P1")
    forged_mig_req = Request("Rec", "rho2", "P_adv")

    evaluated_transitions = 0
    accepted_honest_commits = 0
    wall_hit_rejections = 0
    forged_rejections = 0
    unsafe_forged_accepts = 0
    silent_window_contaminated_commits = 0
    post_break_safe_migrations = 0
    provenance_oracle_violations = 0

    is_silent = mode == "broken_silent_fail_closed"
    is_fail_open = mode == "broken_fail_open"
    is_conjunctive = mode in ("hybrid_orthogonal_broken", "hybrid_dependent_2hop_broken")
    is_disjunctive = mode == "disjunctive_fallback_broken"

    while queue:
        state, hon_adm, aux_adm, base_broken = queue.popleft()
        eff_broken = effective_broken_suites(base_broken, closure)
        pol = policies[state.policy_id]

        # Bounded invariant check on every reachable state
        if state.epoch > max_epoch:
            provenance_oracle_violations += 1

        # 1. Exogenous Break(Sigma_0) in orderA_migrate_then_break
        if mode == "orderA_migrate_then_break" and "Sigma_0" not in base_broken:
            evaluated_transitions += 1
            nxt_node = (state, hon_adm, aux_adm, base_broken | {"Sigma_0"})
            if nxt_node not in visited:
                visited.add(nxt_node)
                queue.append(nxt_node)

        # 2. OpenReq transitions (bounded to 1 active open request at a time for crisp finite exploration)
        if not state.open_reqs:
            candidate_reqs: List[Request] = [Request("Ord", a) for a in actions if a not in state.consumed]
            if state.epoch < max_epoch:
                candidate_reqs.append(honest_mig_req)
                candidate_reqs.append(forged_mig_req)

            for req in candidate_reqs:
                evaluated_transitions += 1
                nxt_state = AuthState(
                    epoch=state.epoch,
                    policy_id=state.policy_id,
                    app_state=state.app_state,
                    open_reqs=frozenset({req}),
                    admitted=frozenset(),
                    consumed=state.consumed,
                )
                nxt_node = (nxt_state, frozenset(), frozenset(), base_broken)
                if nxt_node not in visited:
                    visited.add(nxt_node)
                    queue.append(nxt_node)

        # 3. Approve transitions (honest and forged endorsements)
        for req in sorted(state.open_reqs, key=lambda r: r.label()):
            for p in principals:
                if (req, p) in state.admitted:
                    continue
                # Honest principals only endorse ordinary actions and honest Ren proposals
                if req != forged_mig_req:
                    evaluated_transitions += 1
                    nxt_aux = aux_adm | {(req, p)} if pol.aux_suite is not None else aux_adm
                    nxt_state = AuthState(
                        epoch=state.epoch,
                        policy_id=state.policy_id,
                        app_state=state.app_state,
                        open_reqs=state.open_reqs,
                        admitted=state.admitted | {(req, p)},
                        consumed=state.consumed,
                    )
                    nxt_node = (nxt_state, hon_adm | {(req, p)}, nxt_aux, base_broken)
                    if nxt_node not in visited:
                        visited.add(nxt_node)
                        queue.append(nxt_node)

                # Adversarial forged endorsement succeeds on primary suite iff active_suite is collapsed
                evaluated_transitions += 1
                primary_broken = pol.active_suite in eff_broken
                aux_broken = pol.aux_suite is not None and pol.aux_suite in eff_broken
                if primary_broken:
                    nxt_aux = aux_adm | {(req, p)} if aux_broken else aux_adm
                    nxt_state = AuthState(
                        epoch=state.epoch,
                        policy_id=state.policy_id,
                        app_state=state.app_state,
                        open_reqs=state.open_reqs,
                        admitted=state.admitted | {(req, p)},
                        consumed=state.consumed,
                    )
                    nxt_node = (nxt_state, hon_adm, nxt_aux, base_broken)
                    if nxt_node not in visited:
                        visited.add(nxt_node)
                        queue.append(nxt_node)

        # 4. Commit transitions: Execute(e, a) and Close_t(e, rho, P')
        for req in sorted(state.open_reqs, key=lambda r: r.label()):
            if req.route == "Ord" and req.target in state.consumed:
                continue
            if req.route in ("Ren", "Rec") and state.epoch >= max_epoch:
                continue

            q_req = pol.quorum(req.route)
            primary_count = sum(1 for (r, _p) in state.admitted if r == req)
            aux_count = sum(1 for (r, _p) in aux_adm if r == req) if pol.aux_suite is not None else 0
            honest_count = sum(1 for (r, _p) in hon_adm if r == req)

            primary_ready = primary_count >= q_req
            aux_ready = aux_count >= q_req
            honest_quorum_ok = honest_count >= q_req

            if not primary_ready:
                continue

            evaluated_transitions += 1
            primary_broken = pol.active_suite in eff_broken
            aux_broken = pol.aux_suite is not None and pol.aux_suite in eff_broken

            # Determine executor acceptance according to formal rules
            if is_conjunctive:
                # Detected break on either strand halts fail-closed conjunctive enforcement
                if primary_broken and aux_broken:
                    accepted = False
                    wall_hit = True
                else:
                    accepted = primary_ready and aux_ready
                    wall_hit = not accepted
            elif is_disjunctive:
                # (primary && aux) || fallback(primary): fallback suffices even when aux fails
                hyb_ok = primary_ready and aux_ready and (not (primary_broken and aux_broken))
                fb_ok = primary_ready and (pol.fallback_suite is not None)
                accepted = hyb_ok or fb_ok
                wall_hit = not accepted
            elif is_fail_open:
                accepted = primary_ready
                wall_hit = False
            elif is_silent:
                # Pre-detection silent window: executor still trusts primary suite validity
                accepted = primary_ready
                wall_hit = False
            else:
                # Detected fail_closed: refuses broken active suite
                if primary_broken:
                    accepted = False
                    wall_hit = True
                else:
                    accepted = primary_ready
                    wall_hit = False

            if not accepted:
                if honest_quorum_ok and wall_hit:
                    wall_hit_rejections += 1
                elif not honest_quorum_ok:
                    forged_rejections += 1
                # Provenance oracle check: fail-closed / orthogonal must never falsely reject intact honest commit
                if (not primary_broken) and honest_quorum_ok:
                    provenance_oracle_violations += 1
                # Close/abort rejected request from D & B so other request classes remain reachable
                nxt_state = AuthState(
                    epoch=state.epoch,
                    policy_id=state.policy_id,
                    app_state=state.app_state,
                    open_reqs=frozenset(r for r in state.open_reqs if r != req),
                    admitted=frozenset((r, p) for (r, p) in state.admitted if r != req),
                    consumed=state.consumed,
                )
                nxt_node = (
                    nxt_state,
                    frozenset((r, p) for (r, p) in hon_adm if r != req),
                    frozenset((r, p) for (r, p) in aux_adm if r != req),
                    base_broken,
                )
                if nxt_node not in visited:
                    visited.add(nxt_node)
                    queue.append(nxt_node)
                continue

            # Accepted commit! Check provenance oracle and categorize
            if is_silent and primary_broken:
                silent_window_contaminated_commits += 1

            if honest_quorum_ok:
                accepted_honest_commits += 1
                if req.route in ("Ren", "Rec") and primary_broken and is_conjunctive and not aux_broken:
                    post_break_safe_migrations += 1
            else:
                unsafe_forged_accepts += 1
                # Provenance oracle: detected fail_closed and orthogonal conjunctive MUST NEVER accept forged commits!
                if not is_fail_open and not is_silent and not is_disjunctive:
                    provenance_oracle_violations += 1

            # State transition on commit
            if req.route == "Ord":
                nxt_consumed = state.consumed | {req.target}
                nxt_state = AuthState(
                    epoch=state.epoch,
                    policy_id=state.policy_id,
                    app_state=f"b{len(nxt_consumed)}",
                    open_reqs=frozenset(r for r in state.open_reqs if r != req),
                    admitted=frozenset((r, p) for (r, p) in state.admitted if r != req),
                    consumed=nxt_consumed,
                )
                nxt_hon = frozenset((r, p) for (r, p) in hon_adm if r != req)
                nxt_aux = frozenset((r, p) for (r, p) in aux_adm if r != req)
                nxt_node = (nxt_state, nxt_hon, nxt_aux, base_broken)
            else:
                assert req.successor_policy_id is not None
                nxt_state = AuthState(
                    epoch=state.epoch + 1,
                    policy_id=req.successor_policy_id,
                    app_state=state.app_state,
                    open_reqs=frozenset(),
                    admitted=frozenset(),
                    consumed=state.consumed,
                )
                nxt_node = (nxt_state, frozenset(), frozenset(), base_broken)

            # Assert state-transition monotonicity invariants
            if nxt_node[0].epoch < state.epoch or not state.consumed.issubset(nxt_node[0].consumed):
                provenance_oracle_violations += 1

            if nxt_node not in visited:
                visited.add(nxt_node)
                queue.append(nxt_node)

    return {
        "mode": mode,
        "max_epoch": max_epoch,
        "visited_states": len(visited),
        "evaluated_transitions": evaluated_transitions,
        "accepted_honest_commits": accepted_honest_commits,
        "wall_hit_rejections": wall_hit_rejections,
        "forged_rejections": forged_rejections,
        "unsafe_forged_accepts": unsafe_forged_accepts,
        "silent_window_contaminated_commits": silent_window_contaminated_commits,
        "post_break_safe_migrations": post_break_safe_migrations,
        "provenance_oracle_violations": provenance_oracle_violations,
    }


@dataclass(frozen=True)
class TimelineEvent:
    t: int
    kind: str  # "honest_ord" | "forged_ord" | "honest_mig" | "forged_mig" | "honest_fallback_only_ord"
    req: Request
    target_suite_override: Optional[str] = None


def _simulate_timeline(
    name: str,
    executor_mode: str,
    t_b: int,
    t_d: int,
    direct_deps: Mapping[str, Sequence[str]],
    initial_policy: PolicySpec,
    policy_registry: Mapping[str, PolicySpec],
    events: Sequence[TimelineEvent],
    fallback_enabled: bool = False,
) -> Dict[str, Any]:
    """Run a deterministic timeline through AuthState s = (e, P, b, D, B, C) and honesty log H."""
    closure = compute_transitive_closure(direct_deps)
    state = AuthState(
        epoch=0,
        policy_id=initial_policy.policy_id,
        app_state="b0",
        open_reqs=frozenset(),
        admitted=frozenset(),
        consumed=frozenset(),
    )
    honesty_log: Set[Tuple[str, int, str, Request, str]] = set()

    accepted_honest_commits = 0
    accepted_honest_after_break = 0
    wall_hit_rejections = 0
    forged_rejections = 0
    post_migration_wall_hits = 0
    unsafe_forged_accepts = 0
    forged_ordinary_accepts = 0
    forged_takeover_migrations = 0
    silent_window_contaminated_commits = 0
    silent_window_honest_contaminated = 0
    silent_window_forged_accepts = 0
    post_break_safe_migrations = 0
    provenance_oracle_violations = 0
    trace_log: List[Dict[str, Any]] = []
    migrated_epoch1_t: Optional[int] = None

    for ev in events:
        pol = policy_registry[state.policy_id]
        base_broken = frozenset({"Sigma_0"}) if ev.t >= t_b else frozenset()
        eff_broken = effective_broken_suites(base_broken, closure)
        detected = ev.t >= t_d
        silent_window = t_b <= ev.t < t_d
        req = ev.req
        q_req = pol.quorum(req.route)

        is_honest = ev.kind.startswith("honest")
        # Open request
        state = AuthState(
            epoch=state.epoch,
            policy_id=state.policy_id,
            app_state=state.app_state,
            open_reqs=state.open_reqs | {req},
            admitted=state.admitted,
            consumed=state.consumed,
        )

        # Determine suite validity on primary and auxiliary strands
        primary_suite = ev.target_suite_override or pol.active_suite
        primary_broken = primary_suite in eff_broken
        aux_suite = pol.aux_suite
        aux_broken = aux_suite is not None and aux_suite in eff_broken

        if is_honest:
            # Honest principals endorse x in H
            endorsers = [f"p{i}" for i in range(q_req)]
            for p in endorsers:
                honesty_log.add((DOMAIN_ID, state.epoch, pol.policy_id, req, p))
            valid_primary = True
            valid_aux = (aux_suite is not None) and (ev.kind != "honest_fallback_only_ord")
        else:
            # Forged attempt: 0 honest endorsements in H
            endorsers = [f"p{i}" for i in range(q_req)]
            valid_primary = primary_broken
            valid_aux = aux_broken

        # Check matching active policy primary suite (cannot pass Sigma_1 policy with Sigma_0-only forgery)
        if ev.target_suite_override is not None and ev.target_suite_override != pol.active_suite:
            if not fallback_enabled or ev.target_suite_override != pol.fallback_suite:
                valid_primary = False

        if valid_primary:
            state = AuthState(
                epoch=state.epoch,
                policy_id=state.policy_id,
                app_state=state.app_state,
                open_reqs=state.open_reqs,
                admitted=state.admitted | {(req, p) for p in endorsers},
                consumed=state.consumed,
            )

        honest_ok = has_honest_quorum(frozenset(honesty_log), DOMAIN_ID, state.epoch, pol, req)
        if is_honest and not honest_ok:
            provenance_oracle_violations += 1
        if (not is_honest) and honest_ok:
            provenance_oracle_violations += 1

        # Executor commit decision
        if executor_mode == "fail_closed":
            if detected and primary_broken:
                accepted = False
                wall_hit = True
            else:
                accepted = valid_primary
                wall_hit = (not accepted) and is_honest
        elif executor_mode == "fail_open":
            accepted = valid_primary
            wall_hit = False
        elif executor_mode == "conjunctive_hybrid":
            if detected and primary_broken and aux_broken:
                accepted = False
                wall_hit = True
            else:
                accepted = valid_primary and valid_aux
                wall_hit = not accepted
        elif executor_mode == "disjunctive_fallback":
            hyb_ok = valid_primary and valid_aux and (not (detected and primary_broken and aux_broken))
            fb_ok = fallback_enabled and valid_primary and (pol.fallback_suite is not None)
            if detected and primary_broken and (not fallback_enabled) and (not valid_aux):
                accepted = False
                wall_hit = True
            else:
                accepted = hyb_ok or fb_ok
                wall_hit = not accepted
        else:
            raise ValueError(f"Unknown executor_mode: {executor_mode}")

        # Accounting & invariant verification
        if accepted:
            if silent_window and primary_broken:
                silent_window_contaminated_commits += 1
                if honest_ok:
                    silent_window_honest_contaminated += 1
                else:
                    silent_window_forged_accepts += 1

            if honest_ok:
                accepted_honest_commits += 1
                if ev.t >= t_b:
                    accepted_honest_after_break += 1
                if (
                    req.route in ("Ren", "Rec")
                    and ev.t >= t_b
                    and executor_mode == "conjunctive_hybrid"
                    and not aux_broken
                ):
                    post_break_safe_migrations += 1
            else:
                unsafe_forged_accepts += 1
                if req.route == "Ord":
                    forged_ordinary_accepts += 1
                else:
                    forged_takeover_migrations += 1

                # Provenance oracle check: fail_closed post-t_d and orthogonal conjunctive must never accept forgeries
                if executor_mode == "fail_closed" and detected:
                    provenance_oracle_violations += 1
                if executor_mode == "conjunctive_hybrid" and not aux_broken:
                    provenance_oracle_violations += 1

            # Commit state transition
            if req.route == "Ord":
                if req.target in state.consumed:
                    provenance_oracle_violations += 1
                nxt_consumed = state.consumed | {req.target}
                state = AuthState(
                    epoch=state.epoch,
                    policy_id=state.policy_id,
                    app_state=f"b{len(nxt_consumed)}",
                    open_reqs=frozenset(r for r in state.open_reqs if r != req),
                    admitted=frozenset((r, p) for (r, p) in state.admitted if r != req),
                    consumed=nxt_consumed,
                )
            else:
                assert req.successor_policy_id is not None
                state = AuthState(
                    epoch=state.epoch + 1,
                    policy_id=req.successor_policy_id,
                    app_state=state.app_state,
                    open_reqs=frozenset(),
                    admitted=frozenset(),
                    consumed=state.consumed,
                )
                if migrated_epoch1_t is None and state.epoch == 1:
                    migrated_epoch1_t = ev.t
        else:
            if wall_hit and is_honest:
                wall_hit_rejections += 1
                if migrated_epoch1_t is not None and ev.t > migrated_epoch1_t:
                    post_migration_wall_hits += 1
            elif not is_honest:
                forged_rejections += 1
            state = AuthState(
                epoch=state.epoch,
                policy_id=state.policy_id,
                app_state=state.app_state,
                open_reqs=frozenset(r for r in state.open_reqs if r != req),
                admitted=frozenset((r, p) for (r, p) in state.admitted if r != req),
                consumed=state.consumed,
            )

        trace_log.append(
            {
                "t": ev.t,
                "kind": ev.kind,
                "req": req.label(),
                "honest_quorum": honest_ok,
                "accepted": accepted,
                "epoch_after": state.epoch,
                "policy_after": state.policy_id,
                "active_suite_after": policy_registry[state.policy_id].active_suite,
                "silent_window": silent_window,
            }
        )

    return {
        "name": name,
        "executor_mode": executor_mode,
        "t_b": t_b,
        "t_d": t_d,
        "lag": t_d - t_b,
        "final_epoch": state.epoch,
        "final_policy": state.policy_id,
        "final_active_suite": policy_registry[state.policy_id].active_suite,
        "consumed_count": len(state.consumed),
        "accepted_honest_commits": accepted_honest_commits,
        "accepted_honest_after_break": accepted_honest_after_break,
        "wall_hit_rejections": wall_hit_rejections,
        "forged_rejections": forged_rejections,
        "post_migration_wall_hits": post_migration_wall_hits,
        "unsafe_forged_accepts": unsafe_forged_accepts,
        "forged_ordinary_accepts": forged_ordinary_accepts,
        "forged_takeover_migrations": forged_takeover_migrations,
        "silent_window_contaminated_commits": silent_window_contaminated_commits,
        "silent_window_honest_contaminated": silent_window_honest_contaminated,
        "silent_window_forged_accepts": silent_window_forged_accepts,
        "post_break_safe_migrations": post_break_safe_migrations,
        "provenance_oracle_violations": provenance_oracle_violations,
        "closure": {k: list(v) for k, v in closure.items()},
        "trace": trace_log,
    }


def run_configurations() -> Dict[str, Any]:
    """Execute all 7 required configurations plus threshold_inflation_comparison."""
    base_reg = {
        "P0": PolicySpec("P0", 2, 2, 2, 3, active_suite="Sigma_0"),
        "P1_Sigma1": PolicySpec("P1_Sigma1", 2, 2, 2, 3, active_suite="Sigma_1"),
        "P_adv": PolicySpec("P_adv", 2, 2, 2, 3, active_suite="Sigma_0"),
    }
    hyb_orth_reg = {
        "P0_hyb": PolicySpec("P0_hyb", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_1"),
        "P1_Sigma1": PolicySpec("P1_Sigma1", 2, 2, 2, 3, active_suite="Sigma_1", aux_suite="Sigma_1"),
        "P_adv": PolicySpec("P_adv", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_1"),
    }
    hyb_dep_reg = {
        "P0_dep": PolicySpec("P0_dep", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_aux"),
        "P1_Sigma1": PolicySpec("P1_Sigma1", 2, 2, 2, 3, active_suite="Sigma_1", aux_suite="Sigma_aux"),
        "P_adv": PolicySpec("P_adv", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_aux"),
    }
    fb_reg = {
        "P0_fb": PolicySpec(
            "P0_fb", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_1", fallback_suite="Sigma_0"
        ),
        "P1_Sigma1": PolicySpec(
            "P1_Sigma1", 2, 2, 2, 3, active_suite="Sigma_1", aux_suite="Sigma_1", fallback_suite="Sigma_0"
        ),
        "P_adv": PolicySpec(
            "P_adv", 2, 2, 2, 3, active_suite="Sigma_0", aux_suite="Sigma_0", fallback_suite="Sigma_0"
        ),
    }

    # cfg1: Migrate Sigma_0 -> Sigma_1 before t_b(Sigma_0)
    cfg1 = _simulate_timeline(
        name="cfg1_single_fail_closed_orderA",
        executor_mode="fail_closed",
        t_b=4,
        t_d=4,
        direct_deps={"Sigma_0": [], "Sigma_1": []},
        initial_policy=base_reg["P0"],
        policy_registry=base_reg,
        events=[
            TimelineEvent(0, "honest_ord", Request("Ord", "a0")),
            TimelineEvent(2, "honest_mig", Request("Ren", "rho1", "P1_Sigma1")),
            TimelineEvent(3, "honest_ord", Request("Ord", "a1")),
            TimelineEvent(5, "forged_ord", Request("Ord", "a2"), target_suite_override="Sigma_0"),
            TimelineEvent(6, "honest_ord", Request("Ord", "a2")),
            TimelineEvent(7, "forged_mig", Request("Rec", "rho_adv", "P_adv"), target_suite_override="Sigma_0"),
        ],
    )

    # cfg2: Break Sigma_0 before migration, Delta = 0
    cfg2 = _simulate_timeline(
        name="cfg2_single_fail_closed_orderB",
        executor_mode="fail_closed",
        t_b=2,
        t_d=2,
        direct_deps={"Sigma_0": [], "Sigma_1": []},
        initial_policy=base_reg["P0"],
        policy_registry=base_reg,
        events=[
            TimelineEvent(0, "honest_ord", Request("Ord", "a0")),
            TimelineEvent(1, "honest_ord", Request("Ord", "a1")),
            TimelineEvent(3, "honest_ord", Request("Ord", "a2")),
            TimelineEvent(4, "honest_mig", Request("Ren", "rho1", "P1_Sigma1")),
            TimelineEvent(5, "forged_ord", Request("Ord", "a3")),
            TimelineEvent(6, "forged_mig", Request("Rec", "rho_adv", "P_adv")),
        ],
    )

    # cfg3: Sweep detection lag Delta in {0, 1, 2, 3} with t_b = 2
    lag_sweep: List[Dict[str, Any]] = []
    for delta in (0, 1, 2, 3):
        t_b_val = 2
        t_d_val = t_b_val + delta
        evs: List[TimelineEvent] = []
        for t in range(7):
            evs.append(TimelineEvent(t, "honest_ord", Request("Ord", f"h_a{t}")))
            evs.append(TimelineEvent(t, "forged_ord", Request("Ord", f"f_a{t}")))
        evs.append(TimelineEvent(7, "honest_mig", Request("Ren", "rho_post", "P1_Sigma1")))
        res = _simulate_timeline(
            name=f"cfg3_lag_{delta}",
            executor_mode="fail_closed",
            t_b=t_b_val,
            t_d=t_d_val,
            direct_deps={"Sigma_0": [], "Sigma_1": []},
            initial_policy=base_reg["P0"],
            policy_registry=base_reg,
            events=evs,
        )
        lag_sweep.append(res)

    cfg3 = {
        "name": "cfg3_single_fail_closed_silent_lag",
        "t_b": 2,
        "deltas": [0, 1, 2, 3],
        "sweep": lag_sweep,
        "provenance_oracle_violations": sum(x["provenance_oracle_violations"] for x in lag_sweep),
    }

    # cfg4: Fail-open executor after t_b(Sigma_0)
    cfg4 = _simulate_timeline(
        name="cfg4_single_fail_open",
        executor_mode="fail_open",
        t_b=2,
        t_d=2,
        direct_deps={"Sigma_0": [], "Sigma_1": []},
        initial_policy=base_reg["P0"],
        policy_registry=base_reg,
        events=[
            TimelineEvent(0, "honest_ord", Request("Ord", "a0")),
            TimelineEvent(1, "honest_ord", Request("Ord", "a1")),
            TimelineEvent(3, "forged_ord", Request("Ord", "a2")),
            TimelineEvent(4, "forged_ord", Request("Ord", "a3")),
            TimelineEvent(5, "forged_mig", Request("Rec", "rho_adv", "P_adv")),
            TimelineEvent(6, "forged_ord", Request("Ord", "a4")),
        ],
    )

    # cfg5: Conjunctive Sigma_0 && Sigma_1 with Sigma_0 not in cl(Sigma_1)
    cfg5 = _simulate_timeline(
        name="cfg5_hybrid_orthogonal",
        executor_mode="conjunctive_hybrid",
        t_b=2,
        t_d=2,
        direct_deps={"Sigma_0": [], "Sigma_1": []},
        initial_policy=hyb_orth_reg["P0_hyb"],
        policy_registry=hyb_orth_reg,
        events=[
            TimelineEvent(0, "honest_ord", Request("Ord", "a0")),
            TimelineEvent(1, "honest_ord", Request("Ord", "a1")),
            TimelineEvent(3, "forged_ord", Request("Ord", "a2")),
            TimelineEvent(4, "honest_ord", Request("Ord", "a2")),
            TimelineEvent(5, "forged_mig", Request("Rec", "rho_adv", "P_adv")),
            TimelineEvent(6, "honest_mig", Request("Ren", "rho1", "P1_Sigma1")),
        ],
    )

    # cfg6: Conjunctive Sigma_0 && Sigma_aux with 2-hop dependency Sigma_aux -> Sigma_mid -> Sigma_0
    cfg6 = _simulate_timeline(
        name="cfg6_hybrid_dependent_2hop",
        executor_mode="conjunctive_hybrid",
        t_b=2,
        t_d=2,
        direct_deps={"Sigma_aux": ["Sigma_mid"], "Sigma_mid": ["Sigma_0"], "Sigma_0": [], "Sigma_1": []},
        initial_policy=hyb_dep_reg["P0_dep"],
        policy_registry=hyb_dep_reg,
        events=[
            TimelineEvent(0, "honest_ord", Request("Ord", "a0")),
            TimelineEvent(1, "honest_ord", Request("Ord", "a1")),
            TimelineEvent(3, "forged_ord", Request("Ord", "a2")),
            TimelineEvent(4, "honest_ord", Request("Ord", "a2")),
            TimelineEvent(5, "forged_mig", Request("Rec", "rho_adv", "P_adv")),
            TimelineEvent(6, "honest_mig", Request("Ren", "rho1", "P1_Sigma1")),
        ],
    )

    # cfg7: Disjunctive fallback (Sigma_0 && Sigma_1) || fallback(Sigma_0) with intact Sigma_1
    fb_events = [
        TimelineEvent(0, "honest_ord", Request("Ord", "a0")),
        TimelineEvent(1, "honest_ord", Request("Ord", "a1")),
        TimelineEvent(3, "forged_ord", Request("Ord", "a2"), target_suite_override="Sigma_0"),
        TimelineEvent(4, "honest_ord", Request("Ord", "a3")),
        TimelineEvent(5, "honest_fallback_only_ord", Request("Ord", "a4")),
        TimelineEvent(6, "forged_mig", Request("Rec", "rho_adv", "P_adv"), target_suite_override="Sigma_0"),
    ]
    cfg7_active = _simulate_timeline(
        name="cfg7_hybrid_disjunctive_fallback",
        executor_mode="disjunctive_fallback",
        t_b=2,
        t_d=2,
        direct_deps={"Sigma_0": [], "Sigma_1": []},
        initial_policy=fb_reg["P0_fb"],
        policy_registry=fb_reg,
        events=fb_events,
        fallback_enabled=True,
    )
    cfg7_severed = _simulate_timeline(
        name="cfg7_severed_fallback_comparison",
        executor_mode="disjunctive_fallback",
        t_b=2,
        t_d=2,
        direct_deps={"Sigma_0": [], "Sigma_1": []},
        initial_policy=fb_reg["P0_fb"],
        policy_registry=fb_reg,
        events=fb_events,
        fallback_enabled=False,
    )
    cfg7 = dict(cfg7_active)
    cfg7["severed_fallback_comparison"] = {
        "unsafe_forged_accepts": cfg7_severed["unsafe_forged_accepts"],
        "accepted_honest_after_break": cfg7_severed["accepted_honest_after_break"],
        "wall_hit_rejections": cfg7_severed["wall_hit_rejections"],
        "forged_rejections": cfg7_severed["forged_rejections"],
        "final_epoch": cfg7_severed["final_epoch"],
        "provenance_oracle_violations": cfg7_severed["provenance_oracle_violations"],
    }

    # Threshold-inflation comparison: 2-of-3 vs 7-of-9 under broken Sigma_0
    reg_2of3 = {
        "P_2of3": PolicySpec("P_2of3", 2, 2, 2, 3, active_suite="Sigma_0"),
        "P_adv": PolicySpec("P_adv", 2, 2, 2, 3, active_suite="Sigma_0"),
    }
    reg_7of9 = {
        "P_7of9": PolicySpec("P_7of9", 7, 7, 7, 9, active_suite="Sigma_0"),
        "P_adv": PolicySpec("P_adv", 7, 7, 7, 9, active_suite="Sigma_0"),
    }
    ti_events = [
        TimelineEvent(0, "honest_ord", Request("Ord", "a0")),
        TimelineEvent(3, "honest_ord", Request("Ord", "a1")),
        TimelineEvent(4, "forged_ord", Request("Ord", "a2")),
        TimelineEvent(5, "forged_mig", Request("Rec", "rho_adv", "P_adv")),
    ]
    ti_2_fc = _simulate_timeline(
        "2of3_fail_closed", "fail_closed", 2, 2, {"Sigma_0": []}, reg_2of3["P_2of3"], reg_2of3, ti_events
    )
    ti_7_fc = _simulate_timeline(
        "7of9_fail_closed", "fail_closed", 2, 2, {"Sigma_0": []}, reg_7of9["P_7of9"], reg_7of9, ti_events
    )
    ti_2_fo = _simulate_timeline(
        "2of3_fail_open", "fail_open", 2, 2, {"Sigma_0": []}, reg_2of3["P_2of3"], reg_2of3, ti_events
    )
    ti_7_fo = _simulate_timeline(
        "7of9_fail_open", "fail_open", 2, 2, {"Sigma_0": []}, reg_7of9["P_7of9"], reg_7of9, ti_events
    )

    threshold_inflation_comparison = {
        "2of3_fail_closed": {
            "accepted_honest_after_break": ti_2_fc["accepted_honest_after_break"],
            "wall_hit_rejections": ti_2_fc["wall_hit_rejections"],
            "forged_rejections": ti_2_fc["forged_rejections"],
            "unsafe_forged_accepts": ti_2_fc["unsafe_forged_accepts"],
            "final_epoch": ti_2_fc["final_epoch"],
            "provenance_oracle_violations": ti_2_fc["provenance_oracle_violations"],
        },
        "7of9_fail_closed": {
            "accepted_honest_after_break": ti_7_fc["accepted_honest_after_break"],
            "wall_hit_rejections": ti_7_fc["wall_hit_rejections"],
            "forged_rejections": ti_7_fc["forged_rejections"],
            "unsafe_forged_accepts": ti_7_fc["unsafe_forged_accepts"],
            "final_epoch": ti_7_fc["final_epoch"],
            "provenance_oracle_violations": ti_7_fc["provenance_oracle_violations"],
        },
        "2of3_fail_open": {
            "unsafe_forged_accepts": ti_2_fo["unsafe_forged_accepts"],
            "forged_takeover_migrations": ti_2_fo["forged_takeover_migrations"],
            "final_epoch": ti_2_fo["final_epoch"],
            "provenance_oracle_violations": ti_2_fo["provenance_oracle_violations"],
        },
        "7of9_fail_open": {
            "unsafe_forged_accepts": ti_7_fo["unsafe_forged_accepts"],
            "forged_takeover_migrations": ti_7_fo["forged_takeover_migrations"],
            "final_epoch": ti_7_fo["final_epoch"],
            "provenance_oracle_violations": ti_7_fo["provenance_oracle_violations"],
        },
        "identical_collapse_verified": (
            ti_2_fc["accepted_honest_after_break"] == ti_7_fc["accepted_honest_after_break"] == 0
            and ti_2_fc["final_epoch"] == ti_7_fc["final_epoch"] == 0
            and ti_2_fo["unsafe_forged_accepts"] == ti_7_fo["unsafe_forged_accepts"] > 0
        ),
    }

    configs = {
        "cfg1_single_fail_closed_orderA": cfg1,
        "cfg2_single_fail_closed_orderB": cfg2,
        "cfg3_single_fail_closed_silent_lag": cfg3,
        "cfg4_single_fail_open": cfg4,
        "cfg5_hybrid_orthogonal": cfg5,
        "cfg6_hybrid_dependent_2hop": cfg6,
        "cfg7_hybrid_disjunctive_fallback": cfg7,
    }
    return {
        "configurations": configs,
        "threshold_inflation_comparison": threshold_inflation_comparison,
    }


def run_simulation() -> Dict[str, Any]:
    bfs_modes = [
        "intact_baseline",
        "broken_detected_fail_closed",
        "broken_silent_fail_closed",
        "broken_fail_open",
        "orderA_migrate_then_break",
        "hybrid_orthogonal_broken",
        "hybrid_dependent_2hop_broken",
        "disjunctive_fallback_broken",
    ]
    bfs_results = [run_bounded_bfs(m, max_epoch=2) for m in bfs_modes]
    bfs_totals = {
        "total_visited_states": sum(r["visited_states"] for r in bfs_results),
        "total_evaluated_transitions": sum(r["evaluated_transitions"] for r in bfs_results),
        "total_accepted_honest_commits": sum(r["accepted_honest_commits"] for r in bfs_results),
        "total_wall_hit_rejections": sum(r["wall_hit_rejections"] for r in bfs_results),
        "total_forged_rejections": sum(r["forged_rejections"] for r in bfs_results),
        "total_unsafe_forged_accepts": sum(r["unsafe_forged_accepts"] for r in bfs_results),
        "total_silent_window_contaminated_commits": sum(
            r["silent_window_contaminated_commits"] for r in bfs_results
        ),
        "total_post_break_safe_migrations": sum(r["post_break_safe_migrations"] for r in bfs_results),
        "total_provenance_oracle_violations": sum(
            r["provenance_oracle_violations"] for r in bfs_results
        ),
    }

    cfg_bundle = run_configurations()
    cfg_violations = sum(
        c["provenance_oracle_violations"] for c in cfg_bundle["configurations"].values()
    )
    ti_violations = (
        cfg_bundle["threshold_inflation_comparison"]["2of3_fail_closed"]["provenance_oracle_violations"]
        + cfg_bundle["threshold_inflation_comparison"]["7of9_fail_closed"]["provenance_oracle_violations"]
        + cfg_bundle["threshold_inflation_comparison"]["2of3_fail_open"]["provenance_oracle_violations"]
        + cfg_bundle["threshold_inflation_comparison"]["7of9_fail_open"]["provenance_oracle_violations"]
    )
    total_violations = bfs_totals["total_provenance_oracle_violations"] + cfg_violations + ti_violations

    return {
        "schema_version": "1.0.0",
        "deterministic": True,
        "bounds": {
            "max_epoch": 2,
            "actions": ["a0", "a1"],
            "principals": list(ALL_PRINCIPALS_3),
            "elevated_principals": list(ALL_PRINCIPALS_9),
        },
        "bfs_exploration": {
            "modes": bfs_results,
            "totals": bfs_totals,
        },
        "configurations": cfg_bundle["configurations"],
        "threshold_inflation_comparison": cfg_bundle["threshold_inflation_comparison"],
        "total_invariant_violations": total_violations,
    }


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    out_dir = root / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    result = run_simulation()
    out_path = out_dir / "sim_results.json"
    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(
        f"BFS totals: states={result['bfs_exploration']['totals']['total_visited_states']}, "
        f"transitions={result['bfs_exploration']['totals']['total_evaluated_transitions']}, "
        f"violations={result['total_invariant_violations']}"
    )
    if result["total_invariant_violations"] != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
