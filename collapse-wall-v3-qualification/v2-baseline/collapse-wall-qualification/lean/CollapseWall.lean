/-
  The Collapse Wall: Why Broken Cryptography Halts Legitimate Authority
  and Makes Self-Recovery Impossible

  Pure Lean 4 (4.19.0) Mechanization — Init only (zero Mathlib, zero `sorry`).

  Note on encoding: Uses `structure`, `Fin 3`, `Sum`, `List`, and `Prop`-valued
  `inductive DependsOn` (avoiding user-defined multi-constructor `Type`-valued
  `inductive` types on macOS arm64 Lean 4.19.0).

  Mechanized Declarations (10 Core Theorems + Supporting Lemmas):
    1. collapse_wall_provenance_forces_halt  (Theorem 1 constructive core)
    2. collapse_wall_dichotomy               (Theorem 1 safety-liveness dichotomy)
    3. silent_window_contamination           (Corollary 1 post-t_d re-wrap indistinguishability)
    4. post_break_self_migration_impossible  (Theorem 2 post-break self-migration impossibility)
    5. dead_epoch_absorbing                  (Corollary 2 dead-epoch trap)
    6. orthogonal_anchor_necessary           (Theorem 3 necessity via inductive DependsOn / cl)
    7. orthogonal_anchor_sufficient          (Theorem 3 constructive conjunctive hybrid sufficiency)
    8. migrate_break_noncommute              (Theorem 4 migrate-before-break timing cliff)
    9. fallback_route_collapses              (Proposition 1 weakest-route / fallback collapse)
   10. threshold_inflation_ineffective       (Counterexample 1 threshold-inflation fallacy)
-/

namespace CollapseWall

/-- Authorization routes T = {Ord, Ren, Rec}. -/
structure Route where
  val : Fin 3

def Route.Ord : Route := ⟨⟨0, by decide⟩⟩
def Route.Ren : Route := ⟨⟨1, by decide⟩⟩
def Route.Rec : Route := ⟨⟨2, by decide⟩⟩

/-- Governing threshold policy P specifying route eligibility and quorum size. -/
structure Policy (Principal : Type) where
  eligible : Route → Principal → Prop
  quorum : Route → Nat

/-- Requests x ∈ {Ord(a), Ren(rho, P'), Rec(rho, P')}. -/
abbrev Req (Act ProposalId Principal : Type) :=
  Sum Act (Sum (ProposalId × Policy Principal) (ProposalId × Policy Principal))

def Req.Ord {Act ProposalId Principal : Type} (a : Act) : Req Act ProposalId Principal :=
  Sum.inl a

def Req.Ren {Act ProposalId Principal : Type} (rho : ProposalId) (P' : Policy Principal) :
    Req Act ProposalId Principal :=
  Sum.inr (Sum.inl (rho, P'))

def Req.Rec {Act ProposalId Principal : Type} (rho : ProposalId) (P' : Policy Principal) :
    Req Act ProposalId Principal :=
  Sum.inr (Sum.inr (rho, P'))

def Req.route {Act ProposalId Principal : Type} : Req Act ProposalId Principal → Route
  | Sum.inl _ => Route.Ord
  | Sum.inr (Sum.inl _) => Route.Ren
  | Sum.inr (Sum.inr _) => Route.Rec

def IsMigration {Act ProposalId Principal : Type} (x : Req Act ProposalId Principal) : Prop :=
  ∃ (rho : ProposalId) (P' : Policy Principal), x = Req.Ren rho P' ∨ x = Req.Rec rho P'

/-- Commit transitions Execute(h, a) and Close_t(h, rho, P') distinguished from requests. -/
abbrev CommitOp (Act ProposalId Principal : Type) :=
  Sum (Nat × Act) (Sum (Nat × ProposalId × Policy Principal) (Nat × ProposalId × Policy Principal))

def CommitOp.Execute {Act ProposalId Principal : Type} (h : Nat) (a : Act) :
    CommitOp Act ProposalId Principal :=
  Sum.inl (h, a)

def CommitOp.CloseRen {Act ProposalId Principal : Type}
    (h : Nat) (rho : ProposalId) (P' : Policy Principal) :
    CommitOp Act ProposalId Principal :=
  Sum.inr (Sum.inl (h, rho, P'))

def CommitOp.CloseRec {Act ProposalId Principal : Type}
    (h : Nat) (rho : ProposalId) (P' : Policy Principal) :
    CommitOp Act ProposalId Principal :=
  Sum.inr (Sum.inr (h, rho, P'))

def CommitOp.toReq {Act ProposalId Principal : Type} :
    CommitOp Act ProposalId Principal → Req Act ProposalId Principal
  | Sum.inl (_, a) => Req.Ord a
  | Sum.inr (Sum.inl (_, rho, P')) => Req.Ren rho P'
  | Sum.inr (Sum.inr (_, rho, P')) => Req.Rec rho P'

/-- Authoritative state s = (e, P, b, D, B, C). -/
structure AuthState (Act ProposalId Principal App : Type) where
  epoch : Nat
  policy : Policy Principal
  appState : App
  openReqs : Req Act ProposalId Principal → Prop
  admitted : Req Act ProposalId Principal → Principal → Prop
  consumed : Act → Prop

/-- Unified 5-tuple honesty log H ⊆ (d, e, P, x, p). -/
abbrev HonestyLog (Domain Act ProposalId Principal : Type) :=
  Domain → Nat → Policy Principal → Req Act ProposalId Principal → Principal → Prop

/-- Honest(d, e, P, x, p) defined directly as membership in H. -/
def Honest {Domain Act ProposalId Principal : Type}
    (H : HonestyLog Domain Act ProposalId Principal)
    (d : Domain) (e : Nat) (P : Policy Principal)
    (x : Req Act ProposalId Principal) (p : Principal) : Prop :=
  H d e P x p

/-- Existence of a deduplicated eligible quorum of principals who honestly endorsed x. -/
def HonestQuorum {Domain Act ProposalId Principal : Type}
    (H : HonestyLog Domain Act ProposalId Principal)
    (d : Domain) (e : Nat) (P : Policy Principal)
    (x : Req Act ProposalId Principal) : Prop :=
  ∃ L : List Principal,
    L.Nodup ∧
    L.length ≥ P.quorum (Req.route x) ∧
    ∀ p ∈ L, P.eligible (Req.route x) p ∧ Honest H d e P x p

/-- Cryptographic regime λ ∈ {intact, broken}. -/
structure Regime where
  isBroken : Bool

def Regime.intact : Regime := ⟨false⟩
def Regime.broken : Regime := ⟨true⟩

theorem Regime.intact_ne_broken : Regime.intact ≠ Regime.broken := by
  intro h
  cases h

/-- World state W = (d, s, H, λ). -/
structure World (Domain Act ProposalId Principal App : Type) where
  domain : Domain
  state : AuthState Act ProposalId Principal App
  honesty : HonestyLog Domain Act ProposalId Principal
  regime : Regime

/-- Cryptographic-epoch observation model parameterized by suite Σ and projection ρ_exec. -/
structure System (Domain Act ProposalId Principal App Suite Transcript Obs : Type) where
  suiteValid : Suite → Domain → Nat → Policy Principal → Req Act ProposalId Principal → Transcript → Prop
  rhoExec : World Domain Act ProposalId Principal App → Transcript → Obs

section CoreTheorems

variable {Domain Act ProposalId Principal App Suite Transcript Obs Side AuxObs Wrapped : Type}

/-- Definition 6 (Executor-Independent Strong Break: transcript collapsing). -/
def StrongBreak
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite) : Prop :=
  ∀ (w_hon : World Domain Act ProposalId Principal App)
    (x : Req Act ProposalId Principal)
    (tau : Transcript),
    w_hon.regime = Regime.broken →
    M.suiteValid sig w_hon.domain w_hon.state.epoch w_hon.state.policy x tau →
    HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x →
    ∃ w_adv : World Domain Act ProposalId Principal App,
      w_adv.domain = w_hon.domain ∧
      w_adv.state = w_hon.state ∧
      w_adv.regime = Regime.broken ∧
      ¬ HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy x ∧
      M.rhoExec w_hon tau = M.rhoExec w_adv tau

/-- Genuine provenance preservation for an executor E over ρ_exec under suite Σ. -/
def PreservesProvenance
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite)
    (E : Obs → Req Act ProposalId Principal → Bool) : Prop :=
  ∀ (w : World Domain Act ProposalId Principal App)
    (x : Req Act ProposalId Principal)
    (tau : Transcript),
    M.suiteValid sig w.domain w.state.epoch w.state.policy x tau →
    E (M.rhoExec w tau) x = true →
    HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x

/-- Genuine provenance preservation restricted to ordinary requests Ord(a). -/
def PreservesOrdProvenance
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite)
    (E : Obs → Req Act ProposalId Principal → Bool) : Prop :=
  ∀ (w : World Domain Act ProposalId Principal App)
    (a : Act)
    (tau : Transcript),
    M.suiteValid sig w.domain w.state.epoch w.state.policy (Req.Ord a) tau →
    E (M.rhoExec w tau) (Req.Ord a) = true →
    HonestQuorum w.honesty w.domain w.state.epoch w.state.policy (Req.Ord a)

/-- General halting core: preserving provenance under StrongBreak forces rejecting any suite-valid x in λ_broken. -/
theorem strong_break_provenance_forces_reject
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite)
    (hBreak : StrongBreak M sig)
    (E : Obs → Req Act ProposalId Principal → Bool)
    (w : World Domain Act ProposalId Principal App)
    (hRegime : w.regime = Regime.broken)
    (x : Req Act ProposalId Principal)
    (tau : Transcript)
    (hValid : M.suiteValid sig w.domain w.state.epoch w.state.policy x tau)
    (hProv : ∀ w',
      w'.domain = w.domain →
      w'.state = w.state →
      w'.regime = Regime.broken →
      E (M.rhoExec w' tau) x = true →
      HonestQuorum w'.honesty w'.domain w'.state.epoch w'.state.policy x) :
    E (M.rhoExec w tau) x = false := by
  cases hDec : E (M.rhoExec w tau) x with
  | false => rfl
  | true =>
    have hHon : HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x :=
      hProv w rfl rfl hRegime hDec
    obtain ⟨w_adv, hd, hs, hr, hNoHon, hObs⟩ := hBreak w x tau hRegime hValid hHon
    have hAccAdv : E (M.rhoExec w_adv tau) x = true := by
      rw [← hObs]
      exact hDec
    have hHonAdv : HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy x :=
      hProv w_adv hd hs hr hAccAdv
    exact False.elim (hNoHon hHonAdv)

/--
  1. collapse_wall_provenance_forces_halt (Theorem 1 constructive core):
  Preserving genuine provenance forces rejecting all suite-valid ordinary commits in λ_broken.
-/
theorem collapse_wall_provenance_forces_halt
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite)
    (hBreak : StrongBreak M sig)
    (E : Obs → Req Act ProposalId Principal → Bool)
    (hProv : PreservesOrdProvenance M sig E)
    (w : World Domain Act ProposalId Principal App)
    (hRegime : w.regime = Regime.broken)
    (a : Act)
    (tau : Transcript)
    (hValid : M.suiteValid sig w.domain w.state.epoch w.state.policy (Req.Ord a) tau) :
    E (M.rhoExec w tau) (Req.Ord a) = false := by
  apply strong_break_provenance_forces_reject M sig hBreak E w hRegime (Req.Ord a) tau hValid
  intro w' hd hs _ hAcc
  apply hProv w' a tau
  · rw [hd, hs]
    exact hValid
  · exact hAcc

/--
  2. collapse_wall_dichotomy (Theorem 1):
  Any deterministic executor over ρ_exec either halts all Σ-backed ordinary commits in λ_broken
  or accepts a forged execution lacking honest quorum.
-/
theorem collapse_wall_dichotomy
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite)
    (hBreak : StrongBreak M sig)
    (E : Obs → Req Act ProposalId Principal → Bool) :
    (∀ (w : World Domain Act ProposalId Principal App) (a : Act) (tau : Transcript),
      w.regime = Regime.broken →
      M.suiteValid sig w.domain w.state.epoch w.state.policy (Req.Ord a) tau →
      E (M.rhoExec w tau) (Req.Ord a) = false)
    ∨
    (∃ (w_adv : World Domain Act ProposalId Principal App) (a : Act) (tau : Transcript),
      w_adv.regime = Regime.broken ∧
      M.suiteValid sig w_adv.domain w_adv.state.epoch w_adv.state.policy (Req.Ord a) tau ∧
      ¬ HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy (Req.Ord a) ∧
      E (M.rhoExec w_adv tau) (Req.Ord a) = true) := by
  by_cases hHalt :
    ∀ (w : World Domain Act ProposalId Principal App) (a : Act) (tau : Transcript),
      w.regime = Regime.broken →
      M.suiteValid sig w.domain w.state.epoch w.state.policy (Req.Ord a) tau →
      E (M.rhoExec w tau) (Req.Ord a) = false
  · exact Or.inl hHalt
  · right
    have hex : ∃ (w : World Domain Act ProposalId Principal App) (a : Act) (tau : Transcript),
        w.regime = Regime.broken ∧
        M.suiteValid sig w.domain w.state.epoch w.state.policy (Req.Ord a) tau ∧
        E (M.rhoExec w tau) (Req.Ord a) = true := by
      apply Classical.byContradiction
      intro hNo
      apply hHalt
      intro w a tau hr hv
      cases hDec : E (M.rhoExec w tau) (Req.Ord a) with
      | false => rfl
      | true => exact False.elim (hNo ⟨w, a, tau, hr, hv, hDec⟩)
    rcases hex with ⟨w, a, tau, hReg, hVal, hAcc⟩
    by_cases hHon : HonestQuorum w.honesty w.domain w.state.epoch w.state.policy (Req.Ord a)
    · obtain ⟨w_adv, hd, hs, hRegAdv, hNoHon, hObs⟩ := hBreak w (Req.Ord a) tau hReg hVal hHon
      refine ⟨w_adv, a, tau, hRegAdv, ?_, ?_, ?_⟩
      · rw [hd, hs]
        exact hVal
      · exact hNoHon
      · rw [← hObs]
        exact hAcc
    · exact ⟨w, a, tau, hReg, hVal, hHon, hAcc⟩

/--
  3. silent_window_contamination (Corollary 1):
  No deterministic post-t_d audit acting solely on Σ-observations — even after any
  deterministic rewrap : Obs → Wrapped — can separate an honest commit in [t_b, t_d)
  from its collapsed forged counterpart.
-/
theorem silent_window_contamination
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite)
    (hBreak : StrongBreak M sig)
    (w_hon : World Domain Act ProposalId Principal App)
    (hRegime : w_hon.regime = Regime.broken)
    (x : Req Act ProposalId Principal)
    (tau : Transcript)
    (hValid : M.suiteValid sig w_hon.domain w_hon.state.epoch w_hon.state.policy x tau)
    (hHon : HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x)
    (rewrap : Obs → Wrapped)
    (audit : Wrapped → Req Act ProposalId Principal → Bool) :
    ∃ w_adv : World Domain Act ProposalId Principal App,
      w_adv.domain = w_hon.domain ∧
      w_adv.state = w_hon.state ∧
      w_adv.regime = Regime.broken ∧
      ¬ HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy x ∧
      audit (rewrap (M.rhoExec w_hon tau)) x = audit (rewrap (M.rhoExec w_adv tau)) x := by
  obtain ⟨w_adv, hd, hs, hr, hNoHon, hObs⟩ := hBreak w_hon x tau hRegime hValid hHon
  refine ⟨w_adv, hd, hs, hr, hNoHon, ?_⟩
  exact congrArg (fun o => audit (rewrap o) x) hObs

/--
  4. post_break_self_migration_impossible (Theorem 2, per candidate proposal):
  For any candidate successor proposal x = Ren(rho, P') or Rec(rho, P'), preserving
  predecessor-governed provenance over Σ_0-observations forces rejecting installation
  of P' in λ_broken.
-/
theorem post_break_self_migration_impossible
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (hBreak : StrongBreak M sig0)
    (prot : Obs → Req Act ProposalId Principal → Bool)
    (hProv : PreservesProvenance M sig0 prot)
    (w : World Domain Act ProposalId Principal App)
    (hRegime : w.regime = Regime.broken)
    (x : Req Act ProposalId Principal)
    (_hMig : IsMigration x)
    (tau : Transcript)
    (hValid : M.suiteValid sig0 w.domain w.state.epoch w.state.policy x tau) :
    prot (M.rhoExec w tau) x = false := by
  apply strong_break_provenance_forces_reject M sig0 hBreak prot w hRegime x tau hValid
  intro w' hd hs _ hAcc
  apply hProv w' x tau
  · rw [hd, hs]
    exact hValid
  · exact hAcc

/-- Companion dichotomy for Theorem 2: accepting an honest migration forces accepting a forged one. -/
theorem post_break_self_migration_accept_implies_forged
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (hBreak : StrongBreak M sig0)
    (prot : Obs → Req Act ProposalId Principal → Bool)
    (w_hon : World Domain Act ProposalId Principal App)
    (hRegime : w_hon.regime = Regime.broken)
    (x : Req Act ProposalId Principal)
    (_hMig : IsMigration x)
    (tau : Transcript)
    (hValid : M.suiteValid sig0 w_hon.domain w_hon.state.epoch w_hon.state.policy x tau)
    (hHon : HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x)
    (hAcc : prot (M.rhoExec w_hon tau) x = true) :
    ∃ w_adv : World Domain Act ProposalId Principal App,
      w_adv.domain = w_hon.domain ∧
      w_adv.state = w_hon.state ∧
      w_adv.regime = Regime.broken ∧
      ¬ HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy x ∧
      prot (M.rhoExec w_adv tau) x = true := by
  obtain ⟨w_adv, hd, hs, hr, hNoHon, hObs⟩ := hBreak w_hon x tau hRegime hValid hHon
  refine ⟨w_adv, hd, hs, hr, hNoHon, ?_⟩
  rw [← hObs]
  exact hAcc

/-- Operational single-step execution transition advancing epoch only on accepted migration. -/
def execStep
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (E : Obs → Req Act ProposalId Principal → Bool)
    (w : World Domain Act ProposalId Principal App)
    (op : Req Act ProposalId Principal × Transcript) :
    World Domain Act ProposalId Principal App :=
  let x := op.1
  let tau := op.2
  if E (M.rhoExec w tau) x then
    match x with
    | Sum.inl _ => w
    | Sum.inr (Sum.inl (_, P')) =>
        { w with state := { w.state with epoch := w.state.epoch + 1, policy := P' } }
    | Sum.inr (Sum.inr (_, P')) =>
        { w with state := { w.state with epoch := w.state.epoch + 1, policy := P' } }
  else
    w

/-- Execution over a finite list of (request, transcript) operations. -/
def execTrace
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (E : Obs → Req Act ProposalId Principal → Bool)
    (w : World Domain Act ProposalId Principal App) :
    List (Req Act ProposalId Principal × Transcript) → World Domain Act ProposalId Principal App
  | [] => w
  | op :: rest => execTrace M E (execStep M E w op) rest

/--
  5. dead_epoch_absorbing (Corollary 2):
  In λ_broken, any provenance-preserving executor over ρ_exec rejects both ordinary and
  migration requests, trapping the epoch counter at w.state.epoch across any Σ_0-backed trace.
-/
theorem dead_epoch_absorbing
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (hBreak : StrongBreak M sig0)
    (E : Obs → Req Act ProposalId Principal → Bool)
    (hProv : PreservesProvenance M sig0 E)
    (w : World Domain Act ProposalId Principal App)
    (hRegime : w.regime = Regime.broken)
    (ops : List (Req Act ProposalId Principal × Transcript))
    (hAllValid : ∀ op ∈ ops, M.suiteValid sig0 w.domain w.state.epoch w.state.policy op.1 op.2) :
    (∀ op ∈ ops, E (M.rhoExec w op.2) op.1 = false) ∧
    (execTrace M E w ops).state.epoch = w.state.epoch := by
  have hRejectAll : ∀ op ∈ ops, E (M.rhoExec w op.2) op.1 = false := by
    intro op hop
    have hVal := hAllValid op hop
    apply strong_break_provenance_forces_reject M sig0 hBreak E w hRegime op.1 op.2 hVal
    intro w' hd hs _ hAcc
    apply hProv w' op.1 op.2
    · rw [hd, hs]
      exact hVal
    · exact hAcc
  refine ⟨hRejectAll, ?_⟩
  clear hRejectAll
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have hopVal : M.suiteValid sig0 w.domain w.state.epoch w.state.policy op.1 op.2 :=
      hAllValid op (by simp)
    have hRej : E (M.rhoExec w op.2) op.1 = false := by
      apply strong_break_provenance_forces_reject M sig0 hBreak E w hRegime op.1 op.2 hopVal
      intro w' hd hs _ hAcc
      apply hProv w' op.1 op.2
      · rw [hd, hs]
        exact hopVal
      · exact hAcc
    have hStepEq : execStep M E w op = w := by
      simp [execStep, hRej]
    simp only [execTrace, hStepEq]
    apply ih
    intro op' hop'
    exact hAllValid op' (by simp [hop'])

/-- Transitive closure cl(·) of direct cryptographic suite dependencies. -/
inductive DependsOn {Suite : Type} (direct : Suite → Suite → Prop) : Suite → Suite → Prop where
  | refl (a : Suite) : DependsOn direct a a
  | step {a b c : Suite} : direct a b → DependsOn direct b c → DependsOn direct a c

theorem DependsOn.base {Suite : Type} {direct : Suite → Suite → Prop} {a b : Suite}
    (h : direct a b) : DependsOn direct a b :=
  DependsOn.step h (DependsOn.refl b)

theorem DependsOn.trans {Suite : Type} {direct : Suite → Suite → Prop} {a b c : Suite}
    (hab : DependsOn direct a b) (hbc : DependsOn direct b c) : DependsOn direct a c := by
  induction hab with
  | refl _ => exact hbc
  | step h _ ih => exact DependsOn.step h (ih hbc)

theorem dependsOn_two_hop {Suite : Type} {direct : Suite → Suite → Prop} {a m b : Suite}
    (ham : direct a m) (hmb : direct m b) : DependsOn direct a b :=
  DependsOn.step ham (DependsOn.base hmb)

/-- A break in sig0 collapses side information σ across observationally indistinguishable worlds. -/
def CollapsesSide
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (sigma : World Domain Act ProposalId Principal App → Transcript → Side) : Prop :=
  ∀ (w_hon : World Domain Act ProposalId Principal App)
    (x : Req Act ProposalId Principal)
    (tau : Transcript),
    w_hon.regime = Regime.broken →
    M.suiteValid sig0 w_hon.domain w_hon.state.epoch w_hon.state.policy x tau →
    HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x →
    ∃ w_adv : World Domain Act ProposalId Principal App,
      w_adv.domain = w_hon.domain ∧
      w_adv.state = w_hon.state ∧
      w_adv.regime = Regime.broken ∧
      ¬ HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy x ∧
      M.rhoExec w_hon tau = M.rhoExec w_adv tau ∧
      sigma w_hon tau = sigma w_adv tau

/-- Break propagation: if anchorRoot transitively depends on sig0, sig0's collapse collapses σ. -/
def PropagatesBreak
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (direct : Suite → Suite → Prop)
    (anchorRoot sig0 : Suite)
    (sigma : World Domain Act ProposalId Principal App → Transcript → Side) : Prop :=
  DependsOn direct anchorRoot sig0 → CollapsesSide M sig0 sigma

/-- Genuine provenance preservation for an augmented executor over (ρ_exec, σ). -/
def PreservesAugProvenance
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (sigma : World Domain Act ProposalId Principal App → Transcript → Side)
    (E_aug : Obs × Side → Req Act ProposalId Principal → Bool) : Prop :=
  ∀ (w : World Domain Act ProposalId Principal App)
    (x : Req Act ProposalId Principal)
    (tau : Transcript),
    M.suiteValid sig0 w.domain w.state.epoch w.state.policy x tau →
    E_aug (M.rhoExec w tau, sigma w tau) x = true →
    HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x

/--
  6. orthogonal_anchor_necessary (Theorem 3 necessity):
  If break propagates along DependsOn direct anchorRoot sig0 and an augmented executor
  over (ρ_exec, σ) preserves genuine provenance while crossing the break for at least
  one honest migration, then ¬ DependsOn direct anchorRoot sig0.
-/
theorem orthogonal_anchor_necessary
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (direct : Suite → Suite → Prop)
    (anchorRoot sig0 : Suite)
    (sigma : World Domain Act ProposalId Principal App → Transcript → Side)
    (hProp : PropagatesBreak M direct anchorRoot sig0 sigma)
    (E_aug : Obs × Side → Req Act ProposalId Principal → Bool)
    (hProv : PreservesAugProvenance M sig0 sigma E_aug)
    (w_hon : World Domain Act ProposalId Principal App)
    (hRegime : w_hon.regime = Regime.broken)
    (x : Req Act ProposalId Principal)
    (_hMig : IsMigration x)
    (tau : Transcript)
    (hValid : M.suiteValid sig0 w_hon.domain w_hon.state.epoch w_hon.state.policy x tau)
    (hHon : HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x)
    (hCross : E_aug (M.rhoExec w_hon tau, sigma w_hon tau) x = true) :
    ¬ DependsOn direct anchorRoot sig0 := by
  intro hDep
  have hCol : CollapsesSide M sig0 sigma := hProp hDep
  obtain ⟨w_adv, hd, hs, _, hNoHon, hObs, hSide⟩ := hCol w_hon x tau hRegime hValid hHon
  have hAccAdv : E_aug (M.rhoExec w_adv tau, sigma w_adv tau) x = true := by
    rw [← hObs, ← hSide]
    exact hCross
  have hValidAdv : M.suiteValid sig0 w_adv.domain w_adv.state.epoch w_adv.state.policy x tau := by
    rw [hd, hs]
    exact hValid
  have hHonAdv : HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy x :=
    hProv w_adv x tau hValidAdv hAccAdv
  exact hNoHon hHonAdv

/-- Conjunctive hybrid executor combining E0 on ρ_exec with auxiliary E_aux on σ. -/
def conjunctiveExec
    (E0 : Obs → Req Act ProposalId Principal → Bool)
    (E_aux : AuxObs → Req Act ProposalId Principal → Bool)
    (obs : Obs × AuxObs)
    (x : Req Act ProposalId Principal) : Bool :=
  E0 obs.1 x && E_aux obs.2 x

/-- Soundness of an orthogonal auxiliary executor E_aux over ρ_aux even when Σ_0 is broken. -/
def OrthogonalAuxSound
    (rhoAux : World Domain Act ProposalId Principal App → Transcript → AuxObs)
    (E_aux : AuxObs → Req Act ProposalId Principal → Bool) : Prop :=
  ∀ (w : World Domain Act ProposalId Principal App)
    (x : Req Act ProposalId Principal)
    (tau : Transcript),
    E_aux (rhoAux w tau) x = true →
    HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x

/--
  7. orthogonal_anchor_sufficient (Theorem 3 constructive sufficiency):
  A conjunctive hybrid executor `E0 obs.1 x && E_aux obs.2 x` with sound orthogonal `E_aux`
  preserves genuine provenance even when sig0 is in λ_broken.
-/
theorem orthogonal_anchor_sufficient
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (rhoAux : World Domain Act ProposalId Principal App → Transcript → AuxObs)
    (E0 : Obs → Req Act ProposalId Principal → Bool)
    (E_aux : AuxObs → Req Act ProposalId Principal → Bool)
    (hAuxSound : OrthogonalAuxSound rhoAux E_aux)
    (w : World Domain Act ProposalId Principal App)
    (_hBroken : w.regime = Regime.broken)
    (x : Req Act ProposalId Principal)
    (tau : Transcript)
    (hHyb : (E0 (M.rhoExec w tau, rhoAux w tau).1 x && E_aux (M.rhoExec w tau, rhoAux w tau).2 x) = true) :
    HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x := by
  have hParts := Bool.and_eq_true_iff.mp hHyb
  exact hAuxSound w x tau hParts.2

/-- Suite-tracked timeline state for Theorem 4 (migrate-before-break timing cliff). -/
structure SuiteTimeline (Suite : Type) where
  epoch : Nat
  activeSuite : Suite
  suiteBroken : Suite → Bool

def SuiteTimeline.regime {Suite : Type} (st : SuiteTimeline Suite) : Regime :=
  ⟨st.suiteBroken st.activeSuite⟩

def applyBreak {Suite : Type} [DecidableEq Suite]
    (st : SuiteTimeline Suite) (s : Suite) : SuiteTimeline Suite :=
  { st with suiteBroken := fun x => if x = s then true else st.suiteBroken x }

def applySafeMigrate {Suite : Type}
    (st : SuiteTimeline Suite) (s' : Suite) : SuiteTimeline Suite :=
  if !st.suiteBroken st.activeSuite && !st.suiteBroken s' then
    { st with epoch := st.epoch + 1, activeSuite := s' }
  else
    st

/--
  8. migrate_break_noncommute (Theorem 4):
  Order A (`applyBreak (applySafeMigrate init s1) s0`) ends intact in epoch e + 1,
  whereas Order B (`applySafeMigrate (applyBreak init s0) s1`) ends broken in epoch e.
-/
theorem migrate_break_noncommute
    [DecidableEq Suite]
    (init : SuiteTimeline Suite)
    (s0 s1 : Suite)
    (hActive : init.activeSuite = s0)
    (hIntact0 : init.suiteBroken s0 = false)
    (hIntact1 : init.suiteBroken s1 = false)
    (hNeq : s0 ≠ s1) :
    (applyBreak (applySafeMigrate init s1) s0).regime = Regime.intact ∧
    (applyBreak (applySafeMigrate init s1) s0).epoch = init.epoch + 1 ∧
    (applySafeMigrate (applyBreak init s0) s1).regime = Regime.broken ∧
    (applySafeMigrate (applyBreak init s0) s1).epoch = init.epoch := by
  have hNeqSym : s1 ≠ s0 := Ne.symm hNeq
  have hOrderA_mig : applySafeMigrate init s1 = { init with epoch := init.epoch + 1, activeSuite := s1 } := by
    simp [applySafeMigrate, hActive, hIntact0, hIntact1]
  have hOrderB_brk : (applyBreak init s0).suiteBroken s0 = true := by
    simp [applyBreak]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hOrderA_mig, SuiteTimeline.regime, applyBreak, hNeqSym, hIntact1, Regime.intact]
  · simp [hOrderA_mig, applyBreak]
  · simp [applySafeMigrate, SuiteTimeline.regime, applyBreak, hActive, Regime.broken]
  · simp [applySafeMigrate, applyBreak, hActive]

/-- Disjunctive acceptance rule combining a hybrid path E_hyb with a fallback E_fb over ρ_exec. -/
def disjunctiveExec
    (E_hyb : Obs × AuxObs → Req Act ProposalId Principal → Bool)
    (E_fb : Obs → Req Act ProposalId Principal → Bool)
    (obs : Obs × AuxObs)
    (x : Req Act ProposalId Principal) : Bool :=
  E_hyb obs x || E_fb obs.1 x

/--
  9. fallback_route_collapses (Proposition 1):
  Under `disjunctiveExec E_hyb E_fb`, preserving genuine provenance forces `E_fb`
  to reject all suite-valid honest requests in λ_broken (even if the auxiliary strand
  in `E_hyb` remains unbroken).
-/
theorem fallback_route_collapses
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (hBreak : StrongBreak M sig0)
    (rhoAux : World Domain Act ProposalId Principal App → Transcript → AuxObs)
    (E_hyb : Obs × AuxObs → Req Act ProposalId Principal → Bool)
    (E_fb : Obs → Req Act ProposalId Principal → Bool)
    (hProv : PreservesAugProvenance M sig0 rhoAux (disjunctiveExec E_hyb E_fb))
    (w : World Domain Act ProposalId Principal App)
    (hRegime : w.regime = Regime.broken)
    (x : Req Act ProposalId Principal)
    (tau : Transcript)
    (hValid : M.suiteValid sig0 w.domain w.state.epoch w.state.policy x tau) :
    E_fb (M.rhoExec w tau) x = false := by
  apply strong_break_provenance_forces_reject M sig0 hBreak E_fb w hRegime x tau hValid
  intro w' hd hs _ hFbTrue
  have hDisj : disjunctiveExec E_hyb E_fb (M.rhoExec w' tau, rhoAux w' tau) x = true := by
    simp [disjunctiveExec, hFbTrue]
  apply hProv w' x tau
  · rw [hd, hs]
    exact hValid
  · exact hDisj

/--
  10. threshold_inflation_ineffective (Counterexample 1 mechanized):
  For any elevated quorum threshold `q' ≥ P.quorum Route.Ord` and any policy `P'`
  with quorum `q'`, under `StrongBreak M sig` any provenance-preserving deterministic
  executor over `ρ_exec` still halts in `λ_broken`.
-/
theorem threshold_inflation_ineffective
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig : Suite)
    (hBreak : StrongBreak M sig)
    (E : Obs → Req Act ProposalId Principal → Bool)
    (hProv : PreservesOrdProvenance M sig E)
    (P P' : Policy Principal)
    (q' : Nat)
    (hElevated : q' ≥ P.quorum Route.Ord)
    (hP' : P'.quorum Route.Ord = q')
    (w : World Domain Act ProposalId Principal App)
    (hRegime : w.regime = Regime.broken)
    (hPolicy : w.state.policy = P')
    (a : Act)
    (tau : Transcript)
    (hValid : M.suiteValid sig w.domain w.state.epoch w.state.policy (Req.Ord a) tau) :
    E (M.rhoExec w tau) (Req.Ord a) = false := by
  have _hQuorumLe : w.state.policy.quorum Route.Ord ≥ P.quorum Route.Ord := by
    rw [hPolicy, hP']
    exact hElevated
  exact collapse_wall_provenance_forces_halt M sig hBreak E hProv w hRegime a tau hValid

end CoreTheorems
end CollapseWall

#print axioms CollapseWall.collapse_wall_provenance_forces_halt
#print axioms CollapseWall.collapse_wall_dichotomy
#print axioms CollapseWall.silent_window_contamination
#print axioms CollapseWall.post_break_self_migration_impossible
#print axioms CollapseWall.dead_epoch_absorbing
#print axioms CollapseWall.orthogonal_anchor_necessary
#print axioms CollapseWall.orthogonal_anchor_sufficient
#print axioms CollapseWall.migrate_break_noncommute
#print axioms CollapseWall.fallback_route_collapses
#print axioms CollapseWall.threshold_inflation_ineffective
