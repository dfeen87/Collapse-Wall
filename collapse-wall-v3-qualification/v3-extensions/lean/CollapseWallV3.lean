/-
  The Collapse Wall (Version 3.0) — Formal Verification of V3 Extensions
  Pure Lean 4 (4.19.0) Mechanization — Init only (zero Mathlib, zero `sorry`, zero custom axioms).

  Explicitly bound to V3 Manuscript Definitions 7-10 and Hypotheses (H6.1)-(H8.2):
    - Section 5.1 (Theorem 5):
        * tv_equiv_event_bound, tv_optimal_event_attains
        * quantitative_frontier_bound
        * tv_zero_recovers_collapse_wall, tv_zero_iff_pointwise_eq
    - Section 5.2 (Definition 7-8, Hypotheses H6.1-H6.4, Theorem 6):
        * thm6_fail_open_lower_bound, thm6_fail_open_exact_under_H62
        * thm6_threshold_suite_break_invariant
        * conjunctive_frechet_bound
        * conjunctive_independent_product
        * subset_break_propagation_destroys_product, dependent_anchor_destroys_product
    - Section 6.1 (Definitions 9-10, Hypotheses H7.1-H7.2, Theorem 7):
        * straggler_window_fallback_collapse
        * singleton_admissibility_recovers_max_retire
        * strict_quorum_closes_before_max_retire (gap witness)
        * asymmetric_detection_split_brain
    - Section 6.1 (Hypotheses H8.1-H8.2, Theorem 8):
        * barrier_eliminates_s0_only_route, phase2_barrier_eliminates_straggler
        * empty_quorum_breaks_theorem8 (gap witness: necessity of ∅ ∉ R)
        * mid_phase1_break_partial_lock
-/

namespace CollapseWallV3

/-! ## Finite Summation Infrastructure (Init-only, zero Mathlib) -/

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem sumFinInt_ofNat (n : Nat) (f : Fin n → Nat) :
    (sumFinNat n f : Int) = sumFinInt n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat, sumFinInt]
    rw [Int.natCast_add, ih]

theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFinInt_sub (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFinInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

theorem sumFinInt_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinInt]
    have hLast := h ⟨k, Nat.lt_succ_self k⟩
    have hRest := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega

theorem sumFinNat_le (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFinNat]
    have hLast := h ⟨k, Nat.lt_succ_self k⟩
    have hRest := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    exact Nat.add_le_add hLast hRest

theorem sumFinNat_eq_of_pointwise (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat]
    rw [h ⟨k, Nat.lt_succ_self k⟩]
    congr 1
    exact ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem sumFinNat_eq_zero_iff (n : Nat) (f : Fin n → Nat) :
    sumFinNat n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      rfl
  | succ k ih =>
    simp only [sumFinNat, Nat.add_eq_zero_iff]
    constructor
    · intro ⟨hLast, hRest⟩ i
      have hSub : ∀ j : Fin k, f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = 0 := (ih _).mp hRest
      by_cases hi : i.val = k
      · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
        rw [heq]
        exact hLast
      · have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
        exact hSub ⟨i.val, hlt⟩
    · intro hAll
      refine ⟨hAll ⟨k, Nat.lt_succ_self k⟩, ?_⟩
      exact (ih _).mpr (fun j => hAll ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

/-! ## Section 5.1: Theorem 5 (Quantitative Safety-Liveness Frontier) -/

/-- Finite discrete probability distribution over `Fin n` with denominator `D > 0`. -/
structure FinDist (n D : Nat) where
  weight : Fin n → Nat
  total_eq : sumFinNat n weight = D

/-- Scaled expectation numerator `M * D * E_P[E] = sum_o E(o) * P(o)`. -/
def expNum {n D : Nat} (P : FinDist n D) (E : Fin n → Nat) : Nat :=
  sumFinNat n (fun i => E i * P.weight i)

/-- Twice total variation numerator `2 * D * TV(P, Q) = sum_o |P(o) - Q(o)|`. -/
def tvDoubleNum {n D : Nat} (P Q : FinDist n D) : Nat :=
  sumFinNat n (fun i => Int.natAbs ((P.weight i : Int) - (Q.weight i : Int)))

/-- Event probability numerator `D * P(A) = sum_{o in A} P(o)`. -/
def eventProbNum {n D : Nat} (P : FinDist n D) (A : Fin n → Bool) : Nat :=
  sumFinNat n (fun i => if A i then P.weight i else 0)

private theorem ofNat_natAbs_nonneg (z : Int) (h : 0 ≤ z) : (z.natAbs : Int) = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => omega

private theorem pointwise_tv_ineq (e m p q : Int) (he0 : 0 ≤ e) (hem : e ≤ m) :
    (2 * e - m) * (p - q) ≤ m * (Int.natAbs (p - q) : Int) := by
  have hm0 : 0 ≤ m := Int.le_trans he0 hem
  have hbound : -m ≤ 2 * e - m ∧ 2 * e - m ≤ m := by omega
  by_cases hpq : 0 ≤ p - q
  · rw [ofNat_natAbs_nonneg (p - q) hpq]
    exact Int.mul_le_mul_of_nonneg_right hbound.2 hpq
  · have hnonneg : 0 ≤ q - p := by omega
    have hneg_abs : Int.natAbs (p - q) = Int.natAbs (q - p) := by
      have heq : p - q = -(q - p) := by omega
      rw [heq, Int.natAbs_neg]
    rw [hneg_abs, ofNat_natAbs_nonneg (q - p) hnonneg]
    have hneg_le : -(2 * e - m) ≤ m := by omega
    have hmul : -(2 * e - m) * (q - p) ≤ m * (q - p) :=
      Int.mul_le_mul_of_nonneg_right hneg_le hnonneg
    have heq : (2 * e - m) * (p - q) = -(2 * e - m) * (q - p) := by
      have hsub : p - q = -(q - p) := by omega
      rw [hsub, Int.mul_neg, Int.neg_mul]
    rw [heq]
    exact hmul

/--
  Theorem 5 (Quantitative safety-liveness frontier, Section 5.1):
  For finite distributions `P_hon, P_adv` over `Fin n` with common denominator `D > 0`
  and any randomized acceptance rule `E : Fin n → Nat` with `0 ≤ E(o) ≤ M` (`M > 0`),
    E_{P_hon}[E] - E_{P_adv}[E] ≤ TV(P_hon, P_adv),
  expressed in exact cross-multiplied integer arithmetic (by `2 * M * D > 0`).
-/
theorem quantitative_frontier_bound
    {n D : Nat} (_hD : 0 < D) (M : Nat)
    (P_hon P_adv : FinDist n D)
    (E : Fin n → Nat) (hE : ∀ i, E i ≤ M) :
    2 * ((expNum P_hon E : Int) - (expNum P_adv E : Int)) ≤
      (M : Int) * (tvDoubleNum P_hon P_adv : Int) := by
  have hDiffSum :
      sumFinInt n (fun i => (P_hon.weight i : Int) - (P_adv.weight i : Int)) = 0 := by
    rw [sumFinInt_sub]
    rw [← sumFinInt_ofNat n P_hon.weight, ← sumFinInt_ofNat n P_adv.weight]
    rw [P_hon.total_eq, P_adv.total_eq]
    omega
  have hLHS :
      2 * ((expNum P_hon E : Int) - (expNum P_adv E : Int)) =
      sumFinInt n (fun i => (2 * (E i : Int) - (M : Int)) *
        ((P_hon.weight i : Int) - (P_adv.weight i : Int))) := by
    have hExpH : (expNum P_hon E : Int) =
        sumFinInt n (fun i => (E i : Int) * (P_hon.weight i : Int)) := by
      unfold expNum
      rw [sumFinInt_ofNat]
      rfl
    have hExpA : (expNum P_adv E : Int) =
        sumFinInt n (fun i => (E i : Int) * (P_adv.weight i : Int)) := by
      unfold expNum
      rw [sumFinInt_ofNat]
      rfl
    rw [hExpH, hExpA, ← sumFinInt_sub, ← sumFinInt_mul_left]
    have hMzero : (M : Int) * sumFinInt n (fun i => (P_hon.weight i : Int) - (P_adv.weight i : Int)) = 0 := by
      rw [hDiffSum, Int.mul_zero]
    rw [← sumFinInt_mul_left] at hMzero
    have hCombine :
        sumFinInt n (fun i => 2 * ((E i : Int) * (P_hon.weight i : Int) - (E i : Int) * (P_adv.weight i : Int))) -
        sumFinInt n (fun i => (M : Int) * ((P_hon.weight i : Int) - (P_adv.weight i : Int))) =
        sumFinInt n (fun i => (2 * (E i : Int) - (M : Int)) *
          ((P_hon.weight i : Int) - (P_adv.weight i : Int))) := by
      rw [← sumFinInt_sub]
      congr 1
      funext i
      rw [← Int.mul_sub, Int.sub_mul]
      rw [Int.mul_assoc]
    omega
  rw [hLHS]
  have hRHS :
      (M : Int) * (tvDoubleNum P_hon P_adv : Int) =
      sumFinInt n (fun i => (M : Int) * Int.ofNat (Int.natAbs ((P_hon.weight i : Int) - (P_adv.weight i : Int)))) := by
    unfold tvDoubleNum
    rw [sumFinInt_ofNat, ← sumFinInt_mul_left]
    rfl
  rw [hRHS]
  apply sumFinInt_le
  intro i
  exact pointwise_tv_ineq (E i : Int) (M : Int) (P_hon.weight i : Int) (P_adv.weight i : Int)
    (by omega) (Int.ofNat_le.mpr (hE i))

/-- Variational upper bound: `|P_hon(A) - P_adv(A)| ≤ TV(P_hon, P_adv)` for any event `A`. -/
theorem tv_equiv_event_bound
    {n D : Nat} (hD : 0 < D)
    (P_hon P_adv : FinDist n D) (A : Fin n → Bool) :
    2 * ((Int.natAbs ((eventProbNum P_hon A : Int) - (eventProbNum P_adv A : Int))) : Int) ≤
      (tvDoubleNum P_hon P_adv : Int) := by
  let E : Fin n → Nat := fun i => if A i then 1 else 0
  have hE : ∀ i, E i ≤ 1 := fun i => by
    dsimp [E]
    cases A i <;> decide
  have hExpH : expNum P_hon E = eventProbNum P_hon A := by
    apply sumFinNat_eq_of_pointwise
    intro i
    dsimp [E]
    cases A i <;> simp
  have hExpA : expNum P_adv E = eventProbNum P_adv A := by
    apply sumFinNat_eq_of_pointwise
    intro i
    dsimp [E]
    cases A i <;> simp
  have hFwd := quantitative_frontier_bound hD 1 P_hon P_adv E hE
  rw [hExpH, hExpA] at hFwd
  have hBwd := quantitative_frontier_bound hD 1 P_adv P_hon E hE
  have hTvSymm : tvDoubleNum P_adv P_hon = tvDoubleNum P_hon P_adv := by
    apply sumFinNat_eq_of_pointwise
    intro i
    have hNeg : ((P_adv.weight i : Int) - (P_hon.weight i : Int)) =
        -((P_hon.weight i : Int) - (P_adv.weight i : Int)) := by omega
    rw [hNeg, Int.natAbs_neg]
  rw [hExpA, hExpH, hTvSymm] at hBwd
  by_cases hNonneg : 0 ≤ (eventProbNum P_hon A : Int) - (eventProbNum P_adv A : Int)
  · rw [ofNat_natAbs_nonneg _ hNonneg]
    omega
  · have hNegNonneg : 0 ≤ (eventProbNum P_adv A : Int) - (eventProbNum P_hon A : Int) := by omega
    have hSwap : Int.natAbs ((eventProbNum P_hon A : Int) - (eventProbNum P_adv A : Int)) =
        Int.natAbs ((eventProbNum P_adv A : Int) - (eventProbNum P_hon A : Int)) := by
      have heq : (eventProbNum P_hon A : Int) - (eventProbNum P_adv A : Int) =
          -((eventProbNum P_adv A : Int) - (eventProbNum P_hon A : Int)) := by omega
      rw [heq, Int.natAbs_neg]
    rw [hSwap, ofNat_natAbs_nonneg _ hNegNonneg]
    omega

/-- Optimal Neyman-Pearson event `A* = {o : P_adv(o) ≤ P_hon(o)}` attains `TV(P_hon, P_adv)`. -/
def neymanPearsonEvent {n D : Nat} (P_hon P_adv : FinDist n D) : Fin n → Bool :=
  fun i => decide (P_adv.weight i ≤ P_hon.weight i)

private theorem sumFinInt_ext (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [h ⟨k, Nat.lt_succ_self k⟩, ih _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem tv_optimal_event_attains
    {n D : Nat} (P_hon P_adv : FinDist n D) :
    2 * ((eventProbNum P_hon (neymanPearsonEvent P_hon P_adv) : Int) -
         (eventProbNum P_adv (neymanPearsonEvent P_hon P_adv) : Int)) =
      (tvDoubleNum P_hon P_adv : Int) := by
  have hDiffSum :
      sumFinInt n (fun i => (P_hon.weight i : Int) - (P_adv.weight i : Int)) = 0 := by
    rw [sumFinInt_sub, ← sumFinInt_ofNat, ← sumFinInt_ofNat, P_hon.total_eq, P_adv.total_eq]
    omega
  have hIdent :
      ∀ i : Fin n,
        2 * ((if neymanPearsonEvent P_hon P_adv i = true then (P_hon.weight i : Int) else 0) -
             (if neymanPearsonEvent P_hon P_adv i = true then (P_adv.weight i : Int) else 0)) -
        ((P_hon.weight i : Int) - (P_adv.weight i : Int)) =
        (Int.natAbs ((P_hon.weight i : Int) - (P_adv.weight i : Int)) : Int) := by
    intro i
    dsimp [neymanPearsonEvent]
    by_cases h : P_adv.weight i ≤ P_hon.weight i
    · have hd : decide (P_adv.weight i ≤ P_hon.weight i) = true := decide_eq_true h
      rw [hd]
      have hnn : 0 ≤ (P_hon.weight i : Int) - (P_adv.weight i : Int) := by omega
      rw [ofNat_natAbs_nonneg _ hnn]
      simp; omega
    · have hd : decide (P_adv.weight i ≤ P_hon.weight i) = false := decide_eq_false h
      rw [hd]
      have hnn : 0 ≤ (P_adv.weight i : Int) - (P_hon.weight i : Int) := by omega
      have hneg : (P_hon.weight i : Int) - (P_adv.weight i : Int) =
          -((P_adv.weight i : Int) - (P_hon.weight i : Int)) := by omega
      rw [hneg, Int.natAbs_neg, ofNat_natAbs_nonneg _ hnn]
      simp
  have hProbH :
      (eventProbNum P_hon (neymanPearsonEvent P_hon P_adv) : Int) =
      sumFinInt n (fun i => if neymanPearsonEvent P_hon P_adv i = true then (P_hon.weight i : Int) else 0) := by
    unfold eventProbNum
    rw [sumFinInt_ofNat]
    apply sumFinInt_ext
    intro i
    cases neymanPearsonEvent P_hon P_adv i <;> rfl
  have hProbA :
      (eventProbNum P_adv (neymanPearsonEvent P_hon P_adv) : Int) =
      sumFinInt n (fun i => if neymanPearsonEvent P_hon P_adv i = true then (P_adv.weight i : Int) else 0) := by
    unfold eventProbNum
    rw [sumFinInt_ofNat]
    apply sumFinInt_ext
    intro i
    cases neymanPearsonEvent P_hon P_adv i <;> rfl
  have hSumEq :
      sumFinInt n (fun i =>
        2 * ((if neymanPearsonEvent P_hon P_adv i = true then (P_hon.weight i : Int) else 0) -
             (if neymanPearsonEvent P_hon P_adv i = true then (P_adv.weight i : Int) else 0)) -
        ((P_hon.weight i : Int) - (P_adv.weight i : Int))) =
      (tvDoubleNum P_hon P_adv : Int) := by
    unfold tvDoubleNum
    rw [sumFinInt_ofNat]
    exact sumFinInt_ext n _ _ hIdent
  rw [sumFinInt_sub, sumFinInt_mul_left, sumFinInt_sub, hDiffSum] at hSumEq
  rw [hProbH, hProbA]
  omega

/--
  Reduction to exact model (Theorem 5 -> Theorem 1):
  When `TV(P_hon, P_adv) = 0`, any zero-false-accept executor has zero honest acceptance.
-/
theorem tv_zero_recovers_collapse_wall
    {n D : Nat} (hD : 0 < D) (M : Nat)
    (P_hon P_adv : FinDist n D)
    (E : Fin n → Nat) (hE : ∀ i, E i ≤ M)
    (hTV0 : tvDoubleNum P_hon P_adv = 0)
    (hSafe : expNum P_adv E = 0) :
    expNum P_hon E = 0 := by
  have hBound := quantitative_frontier_bound hD M P_hon P_adv E hE
  rw [hTV0, hSafe] at hBound
  omega

theorem tv_zero_iff_pointwise_eq
    {n D : Nat} (P_hon P_adv : FinDist n D) :
    tvDoubleNum P_hon P_adv = 0 ↔ ∀ i, P_hon.weight i = P_adv.weight i := by
  unfold tvDoubleNum
  rw [sumFinNat_eq_zero_iff]
  constructor
  · intro h i
    have hi := Int.natAbs_eq_zero.mp (h i)
    omega
  · intro h i
    rw [h i]
    simp

/-! ## Section 5.2: Definitions 7-8, Hypotheses (H6.1)-(H6.4), Theorem 6 -/

/-- Weighted finite outcome model bridging Definitions 7-8 and Theorem 6. -/
structure WeightedWorlds (m W_tot : Nat) where
  wt : Fin m → Nat
  total_eq : sumFinNat m wt = W_tot

/-- Event probability numerator over `WeightedWorlds`. -/
def worldProbNum {m W_tot : Nat} (W : WeightedWorlds m W_tot) (ev : Fin m → Bool) : Nat :=
  sumFinNat m (fun i => if ev i then W.wt i else 0)

/--
  Definition 7 & Hypotheses (H6.1)-(H6.3) — Fail-open lower bound (Theorem 6.1):
  `verifyS0 : Obs → Req → Bool` is `Verify_{Σ_0}(o, x)`, `unauth : Fin m → Bool` records
  worlds lacking an honest eligible quorum, and `E : Obs → Req → Nat` (scaled by `M > 0`)
  models `(H6.1)` (depends only on `o, x`). Under `(H6.2)` (`verifyS0 = false → E = 0`)
  and `E = M` whenever `verifyS0 = true`, unauthorized acceptance is at least `eps_forge`
  (and exact equality under `(H6.2)`).
-/
private theorem mul_sumFinNat_bool (n M : Nat) (b : Fin n → Bool) (w : Fin n → Nat) :
    M * sumFinNat n (fun i => if b i then w i else 0) =
      sumFinNat n (fun i => if b i then M * w i else 0) := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, Nat.mul_add]
    congr 1
    · cases b ⟨k, Nat.lt_succ_self k⟩ <;> simp
    · exact ih (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
               (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem thm6_fail_open_lower_bound
    {m W_tot : Nat} {Obs Req : Type}
    (W : WeightedWorlds m W_tot)
    (obsOf : Fin m → Obs)
    (unauth : Fin m → Bool)
    (verifyS0 : Obs → Req → Bool)
    (x : Req)
    (M : Nat)
    (E : Obs → Req → Nat)
    (_hH62 : ∀ o, verifyS0 o x = false → E o x = 0)
    (hAcceptValid : ∀ o, verifyS0 o x = true → E o x = M) :
    M * worldProbNum W (fun i => verifyS0 (obsOf i) x && unauth i) ≤
      sumFinNat m (fun i => if unauth i then E (obsOf i) x * W.wt i else 0) := by
  unfold worldProbNum
  rw [mul_sumFinNat_bool]
  apply sumFinNat_le
  intro i
  cases hV : verifyS0 (obsOf i) x <;> cases hU : unauth i <;> simp [hV, hU]
  exact Nat.le_of_eq (congrArg (· * W.wt i) (hAcceptValid (obsOf i) hV).symm)

/-- Under (H6.2) (`verifyS0 = false → E = 0`) and `E = M` on `verifyS0 = true`, unauthorized accept equals `ε_forge`. -/
theorem thm6_fail_open_exact_under_H62
    {m W_tot : Nat} {Obs Req : Type}
    (W : WeightedWorlds m W_tot)
    (obsOf : Fin m → Obs)
    (unauth : Fin m → Bool)
    (verifyS0 : Obs → Req → Bool)
    (x : Req)
    (M : Nat)
    (E : Obs → Req → Nat)
    (hH62 : ∀ o, verifyS0 o x = false → E o x = 0)
    (hAcceptValid : ∀ o, verifyS0 o x = true → E o x = M) :
    M * worldProbNum W (fun i => verifyS0 (obsOf i) x && unauth i) =
      sumFinNat m (fun i => if unauth i then E (obsOf i) x * W.wt i else 0) := by
  unfold worldProbNum
  rw [mul_sumFinNat_bool]
  apply sumFinNat_eq_of_pointwise
  intro i
  cases hV : verifyS0 (obsOf i) x <;> cases hU : unauth i <;> simp [hV, hU]
  · simp [hH62 (obsOf i) hV]
  · exact congrArg (· * W.wt i) (hAcceptValid (obsOf i) hV).symm

/--
  Theorem 6.2 (Global suite break invariance across threshold inflation):
  Under suite-level forgery (`Verify_{Σ_0}(o, x)` holds on forged world outcomes),
  raising a threshold parameter `k1 ≤ k2` on `Σ_0` does not attenuate the `ε_forge`
  fail-open lower bound whenever the executor accepts on `Verify_{Σ_0} = 1`.
-/
theorem thm6_threshold_suite_break_invariant
    {m W_tot : Nat} {Obs Req : Type}
    (W : WeightedWorlds m W_tot)
    (obsOf : Fin m → Obs)
    (unauth : Fin m → Bool)
    (verifyS0 : Nat → Obs → Req → Bool)
    (k1 k2 : Nat) (_hk : k1 ≤ k2)
    (hSuiteBreak : ∀ o x, verifyS0 k2 o x = verifyS0 k1 o x)
    (x : Req) (M : Nat) (E : Obs → Req → Nat)
    (hH62 : ∀ o, verifyS0 k2 o x = false → E o x = 0)
    (hAcceptValid : ∀ o, verifyS0 k2 o x = true → E o x = M) :
    M * worldProbNum W (fun i => verifyS0 k1 (obsOf i) x && unauth i) ≤
      sumFinNat m (fun i => if unauth i then E (obsOf i) x * W.wt i else 0) := by
  have hEq :
      worldProbNum W (fun i => verifyS0 k1 (obsOf i) x && unauth i) =
      worldProbNum W (fun i => verifyS0 k2 (obsOf i) x && unauth i) := by
    apply sumFinNat_eq_of_pointwise
    intro i
    dsimp
    rw [(hSuiteBreak (obsOf i) x).symm]
  rw [hEq]
  exact thm6_fail_open_lower_bound W obsOf unauth (verifyS0 k2) x M E hH62 hAcceptValid

/--
  Definition 8 & Theorem 6.3 (Fréchet bound, unconditional):
  For any events `A` (`Verify_{Σ_0} = 1` in unauthorized world) and `B` (`Verify_{Σ_aux} = 1`
  in unauthorized world), `Pr[A ∧ B] ≤ min(Pr[A], Pr[B])`.
-/
theorem conjunctive_frechet_bound
    {m W_tot : Nat} (W : WeightedWorlds m W_tot) (A B : Fin m → Bool) :
    worldProbNum W (fun i => A i && B i) ≤ worldProbNum W A ∧
    worldProbNum W (fun i => A i && B i) ≤ worldProbNum W B := by
  constructor
  · apply sumFinNat_le
    intro i
    cases hA : A i <;> cases hB : B i <;> simp [hA, hB]
  · apply sumFinNat_le
    intro i
    cases hA : A i <;> cases hB : B i <;> simp [hA, hB]

/-- Explicit statistical independence predicate: `Pr[A ∧ B] = Pr[A] * Pr[B]` (cross-multiplied by `W_tot`). -/
def IndependentEvents {m W_tot : Nat} (W : WeightedWorlds m W_tot) (A B : Fin m → Bool) : Prop :=
  worldProbNum W (fun i => A i && B i) * W_tot = worldProbNum W A * worldProbNum W B

/--
  Definition 8, Hypothesis (H6.4), & Theorem 6.3 (Independent product):
  Under explicit statistical independence of `A` and `B`, conjunctive fail-open risk
  equals `eps_0 * eps_aux`.
-/
theorem conjunctive_independent_product
    {m W_tot : Nat} (W : WeightedWorlds m W_tot) (A B : Fin m → Bool)
    (hIndep : IndependentEvents W A B) :
    worldProbNum W (fun i => A i && B i) * W_tot = worldProbNum W A * worldProbNum W B :=
  hIndep

/-- General break-propagation lemma: if `A ⊆ B` and `0 < Pr[A]`, `Pr[B] < 1`, then `Pr[A ∧ B] > Pr[A] * Pr[B]`. -/
theorem subset_break_propagation_destroys_product
    {m W_tot : Nat} (W : WeightedWorlds m W_tot) (A B : Fin m → Bool)
    (hSub : ∀ i, A i = true → B i = true)
    (hPosA : 0 < worldProbNum W A)
    (hLtB : worldProbNum W B < W_tot) :
    worldProbNum W A * worldProbNum W B < worldProbNum W (fun i => A i && B i) * W_tot := by
  have hEq : worldProbNum W (fun i => A i && B i) = worldProbNum W A := by
    apply sumFinNat_eq_of_pointwise
    intro i
    cases hA : A i
    · simp [hA]
    · simp [hA, hSub i hA]
  rw [hEq]
  exact Nat.mul_lt_mul_of_pos_left hLtB hPosA

/--
  Theorem 6.3 (Dependent anchor witness):
  Explicit 4-world witness where break propagation `A ⊆ B` forces `Pr[A ∧ B] = Pr[A] = 1/4 > 1/8 = Pr[A] * Pr[B]`.
-/
def depWitnessW : WeightedWorlds 4 4 where
  wt := fun _ => 1
  total_eq := by decide

def depWitnessA : Fin 4 → Bool := fun i => decide (i.val = 0)
def depWitnessB : Fin 4 → Bool := fun i => decide (i.val < 2)

theorem dependent_anchor_destroys_product :
    (∀ i, depWitnessA i = true → depWitnessB i = true) ∧
    worldProbNum depWitnessW (fun i => depWitnessA i && depWitnessB i) = worldProbNum depWitnessW depWitnessA ∧
    worldProbNum depWitnessW depWitnessA * worldProbNum depWitnessW depWitnessB <
      worldProbNum depWitnessW (fun i => depWitnessA i && depWitnessB i) * 4 := by
  decide

/-! ## Section 6.1: Definitions 9-10, Hypotheses (H7.1)-(H8.2), Theorems 7-8 -/

/-- Base epoch/world structures mirroring `CollapseWall.lean` for direct V3 fleet lifting. -/
structure Route where
  val : Fin 3

def Route.Ord : Route := ⟨⟨0, by decide⟩⟩
def Route.Ren : Route := ⟨⟨1, by decide⟩⟩
def Route.Rec : Route := ⟨⟨2, by decide⟩⟩

structure Policy (Principal : Type) where
  eligible : Route → Principal → Prop
  quorum : Route → Nat

abbrev Req (Act ProposalId Principal : Type) :=
  Sum Act (Sum (ProposalId × Policy Principal) (ProposalId × Policy Principal))

def Req.Ord {Act ProposalId Principal : Type} (a : Act) : Req Act ProposalId Principal :=
  Sum.inl a

def Req.Ren {Act ProposalId Principal : Type} (rho : ProposalId) (P' : Policy Principal) :
    Req Act ProposalId Principal :=
  Sum.inr (Sum.inl (rho, P'))

def Req.route {Act ProposalId Principal : Type} : Req Act ProposalId Principal → Route
  | Sum.inl _ => Route.Ord
  | Sum.inr (Sum.inl _) => Route.Ren
  | Sum.inr (Sum.inr _) => Route.Rec

structure AuthState (Act ProposalId Principal App : Type) where
  epoch : Nat
  policy : Policy Principal
  appState : App
  openReqs : Req Act ProposalId Principal → Prop
  admitted : Req Act ProposalId Principal → Principal → Prop
  consumed : Act → Prop

abbrev HonestyLog (Domain Act ProposalId Principal : Type) :=
  Domain → Nat → Policy Principal → Req Act ProposalId Principal → Principal → Prop

def HonestQuorum {Domain Act ProposalId Principal : Type}
    (H : HonestyLog Domain Act ProposalId Principal)
    (d : Domain) (e : Nat) (P : Policy Principal)
    (x : Req Act ProposalId Principal) : Prop :=
  ∃ L : List Principal,
    L.Nodup ∧
    L.length ≥ P.quorum (Req.route x) ∧
    ∀ p ∈ L, P.eligible (Req.route x) p ∧ H d e P x p

structure Regime where
  isBroken : Bool

def Regime.intact : Regime := ⟨false⟩
def Regime.broken : Regime := ⟨true⟩

structure World (Domain Act ProposalId Principal App : Type) where
  domain : Domain
  state : AuthState Act ProposalId Principal App
  honesty : HonestyLog Domain Act ProposalId Principal
  regime : Regime

structure System (Domain Act ProposalId Principal App Suite Transcript Obs : Type) where
  suiteValid : Suite → Domain → Nat → Policy Principal → Req Act ProposalId Principal → Transcript → Prop
  rhoExec : World Domain Act ProposalId Principal App → Transcript → Obs

def StrongBreak {Domain Act ProposalId Principal App Suite Transcript Obs : Type}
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

/-- Definition 9: N-executor fleet timing/detection profile `(t_retire, t_d)`. -/
structure FleetTiming (N : Nat) where
  tRetire : Fin N → Nat
  tDetect : Fin N → Nat

/-- Definition 10: Fleet-level execution rule `E_fleet(o, x) = 1 ↔ ∃ R ∈ R_fam, ∀ i ∈ R, E_i(o, x) = 1`. -/
def fleetAccept {N : Nat} (R_fam : (Fin N → Bool) → Prop) (E : Fin N → Bool) : Prop :=
  ∃ R : Fin N → Bool, R_fam R ∧ ∀ i : Fin N, R i = true → E i = true

/--
  Theorem 7 (Part 1: Straggler fallback collapse, Definitions 9-10, Hypotheses H7.1-H7.2):
  If at time `t ≥ t_b`, some admissible routing/quorum set `R ∈ R_fam` relies on
  `Σ_0`-only observations `E_s0 i (M.rhoExec w tau) x` (H7.1) and `StrongBreak M sig0`
  holds (H7.2), then either the fleet rejects every `Σ_0`-valid honest world on that route
  (severing it fleet-wide), or there exists a forged world `w_adv` lacking an honest quorum
  for which `fleetAccept` accepts.
-/
theorem straggler_window_fallback_collapse
    {Domain Act ProposalId Principal App Suite Transcript Obs : Type}
    {N : Nat}
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (hBreak : StrongBreak M sig0)
    (R_fam : (Fin N → Bool) → Prop)
    (R : Fin N → Bool) (hR : R_fam R)
    (E_s0 : Fin N → Obs → Req Act ProposalId Principal → Bool)
    (x : Req Act ProposalId Principal) :
    (∀ (w_hon : World Domain Act ProposalId Principal App) (tau : Transcript),
      w_hon.regime = Regime.broken →
      M.suiteValid sig0 w_hon.domain w_hon.state.epoch w_hon.state.policy x tau →
      HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x →
      ¬ (∀ i : Fin N, R i = true → E_s0 i (M.rhoExec w_hon tau) x = true))
    ∨
    (∃ (w_adv : World Domain Act ProposalId Principal App) (tau : Transcript),
      w_adv.regime = Regime.broken ∧
      M.suiteValid sig0 w_adv.domain w_adv.state.epoch w_adv.state.policy x tau ∧
      ¬ HonestQuorum w_adv.honesty w_adv.domain w_adv.state.epoch w_adv.state.policy x ∧
      fleetAccept R_fam (fun i => E_s0 i (M.rhoExec w_adv tau) x)) := by
  by_cases hReject :
    ∀ (w_hon : World Domain Act ProposalId Principal App) (tau : Transcript),
      w_hon.regime = Regime.broken →
      M.suiteValid sig0 w_hon.domain w_hon.state.epoch w_hon.state.policy x tau →
      HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x →
      ¬ (∀ i : Fin N, R i = true → E_s0 i (M.rhoExec w_hon tau) x = true)
  · exact Or.inl hReject
  · right
    have hex : ∃ (w_hon : World Domain Act ProposalId Principal App) (tau : Transcript),
        w_hon.regime = Regime.broken ∧
        M.suiteValid sig0 w_hon.domain w_hon.state.epoch w_hon.state.policy x tau ∧
        HonestQuorum w_hon.honesty w_hon.domain w_hon.state.epoch w_hon.state.policy x ∧
        (∀ i : Fin N, R i = true → E_s0 i (M.rhoExec w_hon tau) x = true) := by
      apply Classical.byContradiction
      intro hNo
      apply hReject
      intro w_hon tau hr hv hh hAll
      exact hNo ⟨w_hon, tau, hr, hv, hh, hAll⟩
    rcases hex with ⟨w_hon, tau, hReg, hVal, hHon, hAll⟩
    obtain ⟨w_adv, hd, hs, hRegAdv, hNoHon, hObs⟩ := hBreak w_hon x tau hReg hVal hHon
    refine ⟨w_adv, tau, hRegAdv, ?_, hNoHon, ?_⟩
    · rw [hd, hs]
      exact hVal
    · refine ⟨R, hR, ?_⟩
      intro i hi
      rw [← hObs]
      exact hAll i hi

/-- General quorum window: a `Σ_0`-only quorum exists at `t` iff `∃ R ∈ R_fam, ∀ i ∈ R, t < t_retire(i)`. -/
def QuorumPreRetireAt {N : Nat} (ft : FleetTiming N) (R_fam : (Fin N → Bool) → Prop) (t : Nat) : Prop :=
  ∃ R : Fin N → Bool, R_fam R ∧ ∀ i : Fin N, R i = true → t < ft.tRetire i

/-- Under singleton admissibility `{i*} ∈ R_fam`, pre-retirement extends up to `t_retire(i*)`. -/
theorem singleton_admissibility_recovers_max_retire
    {N : Nat} (ft : FleetTiming N) (R_fam : (Fin N → Bool) → Prop)
    (i_star : Fin N)
    (hSingleton : R_fam (fun j => decide (j = i_star)))
    (t : Nat) (ht : t < ft.tRetire i_star) :
    QuorumPreRetireAt ft R_fam t := by
  refine ⟨fun j => decide (j = i_star), hSingleton, ?_⟩
  intro j hj
  have heq : j = i_star := of_decide_eq_true hj
  rw [heq]
  exact ht

/--
  Audit Gap Witness for Theorem 7 (Singleton vs. General Quorum Window):
  For a 3-node 2-of-3 quorum fleet with `t_retire = [1, 1, 10]`, at `t = 5 < max_i t_retire(i) = 10`,
  NO admissible 2-of-3 quorum has all members pre-retirement (`¬ QuorumPreRetireAt`).
  Thus Theorem 7's interval `[t_b, max_i t_retire(i))` implicitly assumes singleton admissibility
  (or disjunctive compatibility), whereas general `R` has window `[t_b, max_{R ∈ R} min_{i ∈ R} t_retire(i))`.
-/
def twoOfThreeQuorum (R : Fin 3 → Bool) : Prop :=
  (if R ⟨0, by decide⟩ then 1 else 0) +
  (if R ⟨1, by decide⟩ then 1 else 0) +
  (if R ⟨2, by decide⟩ then 1 else 0) ≥ 2

def gapTiming3 : FleetTiming 3 where
  tRetire := fun i => if i.val = 2 then 10 else 1
  tDetect := fun _ => 0

theorem strict_quorum_closes_before_max_retire :
    5 < gapTiming3.tRetire ⟨2, by decide⟩ ∧
    ¬ QuorumPreRetireAt gapTiming3 twoOfThreeQuorum 5 := by
  constructor
  · decide
  · rintro ⟨R, hQ, hPre⟩
    have h0 : R ⟨0, by decide⟩ = false := by
      cases hR0 : R ⟨0, by decide⟩ with
      | false => rfl
      | true =>
        have hlt := hPre ⟨0, by decide⟩ hR0
        simp [gapTiming3] at hlt
    have h1 : R ⟨1, by decide⟩ = false := by
      cases hR1 : R ⟨1, by decide⟩ with
      | false => rfl
      | true =>
        have hlt := hPre ⟨1, by decide⟩ hR1
        simp [gapTiming3] at hlt
    dsimp [twoOfThreeQuorum] at hQ
    have h0' : R 0 = false := h0
    have h1' : R 1 = false := h1
    rw [h0', h1'] at hQ
    cases hR2 : R 2 <;> simp [hR2] at hQ

/--
  Theorem 7 (Part 2: Asymmetric detection split-brain witness):
  Constructive 2-executor witness with `t_b = 10 < t_d(0) = 12 < t = 13 < t_d(1) = 15`:
  executor 0 fails closed at `(epoch = 0, policy = 0)` while executor 1 accepts a forged
  `Σ_0` migration to `(epoch = 1, policy = 1)`.
-/
def nodePolicyAt (t_detect : Nat) (t : Nat) (sig0MigValid : Bool) : Nat × Nat :=
  if t ≥ t_detect then
    (0, 0) -- failed closed after detection
  else if sig0MigValid then
    (1, 1) -- undetected node accepts forged migration to (epoch 1, P_adv = 1)
  else
    (0, 0)

theorem asymmetric_detection_split_brain :
    let t_b := 10
    let t_d0 := 12
    let t_d1 := 15
    let t := 13
    t_b < t_d0 ∧ t_d0 < t ∧ t < t_d1 ∧
    nodePolicyAt t_d0 t true = (0, 0) ∧
    nodePolicyAt t_d1 t true = (1, 1) ∧
    nodePolicyAt t_d0 t true ≠ nodePolicyAt t_d1 t true := by
  decide

/-! ## Section 6.1: Hypotheses (H8.1)-(H8.2) & Theorem 8 (Three-Phase Cutover) -/

/-- Three-phase cutover states: `Pre` (Phase 1) -> `Conj` (Phase 2) -> `Ret` (Phase 3). -/
structure Phase where
  val : Fin 3

def Phase.Pre  : Phase := ⟨⟨0, by decide⟩⟩
def Phase.Conj : Phase := ⟨⟨1, by decide⟩⟩
def Phase.Ret  : Phase := ⟨⟨2, by decide⟩⟩

theorem Phase.pre_ne_conj : Phase.Pre ≠ Phase.Conj := by
  intro h; cases h

theorem Phase.pre_ne_ret : Phase.Pre ≠ Phase.Ret := by
  intro h; cases h

theorem Phase.eq_conj_or_ret_of_ne_pre (ph : Phase) (h : ph ≠ Phase.Pre) :
    ph = Phase.Conj ∨ ph = Phase.Ret := by
  rcases ph with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact False.elim (h rfl)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact Or.inr rfl

/-- Fleet-wide Phase 2 barrier predicate: no executor remains in `Phase.Pre`. -/
def BarrierPredicate {N : Nat} (phi : Fin N → Phase) : Prop :=
  ∀ i : Fin N, phi i ≠ Phase.Pre

/-- Explicit non-emptiness condition `∅ ∉ R` required for Theorem 8 fleet soundness. -/
def NonEmptyQuorums {N : Nat} (R_fam : (Fin N → Bool) → Prop) : Prop :=
  ∀ R : Fin N → Bool, R_fam R → ∃ i : Fin N, R i = true

/-- Hypothesis (H8.1): Once in `Conj` or `Ret`, `E_i` requires `E_aux` (`Σ_1`) to pass. -/
def Phase2Conjunction {Obs AuxObs Req : Type} {N : Nat}
    (phi : Fin N → Phase)
    (E : Fin N → Obs × AuxObs → Req → Bool)
    (E_aux : AuxObs → Req → Bool) (x : Req) : Prop :=
  ∀ (i : Fin N) (o1 : Obs) (o2 : AuxObs),
    (phi i = Phase.Conj ∨ phi i = Phase.Ret) →
    E i (o1, o2) x = true →
    E_aux o2 x = true

/-- Orthogonal soundness of `Σ_1` across `t_b` (explicitly needed for Theorem 8). -/
def Sigma1SoundAcrossBreak {Domain Act ProposalId Principal App Transcript AuxObs : Type}
    (rhoAux : World Domain Act ProposalId Principal App → Transcript → AuxObs)
    (E_aux : AuxObs → Req Act ProposalId Principal → Bool) : Prop :=
  ∀ (w : World Domain Act ProposalId Principal App)
    (x : Req Act ProposalId Principal)
    (tau : Transcript),
    E_aux (rhoAux w tau) x = true →
    HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x

/--
  Hypothesis (H8.2) derived from (H8.1) + NonEmptyQuorums (`∅ ∉ R`):
  Once `BarrierPredicate phi` holds, no admissible quorum `R ∈ R_fam` can succeed when
  `E_aux` (`Σ_1`) rejects (no `Σ_0`-only acceptance path remains).
-/
theorem barrier_eliminates_s0_only_route
    {Obs AuxObs Req : Type} {N : Nat}
    (R_fam : (Fin N → Bool) → Prop)
    (hNonEmpty : NonEmptyQuorums R_fam)
    (phi : Fin N → Phase)
    (hBarrier : BarrierPredicate phi)
    (E : Fin N → Obs × AuxObs → Req → Bool)
    (E_aux : AuxObs → Req → Bool)
    (o1 : Obs) (o2 : AuxObs) (x : Req)
    (hH81 : Phase2Conjunction phi E E_aux x)
    (hAuxFail : E_aux o2 x = false) :
    ¬ fleetAccept R_fam (fun i => E i (o1, o2) x) := by
  rintro ⟨R, hR, hAll⟩
  obtain ⟨i, hi⟩ := hNonEmpty R hR
  have hAcc : E i (o1, o2) x = true := hAll i hi
  have hPh : phi i = Phase.Conj ∨ phi i = Phase.Ret :=
    Phase.eq_conj_or_ret_of_ne_pre (phi i) (hBarrier i)
  have hAuxTrue : E_aux o2 x = true := hH81 i o1 o2 hPh hAcc
  rw [hAuxFail] at hAuxTrue
  cases hAuxTrue

/--
  Theorem 8 (Three-phase conjunctive cutover safety, Hypotheses H8.1-H8.2):
  Under `NonEmptyQuorums R_fam` (`∅ ∉ R`), `(H8.1)` (`Phase2Conjunction`), and
  `Sigma1SoundAcrossBreak` (`Σ_1` remains sound across `t_b`), once every executor has
  entered Phase 2 (`BarrierPredicate phi`, i.e. `∀ i, phi i ≠ Phase.Pre`), fleet-level
  acceptance unconditionally guarantees `HonestQuorum` across `t_b` without synchronized clocks.
  (Notice `(H8.2)` is satisfied because every `R ∈ R_fam` contains some `i` requiring `Σ_1`.)
-/
theorem phase2_barrier_eliminates_straggler
    {Domain Act ProposalId Principal App Suite Transcript Obs AuxObs : Type}
    {N : Nat}
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (rhoAux : World Domain Act ProposalId Principal App → Transcript → AuxObs)
    (R_fam : (Fin N → Bool) → Prop)
    (hNonEmpty : NonEmptyQuorums R_fam)
    (phi : Fin N → Phase)
    (hBarrier : BarrierPredicate phi)
    (E : Fin N → Obs × AuxObs → Req Act ProposalId Principal → Bool)
    (E_aux : AuxObs → Req Act ProposalId Principal → Bool)
    (x : Req Act ProposalId Principal)
    (hH81 : Phase2Conjunction phi E E_aux x)
    (hSound1 : Sigma1SoundAcrossBreak rhoAux E_aux)
    (w : World Domain Act ProposalId Principal App)
    (tau : Transcript)
    (hFleet : fleetAccept R_fam (fun i => E i (M.rhoExec w tau, rhoAux w tau) x)) :
    HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x := by
  rcases hFleet with ⟨R, hR, hAll⟩
  obtain ⟨i, hi⟩ := hNonEmpty R hR
  have hAccI : E i (M.rhoExec w tau, rhoAux w tau) x = true := hAll i hi
  have hPhI : phi i = Phase.Conj ∨ phi i = Phase.Ret :=
    Phase.eq_conj_or_ret_of_ne_pre (phi i) (hBarrier i)
  have hAux : E_aux (rhoAux w tau) x = true :=
    hH81 i (M.rhoExec w tau) (rhoAux w tau) hPhI hAccI
  exact hSound1 w x tau hAux

/--
  Audit Gap Witness for Theorem 8 (Necessity of `∅ ∉ R`):
  If `∅ ∈ R_fam`, then `fleetAccept R_fam (fun _ => false)` is vacuously `True`,
  allowing fleet acceptance even when every executor is in `Phase.Conj` and rejects!
-/
theorem empty_quorum_breaks_theorem8 :
    let R_fam : (Fin 2 → Bool) → Prop := fun R => R = (fun _ => false)
    let phi : Fin 2 → Phase := fun _ => Phase.Conj
    let E : Fin 2 → Bool := fun _ => false
    BarrierPredicate phi ∧
    (∀ i, E i = false) ∧
    fleetAccept R_fam E := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact Phase.pre_ne_conj.symm
  · intro i
    rfl
  · refine ⟨fun _ => false, rfl, ?_⟩
    intro i hi
    cases hi

/--
  Theorem 8 (Part 2: Mid-Phase 1 break causes partial dead-epoch lock):
  If `t_b` occurs while some executor `i` remains in `Phase.Pre`, and node `i`'s
  in-band phase-upgrade executor `E_upg` acts solely on `Σ_0`-observations `rhoExec`
  while preserving provenance, then `StrongBreak M sig0` forces `E_upg` to reject
  the upgrade request `x_upg` (locking node `i` in `Phase.Pre`).
-/
theorem mid_phase1_break_partial_lock
    {Domain Act ProposalId Principal App Suite Transcript Obs : Type}
    {N : Nat}
    (M : System Domain Act ProposalId Principal App Suite Transcript Obs)
    (sig0 : Suite)
    (hBreak : StrongBreak M sig0)
    (phi : Fin N → Phase)
    (i : Fin N)
    (_hPre : phi i = Phase.Pre)
    (E_upg : Obs → Req Act ProposalId Principal → Bool)
    (hProv : ∀ (w' : World Domain Act ProposalId Principal App)
               (x' : Req Act ProposalId Principal) (tau' : Transcript),
      M.suiteValid sig0 w'.domain w'.state.epoch w'.state.policy x' tau' →
      E_upg (M.rhoExec w' tau') x' = true →
      HonestQuorum w'.honesty w'.domain w'.state.epoch w'.state.policy x')
    (w : World Domain Act ProposalId Principal App)
    (hRegime : w.regime = Regime.broken)
    (x_upg : Req Act ProposalId Principal)
    (tau : Transcript)
    (hValid : M.suiteValid sig0 w.domain w.state.epoch w.state.policy x_upg tau) :
    E_upg (M.rhoExec w tau) x_upg = false := by
  cases hDec : E_upg (M.rhoExec w tau) x_upg with
  | false => rfl
  | true =>
    have hHon : HonestQuorum w.honesty w.domain w.state.epoch w.state.policy x_upg :=
      hProv w x_upg tau hValid hDec
    obtain ⟨w_adv, hd, hs, _, hNoHon, hObs⟩ := hBreak w x_upg tau hRegime hValid hHon
    have hValidAdv : M.suiteValid sig0 w_adv.domain w_adv.state.epoch w_adv.state.policy x_upg tau := by
      rw [hd, hs]
      exact hValid
    have hAccAdv : E_upg (M.rhoExec w_adv tau) x_upg = true := by
      rw [← hObs]
      exact hDec
    exact False.elim (hNoHon (hProv w_adv x_upg tau hValidAdv hAccAdv))

end CollapseWallV3

#print axioms CollapseWallV3.quantitative_frontier_bound
#print axioms CollapseWallV3.tv_equiv_event_bound
#print axioms CollapseWallV3.tv_optimal_event_attains
#print axioms CollapseWallV3.tv_zero_recovers_collapse_wall
#print axioms CollapseWallV3.tv_zero_iff_pointwise_eq
#print axioms CollapseWallV3.thm6_fail_open_lower_bound
#print axioms CollapseWallV3.thm6_fail_open_exact_under_H62
#print axioms CollapseWallV3.thm6_threshold_suite_break_invariant
#print axioms CollapseWallV3.conjunctive_frechet_bound
#print axioms CollapseWallV3.conjunctive_independent_product
#print axioms CollapseWallV3.subset_break_propagation_destroys_product
#print axioms CollapseWallV3.dependent_anchor_destroys_product
#print axioms CollapseWallV3.straggler_window_fallback_collapse
#print axioms CollapseWallV3.singleton_admissibility_recovers_max_retire
#print axioms CollapseWallV3.strict_quorum_closes_before_max_retire
#print axioms CollapseWallV3.asymmetric_detection_split_brain
#print axioms CollapseWallV3.barrier_eliminates_s0_only_route
#print axioms CollapseWallV3.phase2_barrier_eliminates_straggler
#print axioms CollapseWallV3.empty_quorum_breaks_theorem8
#print axioms CollapseWallV3.mid_phase1_break_partial_lock
