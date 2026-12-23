/- Section 4.1 of the working v1.1 manuscript. Sets are predicates.
   No finiteness, disjointness, cover, injectivity, or decidability is assumed. -/
universe u v
namespace ObservationSeparation
variable {I : Type u} {O : Type v}
def Sub (P Q : O → Prop) : Prop := ∀ x, P x → Q x
def EqSet (P Q : O → Prop) : Prop := ∀ x, P x ↔ Q x
def Image (p : I → O) (S : I → Prop) (o : O) : Prop :=
  ∃ i, S i ∧ p i = o
def Range (p : I → O) (o : O) : Prop := ∃ i, p i = o
def Star (p : I → O) (F : I → Prop) (o : O) : Prop :=
  ¬ Image p F o
def Safe (p : I → O) (F : I → Prop) (A : O → Prop) : Prop :=
  ∀ o, ¬ (A o ∧ Image p F o)
def PolicySafe (p : I → O) (F : I → Prop) (A : O → Prop) : Prop :=
  ∀ i, F i → ¬ A (p i)
def Served (p : I → O) (H : I → Prop) (A : O → Prop) (o : O) : Prop :=
  A o ∧ Image p H o
def Smax (p : I → O) (H F : I → Prop) (o : O) : Prop :=
  Image p H o ∧ ¬ Image p F o
def Bmax (p : I → O) (F : I → Prop) (i : I) : Prop :=
  ∀ j, F j → p j ≠ p i
def Cover (H F : I → Prop) : Prop := ∀ i, H i ∨ F i
variable (p : I → O) (H F : I → Prop) (A : O → Prop)
/- A ∩ O_F = ∅ iff A ⊆ O \ O_F. -/
theorem safe_iff_sub_star : Safe p F A ↔ Sub A (Star p F) := by
  constructor
  · intro hs o ha hf
    exact hs o ⟨ha, hf⟩
  · intro hs o h
    exact hs o h.1 h.2
theorem safe_iff_policy_safe : Safe p F A ↔ PolicySafe p F A := by
  constructor
  · intro hs i hi ha
    exact hs (p i) ⟨ha, ⟨i, hi, rfl⟩⟩
  · intro hs o ⟨ha, i, hi, heq⟩
    cases heq
    exact hs i hi ha
theorem star_safe : Safe p F (Star p F) := by
  intro o ⟨hn, hf⟩
  exact hn hf
theorem star_greatest (hs : Safe p F A) : Sub A (Star p F) :=
  (safe_iff_sub_star p F A).mp hs
/- The full safe family is precisely the predicates below Star. -/
theorem safe_family : Safe p F A ↔ Sub A (Star p F) :=
  safe_iff_sub_star p F A
/- Greatest safe accepted instances: the preimage of p(i) misses F. -/
theorem star_instance_iff (i : I) : Star p F (p i) ↔ Bmax p F i := by
  constructor
  · intro hn j hj heq
    exact hn ⟨j, hj, heq⟩
  · intro hb ⟨j, hj, heq⟩
    exact hb j hj heq
theorem safe_instances_bounded (hs : Safe p F A) (i : I) :
    A (p i) → Bmax p F i := by
  intro ha
  exact (star_instance_iff p F i).mp ((star_greatest p F A hs) (p i) ha)
theorem reachable_part :
    EqSet (fun o => Range p o ∧ Star p F o)
      (fun o => Range p o ∧ ¬ Image p F o) := by
  intro o
  rfl
/- Honest service is bounded, and Star realizes the ideal bound. -/
theorem served_bound (hs : Safe p F A) : Sub (Served p H A) (Smax p H F) := by
  intro o ⟨ha, hh⟩
  exact ⟨hh, (star_greatest p F A hs) o ha⟩
theorem star_served : EqSet (Served p H (Star p F)) (Smax p H F) := by
  intro o
  constructor
  · intro ⟨hn, hh⟩
    exact ⟨hh, hn⟩
  · intro ⟨hh, hn⟩
    exact ⟨hn, hh⟩
theorem total_collision (total : Sub (Image p H) (Image p F))
    (hs : Safe p F A) : ∀ o, ¬ Served p H A o := by
  intro o ⟨ha, hh⟩
  exact hs o ⟨ha, total o hh⟩
theorem collision_rejected (hs : Safe p F A) (o : O)
    (hf : Image p F o) : ¬ A o := by
  intro ha
  exact hs o ⟨ha, hf⟩
theorem partial_separation (clean : ∃ o, Smax p H F o)
    (coll : ∃ o, Image p H o ∧ Image p F o) :
    (∃ o, Served p H (Star p F) o) ∧
    (∃ o, Image p H o ∧ ¬ Star p F o) := by
  obtain ⟨c, hc⟩ := clean
  obtain ⟨d, hd, hf⟩ := coll
  exact ⟨⟨c, (star_served p H F c).mpr hc⟩, ⟨d, hd, fun hn => hn hf⟩⟩
theorem empty_policy_safe : Safe p F (fun _ => False) := by
  intro o h
  exact h.1
theorem empty_policy_not_served (o : O) : ¬ Served p H (fun _ => False) o := by
  intro h
  exact h.1
/- Cover suffices for this equality; it can fail without cover. -/
theorem covered_reachable_eq (hc : Cover H F) :
    EqSet (fun o => Range p o ∧ ¬ Image p F o) (Smax p H F) := by
  intro o
  constructor
  · intro ⟨⟨i, heq⟩, hn⟩
    have hh : H i := by
      cases hc i with
      | inl h => exact h
      | inr h => exact False.elim (hn ⟨i, h, heq⟩)
    exact ⟨⟨i, hh, heq⟩, hn⟩
  · intro ⟨⟨i, hh, heq⟩, hn⟩
    exact ⟨⟨i, heq⟩, hn⟩
theorem unreachable_irrelevant (B : O → Prop)
    (agree : ∀ o, Range p o → (A o ↔ B o)) (i : I) :
    A (p i) ↔ B (p i) :=
  agree (p i) ⟨i, rfl⟩
end ObservationSeparation
namespace ObservationSeparation
variable {I : Type u} {O : Type v}
/- Literal preimage-intersection formulation of Bmax. -/
theorem bmax_preimage (p : I → O) (F : I → Prop) (i : I) :
    Bmax p F i ↔ ¬ ∃ j, p j = p i ∧ F j := by
  constructor
  · intro hb ⟨j, heq, hf⟩
    exact hb j hf heq
  · intro hn j hf heq
    exact hn ⟨j, heq, hf⟩
/- The manuscript's three-point non-cover example. -/
inductive Tri where
  | h | f | other
  deriving DecidableEq
def H3 (x : Tri) : Prop := x = Tri.h
def F3 (x : Tri) : Prop := x = Tri.f
def id3 (x : Tri) : Tri := x
theorem example_not_cover : ¬ Cover H3 F3 := by
  intro hc
  cases hc Tri.other with
  | inl h => cases h
  | inr h => cases h
theorem example_reachable (o : Tri) :
    (Range id3 o ∧ ¬ Image id3 F3 o) ↔ (o = Tri.h ∨ o = Tri.other) := by
  cases o <;> simp [Range, Image, id3, F3]
theorem example_smax (o : Tri) : Smax id3 H3 F3 o ↔ o = Tri.h := by
  cases o <;> simp [Smax, Image, id3, H3, F3]
theorem cover_counterexample :
    ¬ EqSet (fun o => Range id3 o ∧ ¬ Image id3 F3 o) (Smax id3 H3 F3) := by
  intro heq
  have h := (heq Tri.other).mp ((example_reachable Tri.other).mpr (Or.inr rfl))
  have impossible := (example_smax Tri.other).mp h
  cases impossible
/- Disjoint instance classes can nevertheless have colliding observations. -/
def HB (x : Bool) : Prop := x = true
def FB (x : Bool) : Prop := x = false
def constant (_ : Bool) : Unit := ()
theorem disjoint_collision :
    (∀ i, ¬ (HB i ∧ FB i)) ∧
    (∃ o, Image constant HB o ∧ Image constant FB o) := by
  constructor
  · intro i ⟨hh, hf⟩
    cases hh
    cases hf
  · exact ⟨(), ⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩
end ObservationSeparation
#print axioms ObservationSeparation.safe_iff_sub_star
#print axioms ObservationSeparation.safe_iff_policy_safe
#print axioms ObservationSeparation.star_safe
#print axioms ObservationSeparation.star_greatest
#print axioms ObservationSeparation.safe_family
#print axioms ObservationSeparation.star_instance_iff
#print axioms ObservationSeparation.bmax_preimage
#print axioms ObservationSeparation.safe_instances_bounded
#print axioms ObservationSeparation.reachable_part
#print axioms ObservationSeparation.served_bound
#print axioms ObservationSeparation.star_served
#print axioms ObservationSeparation.total_collision
#print axioms ObservationSeparation.collision_rejected
#print axioms ObservationSeparation.partial_separation
#print axioms ObservationSeparation.empty_policy_safe
#print axioms ObservationSeparation.empty_policy_not_served
#print axioms ObservationSeparation.covered_reachable_eq
#print axioms ObservationSeparation.unreachable_irrelevant
#print axioms ObservationSeparation.example_not_cover
#print axioms ObservationSeparation.example_reachable
#print axioms ObservationSeparation.example_smax
#print axioms ObservationSeparation.cover_counterexample
#print axioms ObservationSeparation.disjoint_collision
