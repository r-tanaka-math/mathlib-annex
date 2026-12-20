/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorExhaustion
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2UnitaryGraphs
import MathlibAnnex.Order.Closure.Induced

/-!
# The raw second closure on the actual M₂ filter space

Coordinates are pulled back along the proven equivalence onto the entire
maximal-filter carrier. Every statement below retains arbitrary and empty
input families. The orbit swaps use actual two-point orthogonal orbits.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

/-- The actual raw MF meet closure in projective coordinates. -/
def coordinateMeetClosure (n : ℕ) [NeZero n] : ClosureOperator (Set (RayPair n)) :=
  (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra n)).induced
    (coefficientFilter n)

theorem mem_coordinateMeetClosure (n : ℕ) [NeZero n]
    (E : Set (RayPair n)) (p : RayPair n) :
    p ∈ coordinateMeetClosure n E ↔
      ∀ a : Algebra n, E ⊆ normingProfile n a → p ∈ normingProfile n a := by
  change coefficientFilter n p ∈
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra n)
      (coefficientFilter n '' E) ↔ _
  rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure]
  constructor
  · intro h a ha
    apply h
    apply Set.mem_iInter.mpr
    intro U
    apply Set.mem_iInter.mpr
    rintro ⟨q, hq, rfl⟩
    exact ha hq
  · intro h a ha
    apply h a
    intro q hq
    exact Set.mem_iInter.mp (Set.mem_iInter.mp ha (coefficientFilter n q))
      ⟨q, hq, rfl⟩

theorem coordinateMeetClosure_eq_iInter_normingProfile (n : ℕ) [NeZero n]
    (E : Set (RayPair n)) :
    coordinateMeetClosure n E =
      ⋂ a : Algebra n, ⋂ (_ : E ⊆ normingProfile n a), normingProfile n a := by
  ext p
  simp only [Set.mem_iInter, mem_coordinateMeetClosure]

theorem image_coordinateMeetClosure (n : ℕ) [NeZero n] (E : Set (RayPair n)) :
    coordinateEquiv n '' coordinateMeetClosure n E =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra n)
        (coordinateEquiv n '' E) :=
  ClosureOperator.image_induced _ _ (coefficientFilter_surjective n) E

@[simp]
theorem coordinateMeetClosure_normingProfile (n : ℕ) [NeZero n] (a : Algebra n) :
    coordinateMeetClosure n (normingProfile n a) = normingProfile n a := by
  apply Set.Subset.antisymm
  · intro p hp
    exact (mem_coordinateMeetClosure n _ p).1 hp a (Set.Subset.refl _)
  · exact (coordinateMeetClosure n).le_closure _

@[simp]
theorem coordinateMeetClosure_singleton (n : ℕ) [NeZero n] (p : RayPair n) :
    coordinateMeetClosure n {p} = {p} := by
  rw [← normingProfile_rankOneWitness n p, coordinateMeetClosure_normingProfile]

@[simp]
theorem coordinateMeetClosure_empty : coordinateMeetClosure 2 ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := (mem_coordinateMeetClosure 2 ∅ p).mp hp
    (rankOneWitness 2 (simultaneousOrthogonal p)) (Set.empty_subset _)
  rw [normingProfile_rankOneWitness, Set.mem_singleton_iff] at h
  exact simultaneousOrthogonal_ne_self p h.symm

theorem mem_coordinateMeetClosure_image_iff_of_profiles (n : ℕ) [NeZero n]
    (h : RayPair n ≃ RayPair n)
    (hforward : ∀ a : Algebra n, ∃ b : Algebra n,
      normingProfile n b = h '' normingProfile n a)
    (hbackward : ∀ b : Algebra n, ∃ a : Algebra n,
      normingProfile n b = h '' normingProfile n a)
    (E : Set (RayPair n)) (p : RayPair n) :
    h p ∈ coordinateMeetClosure n (h '' E) ↔ p ∈ coordinateMeetClosure n E := by
  rw [mem_coordinateMeetClosure, mem_coordinateMeetClosure]
  constructor
  · intro hp a ha
    obtain ⟨b, hb⟩ := hforward a
    have hEb : h '' E ⊆ normingProfile n b := by rw [hb]; exact Set.image_mono ha
    have hpb := hp b hEb
    rw [hb] at hpb
    obtain ⟨q, hq, hqp⟩ := hpb
    exact h.injective hqp ▸ hq
  · intro hp b hb
    obtain ⟨a, hba⟩ := hbackward b
    have hEa : E ⊆ normingProfile n a := by
      intro q hq
      have hqb := hb (Set.mem_image_of_mem h hq)
      rw [hba] at hqb
      obtain ⟨r, hr, hrq⟩ := hqb
      exact h.injective hrq ▸ hr
    rw [hba]
    exact Set.mem_image_of_mem h (hp a hEa)

theorem isClosureEquiv_coordinateMeetClosure_of_profiles (n : ℕ) [NeZero n]
    (h : RayPair n ≃ RayPair n)
    (hforward : ∀ a : Algebra n, ∃ b : Algebra n,
      normingProfile n b = h '' normingProfile n a)
    (hbackward : ∀ b : Algebra n, ∃ a : Algebra n,
      normingProfile n b = h '' normingProfile n a) :
    ClosureOperator.IsClosureEquiv (coordinateMeetClosure n) (coordinateMeetClosure n) h := by
  intro E
  ext q
  obtain ⟨p, rfl⟩ := h.surjective q
  rw [mem_coordinateMeetClosure_image_iff_of_profiles n h hforward hbackward]
  constructor
  · rintro ⟨r, hr, hrp⟩
    exact h.injective hrp ▸ hr
  · intro hp
    exact Set.mem_image_of_mem h hp

/-- The same coordinate map and inverse transported to actual maximal filters. -/
def coordinateFilterMap (n : ℕ) [NeZero n] (h : RayPair n ≃ RayPair n) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n) :=
  ((coordinateEquiv n).symm.trans h).trans (coordinateEquiv n)

@[simp]
theorem coordinateFilterMap_apply (n : ℕ) [NeZero n]
    (h : RayPair n ≃ RayPair n) (p : RayPair n) :
    coordinateFilterMap n h (coordinateEquiv n p) = coordinateEquiv n (h p) := by
  simp [coordinateFilterMap]

theorem isClosureEquiv_meetClosure_coordinateFilterMap (n : ℕ) [NeZero n]
    (h : RayPair n ≃ RayPair n)
    (hh : ClosureOperator.IsClosureEquiv
      (coordinateMeetClosure n) (coordinateMeetClosure n) h) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra n))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra n))
      (coordinateFilterMap n h) := by
  apply ClosureOperator.IsClosureEquiv.of_induced
    (f := coefficientFilter n) (g := coefficientFilter n)
    (coefficientFilter_surjective n) (coefficientFilter_surjective n) hh
  intro p
  exact (coordinateFilterMap_apply n h p).symm

theorem independentOrbitSwap_realized_profiles (S : Set OrthogonalPairOrbit)
    (a : Algebra 2) :
    ∃ b : Algebra 2, normingProfile 2 b = independentOrbitSwap S '' normingProfile 2 a := by
  rcases normingProfile_trichotomy a with h | ⟨p, hp⟩ | ⟨U, hU⟩
  · exact ⟨0, by rw [normingProfile_zero, h, Set.image_univ, (independentOrbitSwap S).surjective.range_eq]⟩
  · exact ⟨rankOneWitness 2 (independentOrbitSwap S p), by
      rw [normingProfile_rankOneWitness, hp, Set.image_singleton]⟩
  · exact ⟨U.toContinuousLinearMap, by
      rw [normingProfile_unitary, hU, independentOrbitSwap_image_unitaryGraph]⟩

theorem independentOrbitSwap_realized_profiles_reverse (S : Set OrthogonalPairOrbit)
    (b : Algebra 2) :
    ∃ a : Algebra 2, normingProfile 2 b = independentOrbitSwap S '' normingProfile 2 a := by
  obtain ⟨a, ha⟩ := independentOrbitSwap_realized_profiles S b
  refine ⟨a, ?_⟩
  rw [ha, Set.image_image]
  have hi : independentOrbitSwap S ∘ independentOrbitSwap S = id := by
    funext p
    exact independentOrbitSwap_involutive S p
  rw [Function.comp_def] at hi
  rw [hi, Set.image_id]

theorem independentOrbitSwap_preserves_coordinateMeetClosure (S : Set OrthogonalPairOrbit) :
    ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2)
      (independentOrbitSwap S) :=
  isClosureEquiv_coordinateMeetClosure_of_profiles 2 (independentOrbitSwap S)
    (independentOrbitSwap_realized_profiles S) (independentOrbitSwap_realized_profiles_reverse S)

def independentOrbitFilterSwap (S : Set OrthogonalPairOrbit) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) :=
  coordinateFilterMap 2 (independentOrbitSwap S)

theorem independentOrbitFilterSwap_involutive (S : Set OrthogonalPairOrbit) :
    Function.Involutive (independentOrbitFilterSwap S) := by
  intro U
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
  simp only [independentOrbitFilterSwap, coordinateFilterMap_apply,
    independentOrbitSwap_involutive S p]

/-- Arbitrarily many independent orbit swaps preserve the full raw MF closure. -/
theorem independentOrbitFilterSwap_preserves_meetClosure (S : Set OrthogonalPairOrbit) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (independentOrbitFilterSwap S) :=
  isClosureEquiv_meetClosure_coordinateFilterMap 2 (independentOrbitSwap S)
    (independentOrbitSwap_preserves_coordinateMeetClosure S)

/-- The five possible forms of a set closed for the raw second closure. -/
def HasFiveClosedForm (C : Set (RayPair 2)) : Prop :=
  C = ∅ ∨ (∃ p, C = {p}) ∨ (∃ p, C = {p, simultaneousOrthogonal p}) ∨
    (∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2, C = unitaryGraph U) ∨ C = Set.univ

theorem hasFiveClosedForm_of_closed (C : Set (RayPair 2))
    (hC : coordinateMeetClosure 2 C = C) : HasFiveClosedForm C := by
  classical
  by_cases he : C = ∅
  · exact Or.inl he
  right
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr he
  by_cases hs : ∀ q ∈ C, q = p
  · left
    exact ⟨p, Set.eq_singleton_iff_unique_mem.mpr ⟨hp, hs⟩⟩
  right
  push_neg at hs
  obtain ⟨q, hq, hqp⟩ := hs
  by_cases hu : C = Set.univ
  · exact Or.inr (Or.inr hu)
  have hprofile (r : RayPair 2) (hr : r ∉ C) :
      ∃ a : Algebra 2, C ⊆ normingProfile 2 a ∧ r ∉ normingProfile 2 a := by
    have hr' : r ∉ coordinateMeetClosure 2 C := by rwa [hC]
    rw [mem_coordinateMeetClosure] at hr'
    push_neg at hr'
    exact hr'
  have hgraph (a : Algebra 2) (hCa : C ⊆ normingProfile 2 a)
      (r : RayPair 2) (hr : r ∉ normingProfile 2 a) :
      ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2, normingProfile 2 a = unitaryGraph U := by
    rcases normingProfile_trichotomy a with hu | ⟨s, hs⟩ | hU
    · exact False.elim (hr (by rw [hu]; exact Set.mem_univ r))
    · have hps : p = s := by simpa only [hs, Set.mem_singleton_iff] using hCa hp
      have hqs : q = s := by simpa only [hs, Set.mem_singleton_iff] using hCa hq
      exact False.elim (hqp (hqs.trans hps.symm))
    · exact hU
  obtain ⟨r, hr⟩ := (Set.ne_univ_iff_exists_notMem C).mp hu
  obtain ⟨a, hCa, hra⟩ := hprofile r hr
  obtain ⟨U, haU⟩ := hgraph a hCa r hra
  have hCU : C ⊆ unitaryGraph U := by rwa [haU] at hCa
  by_cases hCUeq : C = unitaryGraph U
  · exact Or.inr (Or.inl ⟨U, hCUeq⟩)
  have hdiff : ∃ s ∈ unitaryGraph U, s ∉ C := by
    by_contra h
    push_neg at h
    exact hCUeq (Set.Subset.antisymm hCU h)
  obtain ⟨s, hsU, hsC⟩ := hdiff
  obtain ⟨b, hCb, hsb⟩ := hprofile s hsC
  obtain ⟨V, hbV⟩ := hgraph b hCb s hsb
  have hCV : C ⊆ unitaryGraph V := by rwa [hbV] at hCb
  have hUV : unitaryGraph U ≠ unitaryGraph V := by
    intro h
    apply hsb
    rwa [hbV, ← h]
  have hpair := unitaryGraph_inter_eq_pair U V p (hCU hp) (hCV hp) hUV
  have hCpair : C ⊆ {p, simultaneousOrthogonal p} := by
    rw [← hpair]
    exact fun x hx => ⟨hCU hx, hCV hx⟩
  have hqorth : q = simultaneousOrthogonal p := by
    have hh := hCpair hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    exact hh.resolve_left hqp
  left
  refine ⟨p, Set.Subset.antisymm hCpair ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h
  · simpa only [h] using hp
  · have hxq : x = q := h.trans hqorth.symm
    simpa only [hxq] using hq

@[simp]
theorem coordinateMeetClosure_unitaryGraph (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    coordinateMeetClosure 2 (unitaryGraph U) = unitaryGraph U := by
  rw [← normingProfile_unitary 2 U, coordinateMeetClosure_normingProfile]

@[simp]
theorem coordinateMeetClosure_orthogonalPair (p : RayPair 2) :
    coordinateMeetClosure 2 {p, simultaneousOrthogonal p} = {p, simultaneousOrthogonal p} := by
  obtain ⟨U, V, hUV⟩ := exists_unitaryGraphs_inter_eq_pair p
  rw [← hUV]
  apply Set.Subset.antisymm
  · intro q hq
    constructor
    · have hh := (coordinateMeetClosure 2).monotone Set.inter_subset_left hq
      simpa only [coordinateMeetClosure_unitaryGraph] using hh
    · have hh := (coordinateMeetClosure 2).monotone Set.inter_subset_right hq
      simpa only [coordinateMeetClosure_unitaryGraph] using hh
  · exact (coordinateMeetClosure 2).le_closure _

@[simp]
theorem coordinateMeetClosure_univ : coordinateMeetClosure 2 Set.univ = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) ((coordinateMeetClosure 2).le_closure _)

/-- Exact five-form classification, with every displayed form realized. -/
theorem coordinateMeetClosure_eq_self_iff (C : Set (RayPair 2)) :
    coordinateMeetClosure 2 C = C ↔ HasFiveClosedForm C := by
  constructor
  · exact hasFiveClosedForm_of_closed C
  · rintro (rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨U, rfl⟩ | rfl)
    · exact coordinateMeetClosure_empty
    · exact coordinateMeetClosure_singleton 2 p
    · exact coordinateMeetClosure_orthogonalPair p
    · exact coordinateMeetClosure_unitaryGraph U
    · exact coordinateMeetClosure_univ

/-- The classification applies to every set of actual maximal filters. -/
theorem meetClosure_eq_self_iff_fiveForms
    (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2) S = S ↔
      HasFiveClosedForm ((coordinateEquiv 2) ⁻¹' S) := by
  constructor
  · intro hS
    apply (coordinateMeetClosure_eq_self_iff _).1
    change (coordinateEquiv 2) ⁻¹'
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
        (coordinateEquiv 2 '' ((coordinateEquiv 2) ⁻¹' S)) = (coordinateEquiv 2) ⁻¹' S
    rw [(coordinateEquiv 2).image_preimage, hS]
  · intro hS
    have hclosed := (coordinateMeetClosure_eq_self_iff _).2 hS
    change (coordinateEquiv 2) ⁻¹'
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
        (coordinateEquiv 2 '' ((coordinateEquiv 2) ⁻¹' S)) =
      (coordinateEquiv 2) ⁻¹' S at hclosed
    rw [(coordinateEquiv 2).image_preimage] at hclosed
    ext U
    obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
    exact Set.ext_iff.mp hclosed p

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
