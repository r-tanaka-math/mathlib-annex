/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterLifting
import Mathlib.Tactic

/-!
# Literal norming sets and arbitrary intersection--union incidence

All sets in this file consist of the existing maximal filters. Empty
intersections and empty unions retain their ordinary set-theoretic meanings.
The results use membership only; they do not identify the first BJ closure
with the ordinary union operation.
-/

set_option autoImplicit false
noncomputable section

namespace NormedSpace.MaximalBirkhoffJamesFilter

universe u v

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- All actual maximal filters containing the specified algebra element. -/
def elementNormingSet (a : A) : Set (MaximalBirkhoffJamesFilter ℂ A) :=
  {U | a ∈ (U : Set A)}

@[simp]
theorem mem_elementNormingSet (a : A) (U : MaximalBirkhoffJamesFilter ℂ A) :
    U ∈ elementNormingSet a ↔ a ∈ (U : Set A) := Iff.rfl

theorem mem_iInter_iff_subset_elementNormingSet
    (E : Set (MaximalBirkhoffJamesFilter ℂ A)) (a : A) :
    a ∈ (⋂ U ∈ E, (U : Set A)) ↔ E ⊆ elementNormingSet a := by
  simp only [Set.mem_iInter, Set.subset_def, mem_elementNormingSet]

/-- The full raw second closure is the intersection of its realized norming
generators. This includes the empty input family. -/
theorem meetClosure_eq_iInter_elementNormingSet
    (E : Set (MaximalBirkhoffJamesFilter ℂ A)) :
    meetClosure ℂ A E = ⋂ a : A, ⋂ (_ : E ⊆ elementNormingSet a), elementNormingSet a := by
  ext U
  simp only [Set.mem_iInter, mem_elementNormingSet, mem_meetClosure]
  constructor
  · intro h a ha
    exact h ((mem_iInter_iff_subset_elementNormingSet E a).2 ha)
  · intro h a ha
    exact h a ((mem_iInter_iff_subset_elementNormingSet E a).1 ha)

/-- Every realized norming set is already closed for the raw second closure. -/
theorem meetClosure_elementNormingSet (a : A) :
    meetClosure ℂ A (elementNormingSet a) = elementNormingSet a := by
  ext U
  rw [mem_meetClosure, mem_elementNormingSet]
  constructor
  · intro h
    apply h
    simp only [Set.mem_iInter, mem_elementNormingSet]
    exact fun V hV => hV
  · intro ha b hb
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hb U) ha

/-- The complete intersection--union relation on actual filter carriers. -/
def IntersectionUnionIncidence
    (E F : Set (MaximalBirkhoffJamesFilter ℂ A)) : Prop :=
  (⋂ U ∈ E, (U : Set A)) ⊆ ⋃ V ∈ F, (V : Set A)

theorem intersectionUnionIncidence_iff_norming
    (E F : Set (MaximalBirkhoffJamesFilter ℂ A)) :
    IntersectionUnionIncidence E F ↔
      ∀ a : A, E ⊆ elementNormingSet a → (elementNormingSet a ∩ F).Nonempty := by
  constructor
  · intro h a ha
    have hab := h ((mem_iInter_iff_subset_elementNormingSet E a).2 ha)
    obtain ⟨V, haV⟩ := Set.mem_iUnion.mp hab
    obtain ⟨hVF, haV⟩ := Set.mem_iUnion.mp haV
    exact ⟨V, haV, hVF⟩
  · intro h a ha
    obtain ⟨V, haV, hVF⟩ := h a ((mem_iInter_iff_subset_elementNormingSet E a).1 ha)
    exact Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hVF, haV⟩⟩

@[simp]
theorem intersectionUnionIncidence_singleton
    (E : Set (MaximalBirkhoffJamesFilter ℂ A)) (U : MaximalBirkhoffJamesFilter ℂ A) :
    IntersectionUnionIncidence E {U} ↔ U ∈ meetClosure ℂ A E := by
  simp [IntersectionUnionIncidence, mem_meetClosure]

@[simp]
theorem intersectionUnionIncidence_empty_left
    (F : Set (MaximalBirkhoffJamesFilter ℂ A)) :
    IntersectionUnionIncidence ∅ F ↔ (⋃ V ∈ F, (V : Set A)) = Set.univ := by
  simp [IntersectionUnionIncidence]

@[simp]
theorem intersectionUnionIncidence_empty_right
    (E : Set (MaximalBirkhoffJamesFilter ℂ A)) :
    IntersectionUnionIncidence E ∅ ↔ (⋂ U ∈ E, (U : Set A)) = ∅ := by
  simp [IntersectionUnionIncidence]

/-- Permuting the whole realized profile family preserves every mixed
intersection--union incidence, not merely finite or pair incidences. -/
theorem intersectionUnionIncidence_image_iff_of_norming_sets
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hforward : ∀ a : A, ∃ b : B, elementNormingSet b = h '' elementNormingSet a)
    (hbackward : ∀ b : B, ∃ a : A, elementNormingSet b = h '' elementNormingSet a)
    (E F : Set (MaximalBirkhoffJamesFilter ℂ A)) :
    IntersectionUnionIncidence (h '' E) (h '' F) ↔ IntersectionUnionIncidence E F := by
  rw [intersectionUnionIncidence_iff_norming, intersectionUnionIncidence_iff_norming]
  constructor
  · intro hR a ha
    obtain ⟨b, hb⟩ := hforward a
    have hEb : h '' E ⊆ elementNormingSet b := by
      rw [hb]
      exact Set.image_mono ha
    obtain ⟨W, hWb, hWF⟩ := hR b hEb
    obtain ⟨U, hUF, rfl⟩ := hWF
    rw [hb] at hWb
    obtain ⟨V, haV, hVU⟩ := hWb
    exact ⟨U, h.injective hVU ▸ haV, hUF⟩
  · intro hR b hb
    obtain ⟨a, hba⟩ := hbackward b
    have hEa : E ⊆ elementNormingSet a := by
      intro U hUE
      have hUb := hb (Set.mem_image_of_mem h hUE)
      rw [hba] at hUb
      obtain ⟨V, haV, hVU⟩ := hUb
      exact h.injective hVU ▸ haV
    obtain ⟨U, haU, hUF⟩ := hR a hEa
    refine ⟨h U, ?_, Set.mem_image_of_mem h hUF⟩
    rw [hba]
    exact Set.mem_image_of_mem h haU

/-- The singleton-right specialization recovers the full raw meet closure. -/
theorem isClosureEquiv_meetClosure_of_incidence
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hR : ∀ E F : Set (MaximalBirkhoffJamesFilter ℂ A),
      IntersectionUnionIncidence (h '' E) (h '' F) ↔ IntersectionUnionIncidence E F) :
    ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) h := by
  intro E
  ext V
  obtain ⟨U, rfl⟩ := h.surjective V
  have hh := hR E {U}
  simpa only [Set.image_singleton, intersectionUnionIncidence_singleton,
    Set.mem_image_equiv, Equiv.symm_apply_apply] using hh.symm

/-- Literal filter liftings and literal norming-profile transport are equivalent. -/
theorem isFilterLifting_iff_image_elementNormingSet
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (T : A ≃ B) :
    IsFilterLifting h T ↔ ∀ a : A, elementNormingSet (T a) = h '' elementNormingSet a := by
  constructor
  · intro hT a
    ext V
    obtain ⟨U, rfl⟩ := h.surjective V
    change T a ∈ (h U : Set B) ↔ h U ∈ h '' elementNormingSet a
    rw [← hT U]
    constructor
    · rintro ⟨b, hb, hba⟩
      exact Set.mem_image_of_mem h (T.injective hba ▸ hb)
    · rintro ⟨V, haV, hVU⟩
      exact ⟨a, h.injective hVU ▸ haV, rfl⟩
  · intro hN U
    ext b
    obtain ⟨a, rfl⟩ := T.surjective b
    have hh := Set.ext_iff.mp (hN a) (h U)
    change T a ∈ (h U : Set B) ↔ h U ∈ h '' elementNormingSet a at hh
    rw [hh]
    constructor
    · rintro ⟨c, hc, hca⟩
      exact Set.mem_image_of_mem h (T.injective hca ▸ hc)
    · rintro ⟨V, haV, hVU⟩
      exact ⟨a, h.injective hVU ▸ haV, rfl⟩

/-- Ordinary unions are discrete when each actual filter has a private
membership witness. The existence of those witnesses remains an explicit
separate mathematical obligation in any application. -/
theorem subset_iUnion_iff_mem_of_private_witness
    (hw : ∀ U : MaximalBirkhoffJamesFilter ℂ A, ∃ a : A, elementNormingSet a = {U})
    (E : Set (MaximalBirkhoffJamesFilter ℂ A)) (U : MaximalBirkhoffJamesFilter ℂ A) :
    (U : Set A) ⊆ (⋃ V ∈ E, (V : Set A)) ↔ U ∈ E := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hw U
    have haU : a ∈ (U : Set A) := by
      change U ∈ elementNormingSet a
      rw [ha]
      exact Set.mem_singleton U
    obtain ⟨V, haV⟩ := Set.mem_iUnion.mp (h haU)
    obtain ⟨hVE, haV⟩ := Set.mem_iUnion.mp haV
    have hVU : V = U := by
      have : V ∈ elementNormingSet a := haV
      simpa only [ha, Set.mem_singleton_iff] using this
    exact hVU ▸ hVE
  · intro hU a ha
    exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hU, ha⟩⟩

end NormedSpace.MaximalBirkhoffJamesFilter
