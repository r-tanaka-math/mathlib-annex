/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixSectionCriterion
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitaryCoefficient
import MathlibAnnex.Analysis.Normed.GeometricStructure.KernelProfile

/-!
# Continuous projective unitary fields preserve the full first closure

The separating element is built from a globally continuous, coefficient-
weighted representative. This provides the same separation as a local section
and a cutoff, without assuming a section and without choosing continuously
varying representatives. The selected coefficient has weight one at the point
being separated; it may vanish elsewhere, which preserves all kernel tests.
There is no finiteness restriction on the family whose join is separated.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

open NonUnitalCStarRepresentation

/- The closure argument is independent of the concrete algebra. Keeping its
kernel-family reasoning here prevents repeated normalization of the continuous
operator-valued algebra throughout the separation proof. -/
private theorem notMem_closure_image_of_kernel_separation
    {P Q V W : Type*} (c : Set P → Set P) (d : Set Q → Set Q)
    (K : P → Set V) (L : Q → Set W) (f : P → Q)
    (hc : ∀ S U, U ∈ c S ↔ (⋂ p ∈ S, K p) ⊆ K U)
    (hd : ∀ S U, U ∈ d S ↔ (⋂ q ∈ S, L q) ⊆ L U)
    (hsep : ∀ S U a, (∀ p ∈ S, a ∈ K p) → a ∉ K U →
      ∃ b, (∀ q ∈ f '' S, b ∈ L q) ∧ b ∉ L (f U))
    (S : Set P) (U : P) (hU : U ∉ c S) :
    f U ∉ d (f '' S) := by
  classical
  have hsepSource : ∃ a, (∀ p ∈ S, a ∈ K p) ∧ a ∉ K U := by
    by_contra hnone
    apply hU
    apply (hc S U).2
    intro a ha
    by_contra haU
    apply hnone
    exact ⟨a, fun p hp => Set.mem_iInter.mp (Set.mem_iInter.mp ha p) hp, haU⟩
  obtain ⟨a, haS, haU⟩ := hsepSource
  obtain ⟨b, hbS, hbU⟩ := hsep S U a haS haU
  intro hmem
  apply hbU
  apply (hd (f '' S) (f U)).1 hmem
  exact Set.mem_iInter.mpr fun q => Set.mem_iInter.mpr (hbS q)

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable (n : ℕ) [NeZero n]

theorem one_lt_rank_hilbert_of_two_le (hn : 2 ≤ n) :
    1 < Module.rank ℂ (FiniteOperator.Hilbert n) := by
  rw [← Module.finrank_eq_rank]
  simp only [FiniteOperator.Hilbert, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < n by omega)

def coefficientWeightedField (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)))
    (ξ η : FiniteOperator.Hilbert n) : Algebra X n :=
  ⟨fun x => Projectivization.coefficientWeightedRepresentative ξ η (g x),
    (Projectivization.continuous_coefficientWeightedRepresentative
      (one_lt_rank_hilbert_of_two_le n hn) ξ η).comp g.continuous⟩

theorem coefficientWeightedField_apply_eq (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)))
    (ξ η : FiniteOperator.Hilbert n) (x : X)
    (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)
    (hU : Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x) :
    coefficientWeightedField n hn g ξ η x =
      star (inner ℂ η (U ξ)) • (U : FiniteOperator.Algebra n) :=
  Projectivization.coefficientWeightedRepresentative_eq
    (one_lt_rank_hilbert_of_two_le n hn) ξ η (g x) U hU

theorem coefficientWeightedField_apply_self (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)))
    (x : X) (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)
    (hU : Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x)
    (ξ : FiniteOperator.Hilbert n) (hξ : ‖ξ‖ = 1) :
    coefficientWeightedField n hn g ξ (U ξ) x = (U : FiniteOperator.Algebra n) := by
  rw [coefficientWeightedField_apply_eq n hn g ξ (U ξ) x U hU,
    U.inner_map_map, inner_self_eq_one_of_norm_eq_one hξ, star_one, one_smul]

theorem mem_kernel_projectiveFieldFilterEquiv_coefficientFilter
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (p : Coordinate X n) (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)
    (hU : Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g p.1)
    (a : Algebra X n) :
    a ∈ NormedSpace.birkhoffJamesKernel ℂ
      (projectiveFieldFilterEquiv n g (coefficientFilter n p) : Set (Algebra X n)) ↔
      inner ℂ (U p.2.2.unitRepresentative) (a p.1 p.2.1.unitRepresentative) = 0 := by
  rw [projectiveFieldFilterEquiv_coefficientFilter]
  change a ∈ NormedSpace.birkhoffJamesKernel ℂ
    (coefficientFilter n (p.1, p.2.1,
      Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g p.1) p.2.2) : Set _) ↔ _
  rw [← hU, Projectivization.projectiveUnitaryAction_unitaryClass,
    coefficientFilter_unitaryOutput, birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  rfl

theorem coefficientWeightedField_mul_mem_kernel_image (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)))
    (ξ η : FiniteOperator.Hilbert n) (a : Algebra X n)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n))
    (ha : a ∈ NormedSpace.birkhoffJamesKernel ℂ (F : Set (Algebra X n))) :
    coefficientWeightedField n hn g ξ η * a ∈ NormedSpace.birkhoffJamesKernel ℂ
      (projectiveFieldFilterEquiv n g F : Set (Algebra X n)) := by
  obtain ⟨p, rfl⟩ := coefficientFilter_surjective (X := X) n F
  obtain ⟨U, hU⟩ := Projectivization.unitaryClass_surjective (FiniteOperator.Hilbert n) (g p.1)
  rw [mem_kernel_projectiveFieldFilterEquiv_coefficientFilter n g p U hU]
  rw [kernel_coefficientFilter] at ha
  change inner ℂ (U p.2.2.unitRepresentative)
    ((coefficientWeightedField n hn g ξ η p.1) (a p.1 p.2.1.unitRepresentative)) = 0
  rw [coefficientWeightedField_apply_eq n hn g ξ η p.1 U hU,
    ContinuousLinearMap.smul_apply, inner_smul_right]
  change star (inner ℂ η (U ξ)) * inner ℂ (U p.2.2.unitRepresentative)
    (U (a p.1 p.2.1.unitRepresentative)) = 0
  rw [U.inner_map_map]
  exact mul_eq_zero_of_right _ ha

/-- An actual continuous algebra element separates the transformed arbitrary
kernel family from the specified transformed point. -/
theorem exists_kernel_separation_image_of_kernel_separation (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)))
    (E : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n)))
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n))
    (a : Algebra X n)
    (haE : ∀ G ∈ E, a ∈ NormedSpace.birkhoffJamesKernel ℂ (G : Set (Algebra X n)))
    (haF : a ∉ NormedSpace.birkhoffJamesKernel ℂ (F : Set (Algebra X n))) :
    ∃ b : Algebra X n,
      (∀ G ∈ projectiveFieldFilterEquiv n g '' E,
        b ∈ NormedSpace.birkhoffJamesKernel ℂ (G : Set (Algebra X n))) ∧
      b ∉ NormedSpace.birkhoffJamesKernel ℂ
        (projectiveFieldFilterEquiv n g F : Set (Algebra X n)) := by
  obtain ⟨p, rfl⟩ := coefficientFilter_surjective (X := X) n F
  obtain ⟨U, hU⟩ := Projectivization.unitaryClass_surjective (FiniteOperator.Hilbert n) (g p.1)
  let ξ : FiniteOperator.Hilbert n := EuclideanSpace.basisFun (Fin n) ℂ 0
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  let b : Algebra X n := coefficientWeightedField n hn g ξ (U ξ) * a
  refine ⟨b, ?_, ?_⟩
  · rintro G ⟨V, hVE, rfl⟩
    exact coefficientWeightedField_mul_mem_kernel_image n hn g ξ (U ξ) a V (haE V hVE)
  · intro hb
    rw [mem_kernel_projectiveFieldFilterEquiv_coefficientFilter n g p U hU] at hb
    have hbvalue : b p.1 = (U : FiniteOperator.Algebra n) * a p.1 := by
      change coefficientWeightedField n hn g ξ (U ξ) p.1 * a p.1 = _
      rw [coefficientWeightedField_apply_self n hn g p.1 U hU ξ hξ]
    rw [hbvalue, ContinuousLinearMap.mul_apply] at hb
    change inner ℂ (U p.2.2.unitRepresentative) (U (a p.1 p.2.1.unitRepresentative)) = 0 at hb
    rw [U.inner_map_map] at hb
    apply haF
    rw [kernel_coefficientFilter]
    exact hb

set_option maxHeartbeats 1700000 in
theorem notMem_joinClosure_image_projectiveFieldFilterEquiv (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)))
    (E : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n)))
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n))
    (hF : F ∉ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n) E) :
    projectiveFieldFilterEquiv n g F ∉
      NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n)
        (projectiveFieldFilterEquiv n g '' E) := by
  let bridge (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Nontrivial Z]
      (f : NormedSpace.MaximalBirkhoffJamesFilter ℂ Z →
        NormedSpace.MaximalBirkhoffJamesFilter ℂ Z) :=
    notMem_closure_image_of_kernel_separation
      (P := NormedSpace.MaximalBirkhoffJamesFilter ℂ Z)
      (Q := NormedSpace.MaximalBirkhoffJamesFilter ℂ Z)
      (V := Z) (W := Z)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ Z)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ Z)
      (fun G => NormedSpace.birkhoffJamesKernel ℂ (G : Set Z))
      (fun G => NormedSpace.birkhoffJamesKernel ℂ (G : Set Z))
      f
      (fun S U => NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
        ℂ Z (S := S) (U := U))
      (fun S U => NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
        ℂ Z (S := S) (U := U))
  let specialized := @bridge (Algebra X n) inferInstance inferInstance inferInstance
  have result := specialized ⇑(projectiveFieldFilterEquiv n g)
    (exists_kernel_separation_image_of_kernel_separation n hn g) E F hF
  exact result

/-- Original all-subsets first-closure preservation for an arbitrary
continuous PU field, without a supplied global or local unitary section. -/
theorem isJoinClosureEquiv_projectiveFieldFilterEquiv (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (projectiveFieldFilterEquiv n g) := by
  classical
  let h := projectiveFieldFilterEquiv (X := X) n g
  let gi := Projectivization.inverseProjectiveUnitaryField (FiniteOperator.Hilbert n) g
  have hi : projectiveFieldFilterEquiv n gi = h.symm :=
    (projectiveFieldFilterEquiv_symm n g).symm
  intro E
  ext F
  constructor
  · rintro ⟨G, hGE, rfl⟩
    by_contra hbad
    have hiG := notMem_joinClosure_image_projectiveFieldFilterEquiv n hn gi (h '' E) (h G) hbad
    rw [hi, Equiv.symm_apply_apply, Equiv.symm_image_image] at hiG
    exact hiG hGE
  · intro hF
    refine ⟨h.symm F, ?_, h.apply_symm_apply F⟩
    by_contra hbad
    have hout := notMem_joinClosure_image_projectiveFieldFilterEquiv n hn g E (h.symm F) hbad
    exact hout (by simpa only [h, Equiv.apply_symm_apply] using hF)

/-- The original inverse field supplies the exact inverse first-closure map. -/
theorem isJoinClosureEquiv_projectiveFieldFilterEquiv_symm (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (projectiveFieldFilterEquiv n g).symm :=
  (isJoinClosureEquiv_projectiveFieldFilterEquiv n hn g).symm

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
