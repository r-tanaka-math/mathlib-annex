/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixReduced
import MathlibAnnex.Analysis.Quaternion.ProjectiveUnitaryNoSection

/-!
# The prescribed-map obstruction on C(PU(2), M₂)

The base is the actual projective unitary quotient with its native quotient
topology. Its Hausdorff and compact properties are derived internally. The
field is the identity, and the maximal-filter permutation is the previously
constructed whole-carrier permutation for that one field.

The unconditional no-section theorem proves the four closure/lifting clauses
of the global counterexample. The explicit witness is the literal norming set
of the constant identity. Its image has intersection {0} and raw meet closure
equal to the whole maximal-filter space, while the image remains proper.
The same permutation and its actual inverse preserve the reduced invariant.

The separate real-analytic RP³ × S² × S² chart identification is not asserted
by these closure and lifting theorems.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

abbrev ProjectiveUnitaryPlane :=
  Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2

/-- The required separation property is proved on the actual quotient. -/
theorem projectiveUnitaryPlane_t2Space : T2Space ProjectiveUnitaryPlane :=
  Projectivization.projectiveUnitaryGroup_t2Space Projectivization.ComplexPlane2 (by
    rw [← Module.finrank_eq_rank]
    norm_num [Projectivization.ComplexPlane2])

local instance : T2Space ProjectiveUnitaryPlane := projectiveUnitaryPlane_t2Space

/-- The original algebra, using the actual operator-norm model of M₂. -/
abbrev ProjectiveUnitaryMatrixAlgebra := Algebra ProjectiveUnitaryPlane 2

/-- The one prescribed permutation induced by the identity PU(2) field. -/
def projectiveUnitaryFilterEquiv :
    Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra) :=
  projectiveFieldFilterEquiv 2 (fun g : ProjectiveUnitaryPlane => g)

@[simp] theorem projectiveUnitaryFilterEquiv_coefficientFilter
    (g : ProjectiveUnitaryPlane) (p q : ℙ ℂ (FiniteOperator.Hilbert 2)) :
    projectiveUnitaryFilterEquiv (coefficientFilter 2 (g, p, q)) =
      coefficientFilter 2 (g, p,
        Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert 2) g q) :=
  projectiveFieldFilterEquiv_coefficientFilter 2 (fun g : ProjectiveUnitaryPlane => g) (g, p, q)

/-- The inverse is the pointwise inverse field, on exactly the same coordinates. -/
theorem projectiveUnitaryFilterEquiv_symm :
    projectiveUnitaryFilterEquiv.symm =
      projectiveFieldFilterEquiv 2 (fun g : ProjectiveUnitaryPlane => g⁻¹) :=
  projectiveFieldFilterEquiv_symm 2 (fun g : ProjectiveUnitaryPlane => g)

@[simp] theorem projectiveUnitaryFilterEquiv_symm_coefficientFilter
    (g : ProjectiveUnitaryPlane) (p q : ℙ ℂ (FiniteOperator.Hilbert 2)) :
    projectiveUnitaryFilterEquiv.symm (coefficientFilter 2 (g, p, q)) =
      coefficientFilter 2 (g, p,
        Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert 2) g⁻¹ q) := by
  rw [projectiveUnitaryFilterEquiv_symm]
  exact projectiveFieldFilterEquiv_coefficientFilter 2
    (fun g : ProjectiveUnitaryPlane => g⁻¹) (g, p, q)

theorem not_exists_continuous_unitary_lift_identity_projectiveUnitaryPlane :
    ¬ ∃ s : UnitaryField (X := ProjectiveUnitaryPlane) 2,
      ∀ g, Projectivization.unitaryClass (FiniteOperator.Hilbert 2) (s g) = g := by
  rintro ⟨s, hs⟩
  exact Projectivization.not_exists_continuous_section_unitaryClass_complexPlane2
    ⟨s, s.continuous, hs⟩

theorem isJoinClosureEquiv_projectiveUnitaryFilterEquiv :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv :=
  isJoinClosureEquiv_projectiveFieldFilterEquiv 2 (by omega)
    (ContinuousMap.id ProjectiveUnitaryPlane)

theorem isJoinClosureEquiv_projectiveUnitaryFilterEquiv_symm :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv.symm :=
  isJoinClosureEquiv_projectiveUnitaryFilterEquiv.symm

/-- This is the whole existing component relation of the original algebra. -/
theorem pair_meetClosure_eq_univ_iff_projectiveUnitaryFilterEquiv
    (F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra)
    (hGF : G ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace
      ℂ ProjectiveUnitaryMatrixAlgebra).component F) :
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
      {F, G} = Set.univ) ↔
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
      {projectiveUnitaryFilterEquiv F, projectiveUnitaryFilterEquiv G} = Set.univ) :=
  pair_meetClosure_eq_univ_iff_of_mem_component 2 (by omega)
    (fun g : ProjectiveUnitaryPlane => g) F G hGF

theorem pair_meetClosure_eq_univ_iff_projectiveUnitaryFilterEquiv_symm
    (F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra)
    (hGF : G ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace
      ℂ ProjectiveUnitaryMatrixAlgebra).component F) :
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
      {F, G} = Set.univ) ↔
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
      {projectiveUnitaryFilterEquiv.symm F, projectiveUnitaryFilterEquiv.symm G} = Set.univ) := by
  rw [projectiveUnitaryFilterEquiv_symm]
  exact pair_meetClosure_eq_univ_iff_of_mem_component 2 (by omega)
    (fun g : ProjectiveUnitaryPlane => g⁻¹) F G hGF

theorem not_isMeetClosureEquiv_projectiveUnitaryFilterEquiv :
    ¬ ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv := by
  intro h
  exact not_exists_continuous_unitary_lift_identity_projectiveUnitaryPlane
    ((exists_continuous_unitary_lift_iff_isMeetClosureEquiv 2 (by omega)
      (fun g : ProjectiveUnitaryPlane => g)).2 h)

theorem not_isMeetClosureEquiv_projectiveUnitaryFilterEquiv_symm :
    ¬ ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv.symm :=
  fun h => not_isMeetClosureEquiv_projectiveUnitaryFilterEquiv h.symm

/-- No regularity, additivity or linearity is imposed on the attempted lifting. -/
theorem not_exists_isKernelLifting_projectiveUnitaryFilterEquiv :
    ¬ ∃ T : ProjectiveUnitaryMatrixAlgebra ≃ ProjectiveUnitaryMatrixAlgebra,
      NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting projectiveUnitaryFilterEquiv T := by
  intro h
  exact not_exists_continuous_unitary_lift_identity_projectiveUnitaryPlane
    ((exists_continuous_unitary_lift_iff_exists_isKernelLifting 2
      (fun g : ProjectiveUnitaryPlane => g)).2 h)

theorem not_exists_isKernelLifting_projectiveUnitaryFilterEquiv_symm :
    ¬ ∃ T : ProjectiveUnitaryMatrixAlgebra ≃ ProjectiveUnitaryMatrixAlgebra,
      NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting
        projectiveUnitaryFilterEquiv.symm T := by
  rintro ⟨T, hT⟩
  exact not_exists_isKernelLifting_projectiveUnitaryFilterEquiv ⟨T.symm, hT.symm⟩

theorem not_exists_isBirkhoffJamesLifting_projectiveUnitaryFilterEquiv :
    ¬ ∃ T : ProjectiveUnitaryMatrixAlgebra ≃ ProjectiveUnitaryMatrixAlgebra,
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
        projectiveUnitaryFilterEquiv T := by
  rintro ⟨T, hT⟩
  exact not_exists_isKernelLifting_projectiveUnitaryFilterEquiv ⟨T, hT.1⟩

theorem iInter_projectiveUnitary_image_identityNormingSet_eq_singleton_zero :
    (⋂ F ∈ projectiveUnitaryFilterEquiv '' identityNormingSet (X := ProjectiveUnitaryPlane) 2,
      (F : Set ProjectiveUnitaryMatrixAlgebra)) = {0} := by
  by_contra h
  exact not_exists_continuous_unitary_lift_identity_projectiveUnitaryPlane
    ((iInter_projectiveFieldGraph_ne_singleton_zero_iff 2
      (fun g : ProjectiveUnitaryPlane => g)).1 h)

theorem meetClosure_projectiveUnitary_image_identityNormingSet_eq_univ :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
      (projectiveUnitaryFilterEquiv '' identityNormingSet (X := ProjectiveUnitaryPlane) 2) =
        Set.univ := by
  apply Set.eq_univ_of_forall
  intro F
  rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure,
    iInter_projectiveUnitary_image_identityNormingSet_eq_singleton_zero]
  exact Set.singleton_subset_iff.mpr F.zero_mem

theorem projectiveUnitary_image_identityNormingSet_ne_univ :
    projectiveUnitaryFilterEquiv '' identityNormingSet (X := ProjectiveUnitaryPlane) 2 ≠
      Set.univ :=
  projectiveFieldGraph_ne_univ 2 (by omega) (fun g : ProjectiveUnitaryPlane => g)

theorem identityNormingSet_projectiveUnitaryPlane_ne_univ :
    identityNormingSet (X := ProjectiveUnitaryPlane) 2 ≠ Set.univ := by
  intro h
  apply projectiveUnitary_image_identityNormingSet_ne_univ
  rw [h]
  exact Set.image_univ_of_surjective projectiveUnitaryFilterEquiv.surjective

/-- The failure is witnessed on the same proper closed set N_A(1). -/
theorem projectiveUnitary_image_meetClosure_identityNormingSet_ne :
    projectiveUnitaryFilterEquiv ''
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
        (identityNormingSet (X := ProjectiveUnitaryPlane) 2) ≠
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
        (projectiveUnitaryFilterEquiv '' identityNormingSet (X := ProjectiveUnitaryPlane) 2) := by
  rw [(isClosed_identityNormingSet (X := ProjectiveUnitaryPlane) 2).closure_eq,
    meetClosure_projectiveUnitary_image_identityNormingSet_eq_univ]
  exact projectiveUnitary_image_identityNormingSet_ne_univ

/-- The four original counterexample clauses, on the actual C(PU(2), M₂)
carrier and with one prescribed permutation. -/
theorem projectiveUnitary_reduced_counterexample :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv ∧
    (∀ F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra,
      G ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace
        ℂ ProjectiveUnitaryMatrixAlgebra).component F →
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
        {F, G} = Set.univ ↔
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
        {projectiveUnitaryFilterEquiv F, projectiveUnitaryFilterEquiv G} = Set.univ)) ∧
    (¬ ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv) ∧
    ¬ ∃ T : ProjectiveUnitaryMatrixAlgebra ≃ ProjectiveUnitaryMatrixAlgebra,
      NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting projectiveUnitaryFilterEquiv T :=
  ⟨isJoinClosureEquiv_projectiveUnitaryFilterEquiv,
    pair_meetClosure_eq_univ_iff_projectiveUnitaryFilterEquiv,
    not_isMeetClosureEquiv_projectiveUnitaryFilterEquiv,
    not_exists_isKernelLifting_projectiveUnitaryFilterEquiv⟩

/-- The reduced invariant does not determine the full second closure or the
existence of a lifting for a prescribed map. The witness is the concrete
permutation above, with no obstruction hypothesis in the theorem type. -/
theorem exists_reduced_closure_equiv_not_meet_not_kernel_liftable :
    ∃ h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra),
      ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra) h ∧
      (∀ F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra,
        G ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace
          ℂ ProjectiveUnitaryMatrixAlgebra).component F →
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
          {F, G} = Set.univ ↔
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
          {h F, h G} = Set.univ)) ∧
      (¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra) h) ∧
      ¬ ∃ T : ProjectiveUnitaryMatrixAlgebra ≃ ProjectiveUnitaryMatrixAlgebra,
        NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting h T :=
  ⟨projectiveUnitaryFilterEquiv, projectiveUnitary_reduced_counterexample⟩

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
