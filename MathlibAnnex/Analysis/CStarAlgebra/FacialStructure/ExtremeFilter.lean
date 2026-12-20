/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ExtremeKernel
import MathlibAnnex.Analysis.Normed.GeometricStructure.FacialFilterCorrespondence
import MathlibAnnex.Analysis.Normed.GeometricStructure.SpecifiedSupport

/-!
# Extreme dual functionals and all maximal Birkhoff-James filters

The map below has the literal norming cone as its value. Its range is the
entire existing maximal-filter carrier, and its right polar is the original
functional kernel. The value-one face is an actual maximal proper face. The
canonical spectral order is supplied locally; no order, unit, separability,
or dimensional hypothesis is added to the public statements.
-/

set_option autoImplicit false
noncomputable section
open Set Metric

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- An extreme dual unit functional gives a maximal filter on the original
nonunital algebra. Its norm attainment is obtained from the actual maximal
slice theorem, not from norm one alone. -/
theorem isMaximalBirkhoffJamesFilter_absoluteNormAttainmentSet_of_mem_extremePoints
    {rho : StrongDual ℂ A}
    (hrho : rho ∈ (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    NormedSpace.IsMaximalBirkhoffJamesFilter ℂ
      (NormedSpace.absoluteNormAttainmentSet ℂ rho) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact NormedSpace.isMaximalBirkhoffJamesFilter_absoluteNormAttainmentSet_of_isMaximalFace
    ℂ (norm_eq_one_of_mem_extremePoints_dual_closedBall hrho).le
    (isMaximalFace_unitBallSupportFace_of_mem_extremePoints_dual_closedBall hrho)

/-- The literal norming cone of an extreme functional, as an actual maximal
filter rather than a replacement coordinate carrier. -/
def extremeNormingFilter
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ A :=
  ⟨NormedSpace.absoluteNormAttainmentSet ℂ rho.val,
    isMaximalBirkhoffJamesFilter_absoluteNormAttainmentSet_of_mem_extremePoints rho.property⟩

@[simp]
theorem coe_extremeNormingFilter
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    (extremeNormingFilter rho : Set A) = NormedSpace.absoluteNormAttainmentSet ℂ rho.val := rfl

@[simp]
theorem mem_extremeNormingFilter
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) (a : A) :
    a ∈ extremeNormingFilter rho ↔ ‖rho.val a‖ = ‖a‖ := Iff.rfl

/-- The right polar has exactly the same functional kernel. -/
theorem birkhoffJamesKernel_extremeNormingFilter
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    NormedSpace.birkhoffJamesKernel ℂ (extremeNormingFilter rho : Set A) =
      (rho.val.ker : Set A) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hF := isMaximalFace_unitBallSupportFace_of_mem_extremePoints_dual_closedBall
    rho.property
  rw [coe_extremeNormingFilter,
    NormedSpace.birkhoffJamesKernel_absoluteNormAttainmentSet ℂ
      (norm_eq_one_of_mem_extremePoints_dual_closedBall rho.property).le,
    NormedSpace.birkhoffJamesKernel_eq_supportKernelUnion ℂ
      hF.nonempty hF.convex hF.subset_sphere]
  exact supportKernelUnion_unitBallSupportFace_eq_ker rho.property

/-- Extreme functionals exhaust all maximal filters; injectivity of the
functional parametrization is neither needed nor asserted. -/
theorem extremeNormingFilter_surjective :
    Function.Surjective (extremeNormingFilter (A := A)) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro U
  obtain ⟨rho, hrho, hker⟩ :=
    (mem_geometricStructureFamily_iff_exists_mem_extremePoints_dual_closedBall
      (NormedSpace.birkhoffJamesKernel ℂ (U : Set A))).1
      (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A U).property
  refine ⟨⟨rho, hrho⟩, ?_⟩
  apply NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_injective ℂ A
  apply Subtype.ext
  change NormedSpace.birkhoffJamesKernel ℂ
      (extremeNormingFilter ⟨rho, hrho⟩ : Set A) =
    NormedSpace.birkhoffJamesKernel ℂ (U : Set A)
  rw [birkhoffJamesKernel_extremeNormingFilter]
  exact hker

theorem range_extremeNormingFilter :
    Set.range (extremeNormingFilter (A := A)) = Set.univ :=
  Set.range_eq_univ.2 extremeNormingFilter_surjective

/-- A result on the original subsets, including the forward norming-cone
value, for an arbitrary specified maximal filter. -/
theorem exists_mem_extremePoints_eq_absoluteNormAttainmentSet
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :
    ∃ rho : StrongDual ℂ A,
      rho ∈ (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ ∧
      (U : Set A) = NormedSpace.absoluteNormAttainmentSet ℂ rho := by
  obtain ⟨rho, h⟩ := extremeNormingFilter_surjective U
  exact ⟨rho.val, rho.property, (congrArg Subtype.val h).symm⟩

/-- The fibers are precisely equality of functional kernels. -/
theorem extremeNormingFilter_eq_iff_ker_eq
    (rho tau : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    extremeNormingFilter rho = extremeNormingFilter tau ↔ rho.val.ker = tau.val.ker := by
  constructor
  · intro h
    have hk := congrArg (fun U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A =>
      NormedSpace.birkhoffJamesKernel ℂ (U : Set A)) h
    rw [birkhoffJamesKernel_extremeNormingFilter,
      birkhoffJamesKernel_extremeNormingFilter] at hk
    exact SetLike.coe_injective hk
  · intro h
    apply NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_injective ℂ A
    apply Subtype.ext
    change NormedSpace.birkhoffJamesKernel ℂ (extremeNormingFilter rho : Set A) =
      NormedSpace.birkhoffJamesKernel ℂ (extremeNormingFilter tau : Set A)
    rw [birkhoffJamesKernel_extremeNormingFilter,
      birkhoffJamesKernel_extremeNormingFilter, h]

/-- The literal value-one face of the same extreme functional. -/
def extremeUnitBallFace
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    NormedSpace.MaximalUnitBallFace ℂ A := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact ⟨NormedSpace.unitBallSupportFace ℂ rho.val,
    isMaximalFace_unitBallSupportFace_of_mem_extremePoints_dual_closedBall rho.property⟩

@[simp]
theorem extremeUnitBallFace_val
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    (extremeUnitBallFace rho).val = NormedSpace.unitBallSupportFace ℂ rho.val := rfl

/-- The zero vector belongs to this cone because the literal extreme face
is nonempty. No general norm-one attainment claim is used. -/
theorem coe_extremeNormingFilter_eq_scalarMultiples
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    (extremeNormingFilter rho : Set A) =
      {a : A | ∃ z : ℂ, ∃ b ∈ (extremeUnitBallFace rho).val, z • b = a} := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact NormedSpace.absoluteNormAttainmentSet_eq_scalarMultiples_unitBallSupportFace ℂ
    (norm_eq_one_of_mem_extremePoints_dual_closedBall rho.property).le
    (extremeUnitBallFace rho).property.nonempty

/-- The existing face-to-filter map gives the same literal norming cone. -/
theorem toMaximalBirkhoffJamesFilter_extremeUnitBallFace
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    NormedSpace.MaximalUnitBallFace.toMaximalBirkhoffJamesFilter ℂ A
      (extremeUnitBallFace rho) = extremeNormingFilter rho := by
  apply Subtype.ext
  change (NormedSpace.MaximalUnitBallFace.toMaximalBirkhoffJamesFilter ℂ A (extremeUnitBallFace rho) : Set A) = (extremeNormingFilter rho : Set A)
  rw [NormedSpace.MaximalUnitBallFace.coe_toMaximalBirkhoffJamesFilter,
    coe_extremeNormingFilter_eq_scalarMultiples]

/-- The existing GSS equivalence keeps the same kernel value on extreme
coordinates, rather than choosing an unrelated GSS bijection. -/
theorem equivGeometricStructureSpace_extremeNormingFilter_val
    (rho : (closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ) :
    (NormedSpace.MaximalBirkhoffJamesFilter.equivGeometricStructureSpace ℂ A
      (extremeNormingFilter rho)).val = (rho.val.ker : Set A) :=
  birkhoffJamesKernel_extremeNormingFilter rho

end MathlibAnnex.Analysis.CStarAlgebra
