/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.AtomicSandwich
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QOpenProjectionOrthogonal
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralStepPair
import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual open and closed upper-cut lifts for direct recognition

The open upper cut is the complement of the specified closed lower-cut
lift. The closed upper cut is its own specified q-closed lift. Their
atomic values are retained separately, as are their quadratic sums in
the original-algebra bidual.
-/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Set
open scoped BigOperators CStarAlgebra
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector
attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix
attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The specified actual open lift of the upper open half-line. -/
def coefficientSpectralOpenUpperLift (X : CoefficientOperatorProduct A) (t : ℝ) :
    StrongDual ℂ (StrongDual ℂ A) :=
  Bidual.complement (qClosedProjectionLift
    (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))

/-- The specified actual closed lift of the upper closed half-line. -/
def coefficientSpectralClosedUpperLift (X : CoefficientOperatorProduct A) (t : ℝ) :
    StrongDual ℂ (StrongDual ℂ A) :=
  qClosedProjectionLift (OperatorBoundedProduct.closedSpectralProjection X (Ici t))

theorem isAkemannOpen_coefficientSpectralOpenUpperLift
    (X : CoefficientOperatorProduct A) (t : ℝ) :
    Bidual.IsAkemannOpen (coefficientSpectralOpenUpperLift X t) :=
  isAkemannClosed_qClosedProjectionLift _

theorem isAkemannClosed_coefficientSpectralClosedUpperLift
    (X : CoefficientOperatorProduct A) (t : ℝ) :
    Bidual.IsAkemannClosed (coefficientSpectralClosedUpperLift X t) :=
  isAkemannClosed_qClosedProjectionLift _

theorem coefficientProductBidualExtension_spectralOpenUpperLift
    (X : CoefficientOperatorProduct A) (t : ℝ)
    (hq : IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t))) :
    (coefficientProductBidualExtension (A := A)) (coefficientSpectralOpenUpperLift X t) =
      OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) -
          OperatorBoundedProduct.closedSpectralProjection X (Iic t) := by
  exact ((coefficientProductBidualExtension (A := A)).map_sub
    (bidualUnit (A := A)) (qClosedProjectionLift
      (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))).trans
    (congrArg₂ (· - ·) (coefficientProductBidualExtension_bidualUnit (A := A))
      (coefficientProductBidualExtension_qClosedProjectionLift hq))

theorem coefficientProductBidualExtension_spectralClosedUpperLift
    (X : CoefficientOperatorProduct A) (t : ℝ)
    (hq : IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Ici t))) :
    (coefficientProductBidualExtension (A := A)) (coefficientSpectralClosedUpperLift X t) =
      OperatorBoundedProduct.closedSpectralProjection X (Ici t) :=
  coefficientProductBidualExtension_qClosedProjectionLift hq

/-- Termwise open/closed order is reflected by the existing original
ideal criterion. The spectral coordinate comparison is kept explicit. -/
theorem spectralOpenUpperLift_le_spectralClosedUpperLift_of_atomic
    (X : CoefficientOperatorProduct A) (t : ℝ)
    (hlo : IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
    (hup : IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Ici t)))
    (hcut : ∀ i : CoefficientComponentIndex A,
      1 - OperatorBoundedProduct.closedSpectralProjection X (Iic t) i ≤
        OperatorBoundedProduct.closedSpectralProjection X (Ici t) i) :
    (bidualEnvelopingEquiv (A := A)) (coefficientSpectralOpenUpperLift X t) ≤
      (bidualEnvelopingEquiv (A := A)) (coefficientSpectralClosedUpperLift X t) := by
  apply (coefficientProductBidualExtension_le_iff_open_closed
    (isAkemannOpen_coefficientSpectralOpenUpperLift X t)
    (isAkemannClosed_coefficientSpectralClosedUpperLift X t)).mp
  intro i
  rw [coefficientProductBidualExtension_spectralOpenUpperLift X t hlo,
    coefficientProductBidualExtension_spectralClosedUpperLift X t hup]
  exact hcut i

/-- The open upper half-line lies below the closed upper half-line on
the actual full-bidual lifts, including the endpoint eigenspace. -/
theorem spectralOpenUpperLift_le_spectralClosedUpperLift
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) (t : ℝ)
    (hlo : IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
    (hup : IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Ici t))) :
    (bidualEnvelopingEquiv (A := A)) (coefficientSpectralOpenUpperLift X t) ≤
      (bidualEnvelopingEquiv (A := A)) (coefficientSpectralClosedUpperLift X t) :=
  spectralOpenUpperLift_le_spectralClosedUpperLift_of_atomic X t hlo hup
    (OperatorBoundedProduct.one_sub_closedSpectralProjection_Iic_le_Ici X hX t)

/-- The finite full-bidual sandwich is ordered term by term. Its
identity correction becomes the actual original value `δ • (a* a)`. -/
theorem quadratic_open_upper_sum_le_closed_upper_sum
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) (a : A)
    (hlo : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
    (hup : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Ici t))) :
    (bidualEnvelopingEquiv (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A 0 +
          ∑ j : Fin n, δ • Bidual.quadraticBidual a
            (coefficientSpectralOpenUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ))) ≤
      (bidualEnvelopingEquiv (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A (δ • (star a * a)) +
          ∑ j : Fin n, δ • Bidual.quadraticBidual a
            (coefficientSpectralClosedUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ))) := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  let E : StrongDual ℂ (StrongDual ℂ A) →ₗ[ℝ]
      (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (bidualEnvelopingEquiv (A := A)).toLinearEquiv.toLinearMap.restrictScalars ℝ
  have hc : 0 ≤ E (NormedSpace.inclusionInDoubleDual ℂ A (δ • (star a * a))) := by
    change 0 ≤ (bidualEnvelopingEquiv (A := A))
      (NormedSpace.inclusionInDoubleDual ℂ A (δ • (star a * a)))
    rw [bidualEnvelopingEquiv_canonical]
    have hmono : Monotone (envelopingInclusion (A := A)) :=
      OrderHomClass.mono (envelopingInclusion (A := A))
    simpa only [map_zero] using hmono (smul_nonneg hδ (star_mul_self_nonneg a))
  let p (j : Fin n) := Bidual.quadraticBidual a
    (coefficientSpectralOpenUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ))
  let q (j : Fin n) := Bidual.quadraticBidual a
    (coefficientSpectralClosedUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ))
  have hterm (j : Fin n) : E (p j) ≤ E (q j) := by
    let t : ℝ := ((j.val + 1 : ℕ) : ℝ) * δ
    have h := spectralOpenUpperLift_le_spectralClosedUpperLift X hX t (hlo t) (hup t)
    exact (Bidual.bidualEnvelopingEquiv_quadraticBidual a
      (coefficientSpectralOpenUpperLift X t)).trans_le
        ((star_left_conjugate_le_conjugate h ((envelopingInclusion (A := A)) a)).trans_eq
          (Bidual.bidualEnvelopingEquiv_quadraticBidual a
            (coefficientSpectralClosedUpperLift X t)).symm)
  exact order_sum δ hδ E p q (NormedSpace.inclusionInDoubleDual ℂ A (δ • (star a * a)))
    hc hterm
where
  order_sum {n : ℕ} {D : Type u} [_root_.CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
      (δ : ℝ) (hδ : 0 ≤ δ) (E : StrongDual ℂ (StrongDual ℂ A) →ₗ[ℝ] D)
      (p q : Fin n → StrongDual ℂ (StrongDual ℂ A)) (c : StrongDual ℂ (StrongDual ℂ A))
      (hc : 0 ≤ E c) (hterm : ∀ j, E (p j) ≤ E (q j)) :
      E (NormedSpace.inclusionInDoubleDual ℂ A 0 + ∑ j, δ • p j) ≤
        E (c + ∑ j, δ • q j) := by
    simp only [map_add, map_zero, zero_add, map_sum, map_smul]
    exact le_trans (Finset.sum_le_sum (fun j _ => smul_le_smul_of_nonneg_left (hterm j) hδ))
      (le_add_of_nonneg_left hc)

/-- The literal lower quadratic step has its actual atomic value. -/
theorem coefficientProductBidualExtension_quadratic_open_upper_sum
    (X : CoefficientOperatorProduct A) (δ : ℝ) (n : ℕ) (a : A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t))) :
    (coefficientProductBidualExtension (A := A))
        (∑ j : Fin n, δ • Bidual.quadraticBidual a
          (coefficientSpectralOpenUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ))) =
      star ((coefficientProductEmbedding (A := A)) a) *
        OperatorBoundedProduct.positiveSpectralLowerStep X δ n *
          (coefficientProductEmbedding (A := A)) a := by
  have scalar0 (D : Type u) [NonUnitalCStarAlgebra D] : IsScalarTower ℝ D D := inferInstance
  let : IsScalarTower ℝ (CoefficientOperatorProduct A) (CoefficientOperatorProduct A) :=
    scalar0 (CoefficientOperatorProduct A)
  have scalar1 (D : Type u) [NonUnitalCStarAlgebra D] : SMulCommClass ℝ D D := inferInstance
  let : SMulCommClass ℝ (CoefficientOperatorProduct A) (CoefficientOperatorProduct A) :=
    scalar1 (CoefficientOperatorProduct A)
  simp only [map_sum, ContinuousLinearMap.map_smul_of_tower (R := ℝ),
    coefficientProductBidualExtension_quadraticBidual,
    coefficientProductBidualExtension_spectralOpenUpperLift X _ (hq _),
    OperatorBoundedProduct.positiveSpectralLowerStep, Finset.smul_sum,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [← Fin.sum_univ_eq_sum_range]

/-- Upper quadratic values are the actual original constant plus the
same finite closed upper-cut sum, with the natural threshold ordering. -/
theorem coefficientProductBidualExtension_quadratic_closed_upper_sum
    (X : CoefficientOperatorProduct A) (δ : ℝ) (n : ℕ) (a : A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Ici t))) :
    (coefficientProductBidualExtension (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A (δ • (star a * a)) +
          ∑ j : Fin n, δ • Bidual.quadraticBidual a
            (coefficientSpectralClosedUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ))) =
      star ((coefficientProductEmbedding (A := A)) a) *
        (δ • OperatorBoundedProduct.identity
            (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) +
          δ • ∑ j ∈ Finset.range n,
            OperatorBoundedProduct.closedSpectralProjection X
              (Ici (((j + 1 : ℕ) : ℝ) * δ))) * (coefficientProductEmbedding (A := A)) a := by
  have scalar0 (D : Type u) [NonUnitalCStarAlgebra D] : IsScalarTower ℝ D D := inferInstance
  let : IsScalarTower ℝ (CoefficientOperatorProduct A) (CoefficientOperatorProduct A) :=
    scalar0 (CoefficientOperatorProduct A)
  have scalar1 (D : Type u) [NonUnitalCStarAlgebra D] : SMulCommClass ℝ D D := inferInstance
  let : SMulCommClass ℝ (CoefficientOperatorProduct A) (CoefficientOperatorProduct A) :=
    scalar1 (CoefficientOperatorProduct A)
  rw [(coefficientProductBidualExtension (A := A)).map_add, coefficientProductBidualExtension_canonical]
  have hc : (coefficientProductEmbedding (A := A)) (δ • (star a * a)) =
      star ((coefficientProductEmbedding (A := A)) a) *
        (δ • OperatorBoundedProduct.identity
          (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i)) *
          (coefficientProductEmbedding (A := A)) a := by
    have byConst {D : Type u} [NonUnitalCStarAlgebra D] (f : A →⋆ₙₐ[ℂ] D)
        (e : D) (he : star (f a) * e = star (f a)) :
        f (δ • (star a * a)) = star (f a) * (δ • e) * f a := by
      have hs : f (δ • (star a * a)) = δ • f (star a * a) :=
        (({ toFun := f, map_add' := f.map_add', map_smul' := f.map_smul' } :
          A →ₗ[ℂ] D).restrictScalars ℝ).map_smul δ (star a * a)
      rw [hs, map_mul, map_star, mul_smul_comm, smul_mul_assoc, he]
    exact byConst (coefficientProductEmbedding (A := A)) _ (OperatorBoundedProduct.mul_identity _)
  have distribute {D : Type u} [NonUnitalCStarAlgebra D] (x y z : D) :
      star x * y * x + star x * z * x = star x * (y + z) * x := by
    rw [mul_add, add_mul]
  refine Eq.trans ?_ (distribute ((coefficientProductEmbedding (A := A)) a)
    (δ • OperatorBoundedProduct.identity
      (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i))
    (δ • ∑ j ∈ Finset.range n,
      OperatorBoundedProduct.closedSpectralProjection X (Ici (((j + 1 : ℕ) : ℝ) * δ))))
  refine congrArg₂ (· + ·) hc ?_
  simp only [map_sum, ContinuousLinearMap.map_smul_of_tower (R := ℝ),
    coefficientProductBidualExtension_quadraticBidual,
    coefficientProductBidualExtension_spectralClosedUpperLift X _ (hq _),
    Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [← Fin.sum_univ_eq_sum_range]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
