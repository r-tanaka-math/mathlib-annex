/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProductPredual
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.WeakStarDensity

/-!
# Weak-star density of the actual original atomic image

The full literal Banach bidual has its already proved weak-star dense
canonical copy.  Its existing surjective atomic quotient is continuous
for the whole actual product predual, not merely coordinatewise WOT.
Consequently the actual original algebra has dense image in that weak
dual.  A normal onto map carries this density to the same target image.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

open Set Topology

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual original inclusion in the weak dual of the concrete predual. -/
def coefficientWeakStarEmbedding (a : A) : WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :=
  (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (i : A →⋆ₙₐ[ℂ] OperatorBoundedProduct H) =>
    StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) (i a)))
    (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (coefficientProductEmbedding (A := A))

@[simp]
theorem coefficientWeakStarEmbedding_apply (a : A) (f : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :
    (coefficientWeakStarEmbedding (A := A)) a f = f.val ((coefficientProductEmbedding (A := A)) a) := rfl

attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix

set_option maxHeartbeats 3350000 in
/-- Density holds in the whole actual weak-star topology and does not
replace it by a sequential or norm-bounded convergence condition. -/
theorem denseRange_coefficientWeakStarEmbedding :
    DenseRange (coefficientWeakStarEmbedding (A := A)) := by
  let tr := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (X : OperatorBoundedProduct H) =>
    StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) X)
  have onto {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] :
      Function.Surjective (tr H) := by
    intro X
    obtain ⟨Y, hY⟩ := (OperatorBoundedProduct.predualEquiv (H := H)).surjective (WeakDual.toStrongDual X)
    refine ⟨Y, ?_⟩
    apply WeakDual.toStrongDual.injective
    exact hY
  exact viaFamily (M := CoefficientOperatorProduct A) (N := WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))
    (tr (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (onto (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))
    (coefficientProductEmbedding (A := A)) (coefficientProductBidualExtension (A := A))
    (coefficientProductBidualExtension_surjective (A := A))
    (coefficientProductBidualExtension_canonical (A := A))
    (coefficientProductBidualExtension_weakStarContinuous (A := A))
    (coefficientWeakStarEmbedding (A := A)) (fun _ => rfl)
where
  viaFamily {M N : Type u} [TopologicalSpace N] (R : M → N) (hr : Function.Surjective R)
      (i : A → M) (Z : StrongDual ℂ (StrongDual ℂ A) → M)
      (hs : Function.Surjective Z)
      (hcan : ∀ a : A, Z (NormedSpace.inclusionInDoubleDual ℂ A a) = i a)
      (hq : Continuous (fun F : WeakDual ℂ (StrongDual ℂ A) => R (Z (WeakDual.toStrongDual F))))
      (j : A → N) (hj : ∀ a, j a = R (i a)) : DenseRange j := by
    let q : WeakDual ℂ (StrongDual ℂ A) → N := fun F => R (Z (WeakDual.toStrongDual F))
    intro X
    obtain ⟨Y, hY⟩ := hr X
    obtain ⟨F, hF⟩ := hs Y
    have hcanonical := Bidual.denseRange_weakStarCanonical (A := A) (StrongDual.toWeakDual F)
    have hclosure := mem_closure_image (show Continuous q from hq).continuousAt hcanonical
    have hvalue : q (StrongDual.toWeakDual F) = X := by
      exact (congrArg R hF).trans hY
    have himage : q '' Set.range (fun a : A => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A a)) =
        Set.range j := by
      apply Set.ext
      intro W
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (hj a).trans (congrArg R (hcan a).symm)⟩
      · rintro ⟨a, rfl⟩
        exact ⟨StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a),
          ⟨a, rfl⟩, (congrArg R (hcan a)).trans (hj a).symm⟩
    rw [hvalue, himage] at hclosure
    exact hclosure

variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B]

/-- A continuous onto map of the actual weak duals carries the same
original-algebra image to a dense image. -/
theorem denseRange_comp_coefficientWeakStarEmbedding
    (Phi : WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) → WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q))))
    (hPhi : Continuous Phi) (hs : Function.Surjective Phi) :
    DenseRange (Phi ∘ coefficientWeakStarEmbedding (A := A)) := by
  have transport {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
      (i : A → M) (hd : DenseRange i) (Phi : M → N) (hPhi : Continuous Phi)
      (hs : Function.Surjective Phi) : DenseRange (Phi ∘ i) := by
    intro Y
    obtain ⟨X, rfl⟩ := hs Y
    have hc := mem_closure_image hPhi.continuousAt
      (hd X)
    have he : Phi '' Set.range i =
        Set.range (Phi ∘ i) := by
      apply Set.ext
      intro Z
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨i a, ⟨a, rfl⟩, rfl⟩
    simpa only [he] using hc
  exact transport (M := WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))
    (N := WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)))
    (coefficientWeakStarEmbedding (A := A))
    (denseRange_coefficientWeakStarEmbedding (A := A)) Phi hPhi hs

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
