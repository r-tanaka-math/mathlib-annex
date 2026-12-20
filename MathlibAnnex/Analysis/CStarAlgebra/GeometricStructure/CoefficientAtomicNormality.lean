/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProductPredual
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicJordan
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductNormality

/-! # Weak-star normality of the same atomic Jordan map and inverse

The domain topology is the subspace topology on the actual supported corner
of `WeakDual ℂ (StrongDual ℂ A)`.  Its identification with the existing
enveloping corner is proved below by an actual value equation.  The map is
the already constructed Jordan map, with the same index equivalence and the
same retained implementers.  The separately proved predual range and
compression identities yield continuity without bounded-net assumptions.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNonUnitalNonAssocSemiringSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instSeminormedAddCommGroupSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instAddSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instMulSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instStarSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instSMulComplexSubtypeContinuousLinearMapIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instDistribMulActionComplexSubtypeContinuousLinearMapIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instModuleComplexSubtypeContinuousLinearMapIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instEMetricSpaceSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

section
attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix
attribute [local irreducible] OperatorBoundedProduct.predual
attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS

/-- The actual central corner with its inherited Banach-bidual weak-star
topology.  The defining projection was constructed independently of J. -/
abbrev CoefficientSupportedBidual (A : Type u) [NonUnitalCStarAlgebra A]
    [Nontrivial A] [PartialOrder A] [StarOrderedRing A] : Type u :=
  {F : WeakDual ℂ (StrongDual ℂ A) |
    arensProduct coefficientBidualSupportProjection (WeakDual.toStrongDual F) =
      WeakDual.toStrongDual F}

/-- The actual supported bidual and the whole dual of its concrete predual
are homeomorphic, by the proved quotient and supported section. -/
def coefficientSupportedBidualPredualEquiv :
    CoefficientSupportedBidual A ≃ₜ WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) where
  toFun F :=
    let ev := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] (X : OperatorBoundedProduct H) =>
      StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) X)
    ev (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) ((coefficientProductBidualExtension (A := A)) (WeakDual.toStrongDual F.val))
  invFun G := ⟨StrongDual.toWeakDual ((coefficientPredualSection (A := A)) (WeakDual.toStrongDual G)),
    (coefficientPredualSection_supported (A := A)) _⟩
  left_inv F := by
    apply Subtype.ext
    apply WeakDual.toStrongDual.injective
    exact ((coefficientPredualSection_quotient (A := A)) (WeakDual.toStrongDual F.val)).trans F.property
  right_inv G := by
    apply WeakDual.toStrongDual.injective
    exact (coefficientPredualSection_right_inverse (A := A)) (WeakDual.toStrongDual G)
  continuous_toFun :=
    (coefficientProductBidualExtension_weakStarContinuous (A := A)).comp continuous_subtype_val
  continuous_invFun := (coefficientPredualSection_weakStarContinuous (A := A)).subtype_mk _

@[simp]
theorem coefficientSupportedBidualPredualEquiv_pairing
    (F : CoefficientSupportedBidual A) (f : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :
    (coefficientSupportedBidualPredualEquiv (A := A)) F f =
      F.val ((coefficientPredualRestriction (A := A)) f) :=
  (coefficientPredualRestriction_pairing (A := A)) f (WeakDual.toStrongDual F.val)

@[simp]
theorem coefficientSupportedBidualPredualEquiv_symm_pairing
    (G : WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))) (f : StrongDual ℂ A) :
    ((coefficientSupportedBidualPredualEquiv (A := A)).symm G).val f =
      G ((coefficientPredualCompression (A := A)) f) := rfl

set_option maxHeartbeats 5400000 in
/-- The same actual corner identification, with no topology transported
through the later Jordan map. -/
def coefficientSupportedBidualCornerEquiv :
    CoefficientSupportedBidual A ≃ coefficientAtomicCorner (A := A) :=
  identify (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (CoefficientSupportedBidual A)
    (coefficientAtomicCorner (A := A)) (coefficientSupportedBidualPredualEquiv (A := A)).toEquiv
    (coefficientAtomicCornerEquiv (A := A)).toEquiv
where
  identify {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (L P : Type u) (e : L ≃ WeakDual ℂ (OperatorBoundedProduct.predual H))
      (g : P ≃ OperatorBoundedProduct H) : L ≃ P :=
    (((e.trans (WeakDual.toStrongDual (𝕜 := ℂ) (E := OperatorBoundedProduct.predual H)).toEquiv).trans
      (OperatorBoundedProduct.predualEquiv (H := H)).symm.toEquiv).trans g.symm)

@[simp]
theorem coefficientSupportedBidualCornerEquiv_product (F : CoefficientSupportedBidual A) :
    (coefficientAtomicCornerEquiv (A := A)) ((coefficientSupportedBidualCornerEquiv (A := A)) F) =
      (coefficientProductBidualExtension (A := A)) (WeakDual.toStrongDual F.val) := by
  let X := (coefficientProductBidualExtension (A := A)) (WeakDual.toStrongDual F.val)
  let cancel {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] (Y : OperatorBoundedProduct H) :=
    (OperatorBoundedProduct.predualEquiv (H := H)).symm_apply_apply Y
  let E := coefficientAtomicCornerEquiv (A := A)
  have hx := cancel (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) X
  let y := (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (z : WeakDual ℂ (OperatorBoundedProduct.predual H)) =>
    (OperatorBoundedProduct.predualEquiv (H := H)).symm z.toStrongDual)
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) ((coefficientSupportedBidualPredualEquiv (A := A)) F)
  have hy := E.apply_symm_apply y
  exact hy.trans hx

/-- The algebraic corner value is literally the existing enveloping image
of the original supported Banach-bidual element. -/
theorem coefficientSupportedBidualCornerEquiv_coe (F : CoefficientSupportedBidual A) :
    ((coefficientSupportedBidualCornerEquiv (A := A)) F :
      (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) =
        bidualEnvelopingEquiv (A := A) (WeakDual.toStrongDual F.val) := by
  let T := bidualEnvelopingEquiv (A := A) (WeakDual.toStrongDual F.val)
  have hleft : (coefficientEnvelopingSupportProjection (A := A)) * T = T := by
    have h := congrArg (bidualEnvelopingEquiv (A := A)) F.property
    have hp := (bidualEnvelopingEquiv (A := A)).apply_symm_apply
      (coefficientEnvelopingSupportProjection (A := A))
    have hf := bidualEnvelopingEquiv_arensProduct (A := A)
      (coefficientBidualSupportProjection (A := A)) (WeakDual.toStrongDual F.val)
    exact (congrArg (· * T) hp.symm).trans (hf.symm.trans h)
  have hright : T * (coefficientEnvelopingSupportProjection (A := A)) = T :=
    (coefficientEnvelopingSupportProjection_central T).symm.trans hleft
  have hv : (coefficientSupportedBidualCornerEquiv (A := A)) F =
      (coefficientAtomicCornerCompression (A := A)) T := by
    apply (coefficientAtomicCornerEquiv (A := A)).injective
    have hs := coefficientSupportedBidualCornerEquiv_product (A := A) F
    have hc := coefficientAtomicCornerToProduct_compression (A := A) T
    have hb := coefficientEnvelopingToProduct_bidual (A := A) (WeakDual.toStrongDual F.val)
    exact hs.trans (hc.trans hb).symm
  have hc := coe_coefficientAtomicCornerCompression (A := A) T
  exact (congrArg Subtype.val hv).trans (hc.trans
    ((congrArg (· * (coefficientEnvelopingSupportProjection (A := A))) hleft).trans hright))

end

/-- The actual topology agrees with the restriction of the fixed universal
weak-star/WOT identification; this is not the ordinary norm topology. -/
theorem continuous_coefficientSupportedBidualCornerEquiv_wot :
    Continuous (fun F : CoefficientSupportedBidual A =>
      ContinuousLinearMapWOT.ofCLM
        (((coefficientSupportedBidualCornerEquiv (A := A)) F).val.val)) := by
  have forget {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → Prop}
      (e : X ≃ₜ {y : Y // p y}) (f : CoefficientSupportedBidual A → X) (hf : Continuous f) :
      Continuous (fun F => (e (f F)).val) :=
    continuous_subtype_val.comp (e.continuous.comp hf)
  have h := forget (X := WeakDual ℂ (StrongDual ℂ A))
    (Y := UniversalHilbertSpace A →WOT[ℂ] UniversalHilbertSpace A)
    (p := fun T => T.toCLM ∈ envelopingVonNeumannAlgebra (A := A))
    (bidualEnvelopingWeakStarEquiv (A := A)) (fun F => F.val) continuous_subtype_val
  refine h.congr ?_
  intro F
  exact congrArg (fun T : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra =>
    ContinuousLinearMapWOT.ofCLM T.val) (coefficientSupportedBidualCornerEquiv_coe (A := A) F).symm

attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix
attribute [local irreducible] OperatorBoundedProduct.predual
attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS

variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B]
variable [PartialOrder B] [StarOrderedRing B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

/-- The same product Jordan map on the independently proved actual preduals. -/
def coefficientProductJordanWeakStarEquiv :
    WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) ≃ₜ WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q))) :=
  OperatorBoundedProduct.jordanWeakStarEquiv (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (K := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer)

set_option maxHeartbeats 3500000 in
theorem coefficientProductJordanWeakStarEquiv_same_map (X : CoefficientOperatorProduct A) :
    coefficientProductJordanWeakStarEquiv h hj d
      ((fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
          (Y : OperatorBoundedProduct H) =>
        StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) Y))
          (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) X) =
    ((fun {ι : Type v} (H : ι → Type v) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
          (Y : OperatorBoundedProduct H) =>
        StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) Y))
          (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q) (coefficientProductJordanEquiv h hj d X)) := by
  unfold coefficientProductJordanWeakStarEquiv coefficientProductJordanEquiv
  exact OperatorBoundedProduct.jordanWeakStarEquiv_same_map (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (K := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer) X

set_option maxHeartbeats 3500000 in
theorem coefficientProductJordanWeakStarEquiv_same_inverse (Y : CoefficientOperatorProduct B) :
    (coefficientProductJordanWeakStarEquiv h hj d).symm
      ((fun {ι : Type v} (H : ι → Type v) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
          (Y : OperatorBoundedProduct H) =>
        StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) Y))
          (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q) Y) =
    ((fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
          (Y : OperatorBoundedProduct H) =>
        StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) Y))
          (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) ((coefficientProductJordanEquiv h hj d).symm Y)) := by
  unfold coefficientProductJordanWeakStarEquiv coefficientProductJordanEquiv
  exact OperatorBoundedProduct.jordanWeakStarEquiv_same_inverse (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (K := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer) Y

/-- The actual normal Jordan equivalence on the inherited weak-star central
corners.  Only the already constructed same map is used. -/
def coefficientAtomicJordanWeakStarEquiv :
    CoefficientSupportedBidual A ≃ₜ CoefficientSupportedBidual B :=
  ((coefficientSupportedBidualPredualEquiv (A := A)).trans
    (coefficientProductJordanWeakStarEquiv h hj d)).trans
      (coefficientSupportedBidualPredualEquiv (A := B)).symm

set_option maxHeartbeats 3600000 in
/-- The forward homeomorphism agrees with the same existing atomic J. -/
theorem coefficientAtomicJordanWeakStarEquiv_same_map (F : CoefficientSupportedBidual A) :
    (coefficientSupportedBidualCornerEquiv (A := B)) (coefficientAtomicJordanWeakStarEquiv h hj d F) =
      coefficientAtomicJordanEquiv h hj d ((coefficientSupportedBidualCornerEquiv (A := A)) F) := by
  apply (coefficientAtomicCornerEquiv (A := B)).injective
  have inj {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
      [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (X Y : OperatorBoundedProduct K)
      (he : StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := K)) X) =
            StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := K)) Y)) :
      X = Y :=
    (OperatorBoundedProduct.predualEquiv (H := K)).injective
      (StrongDual.toWeakDual.injective he)
  let X := (coefficientProductBidualExtension (A := A)) (WeakDual.toStrongDual F.val)
  let G := (coefficientAtomicJordanWeakStarEquiv h hj d) F
  have hcancel := (coefficientSupportedBidualPredualEquiv (A := B)).apply_symm_apply
    (coefficientProductJordanWeakStarEquiv h hj d ((coefficientSupportedBidualPredualEquiv (A := A)) F))
  have hprod := coefficientProductJordanWeakStarEquiv_same_map h hj d X
  have he := inj (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    ((coefficientProductBidualExtension (A := B)) (WeakDual.toStrongDual G.val))
    ((coefficientProductJordanEquiv h hj d) X) (hcancel.trans hprod)
  have hu := coefficientSupportedBidualCornerEquiv_product (A := A) F
  have ht := coefficientSupportedBidualCornerEquiv_product (A := B) G
  have hjord := coefficientAtomicJordanEquiv_product h hj d
    ((coefficientSupportedBidualCornerEquiv (A := A)) F)
  exact ht.trans <| he.trans (hjord.trans (congrArg (coefficientProductJordanEquiv h hj d) hu)).symm

/-- The inverse homeomorphism agrees with the actual inverse of the same J. -/
theorem coefficientAtomicJordanWeakStarEquiv_same_inverse (G : CoefficientSupportedBidual B) :
    (coefficientSupportedBidualCornerEquiv (A := A)) ((coefficientAtomicJordanWeakStarEquiv h hj d).symm G) =
      (coefficientAtomicJordanEquiv h hj d).symm ((coefficientSupportedBidualCornerEquiv (A := B)) G) := by
  apply (coefficientAtomicJordanEquiv h hj d).injective
  have he := coefficientAtomicJordanWeakStarEquiv_same_map h hj d
    ((coefficientAtomicJordanWeakStarEquiv h hj d).symm G)
  have hw := congrArg (coefficientSupportedBidualCornerEquiv (A := B)) ((coefficientAtomicJordanWeakStarEquiv h hj d).apply_symm_apply G)
  exact he.symm.trans (hw.trans ((coefficientAtomicJordanEquiv h hj d).apply_symm_apply ((coefficientSupportedBidualCornerEquiv (A := B)) G)).symm)

theorem continuous_coefficientAtomicJordanWeakStarEquiv :
    Continuous (coefficientAtomicJordanWeakStarEquiv h hj d) :=
  (coefficientAtomicJordanWeakStarEquiv h hj d).continuous

theorem continuous_coefficientAtomicJordanWeakStarEquiv_symm :
    Continuous (coefficientAtomicJordanWeakStarEquiv h hj d).symm :=
  (coefficientAtomicJordanWeakStarEquiv h hj d).symm.continuous

/-- Original full closure assumptions supply the same normal atomic map. -/
def coefficientAtomicJordanWeakStarEquivOfPreservesClosures
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    CoefficientSupportedBidual A ≃ₜ CoefficientSupportedBidual B :=
  coefficientAtomicJordanWeakStarEquiv h hh.1 (coefficientComponentLocalImplementation h hh)

/-- Original reduced data supply normality of the same construction;
no original-algebra descent conclusion is added here. -/
def coefficientAtomicJordanWeakStarEquivOfPairDegeneracy
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    CoefficientSupportedBidual A ≃ₜ CoefficientSupportedBidual B :=
  coefficientAtomicJordanWeakStarEquiv h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
