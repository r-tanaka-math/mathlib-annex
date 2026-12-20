/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicEquiv
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductPredual
import MathlibAnnex.Analysis.Normed.Module.ClosedDualSeparation

/-! # The actual atomic predual inside the original algebra dual

Restriction embeds the concrete operator-product predual isometrically in
`A*`.  The compression preadjoint is the existing `rightSlice` of the same
central support projection.  Its membership in this actual closed range is
proved by Hahn--Banach annihilator separation and the proved kernel formula.
The resulting section of the literal bidual is weak-star continuous on
arbitrary nets, with no norm-boundedness premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open MathlibAnnex.RepresentedBidual MathlibAnnex.FiniteApproximation

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The concrete Banach predual, constructed from all coefficient classes. -/
abbrev CoefficientPredual (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] : Type u :=
  OperatorBoundedProduct.predual
    (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)

/-- The actual product inclusion as a continuous linear map.  The target
is the bounded product itself, rather than a single-Hilbert representation. -/
def coefficientProductContinuousLinearMap : A →L[ℂ] CoefficientOperatorProduct A :=
  LinearMap.mkContinuous
    ({ toFun := coefficientProductEmbedding (A := A)
       map_add' := (coefficientProductEmbedding (A := A)).map_add'
       map_smul' := (coefficientProductEmbedding (A := A)).map_smul' } :
      A →ₗ[ℂ] CoefficientOperatorProduct A) 1 (fun a => by
    change ‖(coefficientProductEmbedding (A := A)) a‖ ≤ 1 * ‖a‖
    rw [norm_coefficientProductEmbedding, one_mul])

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem coefficientProductContinuousLinearMap_apply (a : A) :
    (coefficientProductContinuousLinearMap (A := A)) a = (coefficientProductEmbedding (A := A)) a := rfl

-- Use the inherited structures from the existing product predual.
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false
set_option backward.synthInstance.canonInstances false

local instance {ι : Type*} (H : ι → Type*) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] :
    NormedSpace ℂ (OperatorBoundedProduct.predual H) := inferInstance

local instance {ι : Type*} (H : ι → Type*) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] :
    NormedAddCommGroup (StrongDual ℂ (OperatorBoundedProduct.predual H)) :=
  (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
    (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := OperatorBoundedProduct.predual H)

local instance {ι : Type*} (H : ι → Type*) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] :
    NormedSpace ℂ (StrongDual ℂ (OperatorBoundedProduct.predual H)) :=
  (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
    (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := OperatorBoundedProduct.predual H)

local instance {ι : Type*} (H : ι → Type*) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] :
    TopologicalSpace (StrongDual ℂ (OperatorBoundedProduct.predual H)) := inferInstance

local instance {ι : Type*} (H : ι → Type*) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] :
    ContinuousAdd (StrongDual ℂ (OperatorBoundedProduct H)) := inferInstance

set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive
  cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector
set_option backward.synthInstance.canonInstances true

/-- Restriction to the existing original-algebra inclusion. -/
def coefficientPredualRestriction : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) →L[ℂ] StrongDual ℂ A :=
  by
    let restriction := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
      [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (T : A →L[ℂ] OperatorBoundedProduct H) =>
        (dualMap T).comp (OperatorBoundedProduct.predual H).subtypeL
    let T := coefficientProductContinuousLinearMap (A := A)
    let R := restriction (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) T
    exact R

@[simp]
theorem coefficientPredualRestriction_apply (f : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) (a : A) :
    (coefficientPredualRestriction (A := A)) f a = f.val ((coefficientProductEmbedding (A := A)) a) := rfl

set_option maxHeartbeats 3700000 in
/-- The actual quotient direction is adjoint to this same restriction map. -/
theorem coefficientPredualRestriction_pairing
    (f : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) (F : StrongDual ℂ (StrongDual ℂ A)) :
    f.val ((coefficientProductBidualExtension (A := A)) F) = F ((coefficientPredualRestriction (A := A)) f) := by
  have pair {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (X : OperatorBoundedProduct H) (iota : A →L[ℂ] OperatorBoundedProduct H)
      (hgen' : ∀ (q : ι) (xi eta : H q), inner ℂ eta (X q xi) =
        F ((OperatorBoundedProduct.coordinateFunctional (H := H) q xi eta).comp iota))
      (p : OperatorBoundedProduct.predual H) : p.val X = F (((dualMap iota).comp (OperatorBoundedProduct.predual H).subtypeL) p) := by
    let M := OperatorBoundedProduct H
    let Q : Submodule ℂ (StrongDual ℂ M) :=
      (NormedSpace.inclusionInDoubleDual ℂ M X - F.comp (dualMap iota)).ker
    have hQclosed : IsClosed (Q : Set (StrongDual ℂ M)) := by
      change IsClosed {g | (NormedSpace.inclusionInDoubleDual ℂ M X - F.comp (dualMap iota)) g = 0}
      exact isClosed_eq (NormedSpace.inclusionInDoubleDual ℂ M X - F.comp (dualMap iota)).continuous continuous_const
    have hgen : OperatorBoundedProduct.coordinateFunctionals H ⊆ Q := by
      rintro g ⟨q, xi, eta, rfl⟩
      change inner ℂ eta (X q xi) -
        F ((OperatorBoundedProduct.coordinateFunctional (H := H) q xi eta).comp iota) = 0
      exact sub_eq_zero.mpr (hgen' q xi eta)
    have hspan : OperatorBoundedProduct.predual H ≤ Q :=
      (Submodule.span ℂ (OperatorBoundedProduct.coordinateFunctionals H)).topologicalClosure_minimal
        (Submodule.span_le.mpr hgen) hQclosed
    have hf := hspan p.property
    change p.val X - F (p.val.comp iota) = 0 at hf
    exact sub_eq_zero.mp hf
  have ha := pair (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (coefficientProductBidualExtension (A := A) F) (coefficientProductContinuousLinearMap (A := A))
    (by
      intro q xi eta
      have hg := OperatorBoundedProduct.coefficient_bidualExtension
        (A := A) (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))
        coefficientComponentRepresentation F q xi (innerSL ℂ eta)
      exact hg) f
  exact ha
/-- Sharp bidual lifts prove that restriction preserves the original norm. -/
theorem norm_coefficientPredualRestriction (f : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :
    ‖(coefficientPredualRestriction (A := A)) f‖ = ‖f‖ := by
  have bounds {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (T : A →L[ℂ] OperatorBoundedProduct H)
      (Z : StrongDual ℂ (StrongDual ℂ A) →L[ℂ] OperatorBoundedProduct H)
      (R : OperatorBoundedProduct.predual H →L[ℂ] StrongDual ℂ A)
      (p : OperatorBoundedProduct.predual H)
      (hT : ∀ a : A, ‖T a‖ = ‖a‖) (hr : ∀ a : A, R p a = p.val (T a))
      (lift : ∀ X : OperatorBoundedProduct H, ∃ F, Z F = X ∧ ‖F‖ = ‖X‖)
      (hp : ∀ F, p.val (Z F) = F (R p)) : ‖R p‖ = ‖p‖ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p)
      intro a
      have hx := p.val.le_opNorm (T a)
      rw [hT] at hx
      rw [hr]
      exact hx
    · change ‖p.val‖ ≤ ‖R p‖
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro X
      obtain ⟨F, hF, hn⟩ := lift X
      rw [← hn, ← hF, hp, mul_comm]
      exact F.le_opNorm (R p)
  have h := bounds (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (coefficientProductContinuousLinearMap (A := A))
    (coefficientProductBidualExtension (A := A)) (coefficientPredualRestriction (A := A)) f
    (norm_coefficientProductEmbedding (A := A))
    (coefficientPredualRestriction_apply (A := A) f)
    (coefficientProductBidualExtension_exists_preimage_norm_eq (A := A))
    (coefficientPredualRestriction_pairing (A := A) f)
  exact h

set_option maxHeartbeats 4100000 in
/-- The actual isometric predual inclusion, with no new normality field. -/
def coefficientPredualIsometry : (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] =>
      OperatorBoundedProduct.predual H →ₗᵢ[ℂ] StrongDual ℂ A) (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) := by
  let iso := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (R : (OperatorBoundedProduct.predual H) →L[ℂ] StrongDual ℂ A) (h : ∀ p : OperatorBoundedProduct.predual H, ‖R p‖ = ‖p‖) =>
    ({ toLinearMap := R.toLinearMap, norm_map' := h } : (OperatorBoundedProduct.predual H) →ₗᵢ[ℂ] StrongDual ℂ A)
  let e := iso (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (coefficientPredualRestriction (A := A))
    (norm_coefficientPredualRestriction (A := A))
  exact e

theorem coefficientPredualRestriction_injective :
    Function.Injective (coefficientPredualRestriction (A := A)) := by
  have inj {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (e : OperatorBoundedProduct.predual H →ₗᵢ[ℂ] StrongDual ℂ A) :
      Function.Injective e := e.isometry.injective
  exact inj (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (coefficientPredualIsometry (A := A))

theorem isClosed_range_coefficientPredualRestriction :
    IsClosed (Set.range (coefficientPredualRestriction (A := A))) := by
  have closed {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (e : OperatorBoundedProduct.predual H →ₗᵢ[ℂ] StrongDual ℂ A) :
      IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  exact closed (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (coefficientPredualIsometry (A := A))

/-- The annihilator of the actual predual image is the actual bidual kernel. -/
theorem coefficientProductBidualExtension_eq_zero_iff_predual
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    (coefficientProductBidualExtension (A := A)) F = 0 ↔
      ∀ f : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)), F ((coefficientPredualRestriction (A := A)) f) = 0 := by
  constructor
  · intro h f
    have he := congrArg f.val h
    have hz := (f.val.toLinearMap).map_zero
    exact (coefficientPredualRestriction_pairing f F).symm.trans (he.trans hz)
  · intro h
    have inject {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
        (X : OperatorBoundedProduct H)
        (hx : ∀ p : OperatorBoundedProduct.predual H, p.val X = 0) : X = 0 := by
      let e := OperatorBoundedProduct.predualEquiv (H := H)
      apply e.injective
      apply ContinuousLinearMap.ext
      intro p
      have hz := congrArg (fun g : StrongDual ℂ (OperatorBoundedProduct.predual H) => g p) e.map_zero
      exact (hx p).trans hz.symm
    exact inject (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) ((coefficientProductBidualExtension (A := A)) F)
      (fun p => (coefficientPredualRestriction_pairing p F).trans (h p))

/-- The existing Arens right-slice at the same central projection lands in
the constructed predual image.  The key range assertion is proved, not
included as an assumed structure field. -/
theorem rightSlice_support_mem_range_coefficientPredualRestriction
    (f : StrongDual ℂ A) :
    rightSlice (coefficientBidualSupportProjection (A := A)) f ∈
      Set.range (coefficientPredualRestriction (A := A)) := by
  let P := (coefficientPredualRestriction (A := A)).range
  apply (P.mem_iff_forall_continuous_annihilator
    isClosed_range_coefficientPredualRestriction _).mpr
  intro F hF
  have hzero : (coefficientProductBidualExtension (A := A)) F = 0 := by
    apply (coefficientProductBidualExtension_eq_zero_iff_predual F).mpr
    intro g
    exact hF _ ⟨g, rfl⟩
  have hs := (coefficientProductBidualExtension_eq_zero_iff_arensProduct_supportProjection F).mp hzero
  have hr : arensProduct F (coefficientBidualSupportProjection (A := A)) = 0 := by
    rw [← coefficientBidualSupportProjection_central, hs]
  exact congrArg (fun G : StrongDual ℂ (StrongDual ℂ A) => G f) hr

set_option maxHeartbeats 5500000 in
/-- Compression of `A*` onto the actual atomic predual. -/
def coefficientPredualCompression : (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] =>
      StrongDual ℂ A →L[ℂ] OperatorBoundedProduct.predual H) (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) := by
  let compress := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (R : OperatorBoundedProduct.predual H →L[ℂ] StrongDual ℂ A)
      (hRi : Function.Injective R) (hRn : ∀ p, ‖R p‖ = ‖p‖)
      (hmem : ∀ f : StrongDual ℂ A,
        rightSlice (coefficientBidualSupportProjection (A := A)) f ∈ Set.range R) =>
    let w : StrongDual ℂ A → OperatorBoundedProduct.predual H := fun f =>
      Classical.choose (hmem f)
    have hw : ∀ f, R (w f) = rightSlice (coefficientBidualSupportProjection (A := A)) f :=
      fun f => Classical.choose_spec (hmem f)
    let C : StrongDual ℂ A →ₗ[ℂ] OperatorBoundedProduct.predual H :=
      { toFun := w
        map_add' := by
          intro f g
          apply hRi
          rw [map_add R]
          exact (hw (f + g)).trans
            ((map_add (rightSlice (coefficientBidualSupportProjection (A := A))) f g).trans
              (congrArg₂ (· + ·) (hw f).symm (hw g).symm))
        map_smul' := by
          intro c f
          apply hRi
          change R (w (c • f)) = R (c • w f)
          rw [map_smul R]
          exact (hw (c • f)).trans
            ((map_smul (rightSlice (coefficientBidualSupportProjection (A := A))) c f).trans
              (congrArg (c • ·) (hw f).symm)) }
    LinearMap.mkContinuous (σ := RingHom.id ℂ) (E := StrongDual ℂ A)
      (F := OperatorBoundedProduct.predual H) C 1 (fun f => by
        change ‖w f‖ ≤ 1 * ‖f‖
        rw [one_mul, ← hRn (w f), hw f]
        calc
          ‖rightSlice (coefficientBidualSupportProjection (A := A)) f‖ ≤
              ‖rightSlice (coefficientBidualSupportProjection (A := A))‖ * ‖f‖ :=
            (rightSlice (coefficientBidualSupportProjection (A := A))).le_opNorm f
          _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
            ((norm_rightSlice_le _).trans norm_coefficientBidualSupportProjection_le) (norm_nonneg f)
          _ = ‖f‖ := one_mul _)
  exact compress (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (coefficientPredualRestriction (A := A))
    (coefficientPredualRestriction_injective (A := A))
    (norm_coefficientPredualRestriction (A := A))
    (rightSlice_support_mem_range_coefficientPredualRestriction (A := A))

@[simp]
theorem coefficientPredualRestriction_compression (f : StrongDual ℂ A) :
    (coefficientPredualRestriction (A := A)) ((coefficientPredualCompression (A := A)) f) =
      rightSlice (coefficientBidualSupportProjection (A := A)) f :=
  Classical.choose_spec (rightSlice_support_mem_range_coefficientPredualRestriction f)

/-- Restriction followed by compression is literally the identity. -/
@[simp]
theorem coefficientPredualCompression_restriction (f : (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :
    (coefficientPredualCompression (A := A)) ((coefficientPredualRestriction (A := A)) f) = f := by
  apply coefficientPredualRestriction_injective (A := A)
  refine (coefficientPredualRestriction_compression ((coefficientPredualRestriction (A := A)) f)).trans ?_
  apply ContinuousLinearMap.ext
  intro a
  let F := NormedSpace.inclusionInDoubleDual ℂ A a
  have hc := congrArg (fun W : StrongDual ℂ (StrongDual ℂ A) =>
      W ((coefficientPredualRestriction (A := A)) f)) (coefficientBidualSupportProjection_central F).symm
  have hp := coefficientPredualRestriction_pairing f
    (arensProduct (coefficientBidualSupportProjection (A := A)) F)
  have he := congrArg f.val (coefficientProductBidualExtension_arensProduct_supportProjection F)
  exact hc.trans (hp.symm.trans (he.trans (coefficientPredualRestriction_pairing f F)))

/-- The actual supported section of the literal bidual, as an adjoint of a
constructed predual map. -/
def coefficientPredualSection :
    (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)] =>
      StrongDual ℂ (OperatorBoundedProduct.predual H) →L[ℂ] StrongDual ℂ (StrongDual ℂ A)) (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) := by
  let sec := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      (C : StrongDual ℂ A →L[ℂ] OperatorBoundedProduct.predual H) =>
    dualMap (𝕜 := ℂ) (X := StrongDual ℂ A) (Z := OperatorBoundedProduct.predual H) C
  let S := sec (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (coefficientPredualCompression (A := A))
  exact S

@[simp]
theorem coefficientPredualSection_apply (G : StrongDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))))
    (f : StrongDual ℂ A) :
    (coefficientPredualSection (A := A)) G f = G ((coefficientPredualCompression (A := A)) f) := rfl

/-- The section on an actual quotient value is the same central compression. -/
theorem coefficientPredualSection_quotient (F : StrongDual ℂ (StrongDual ℂ A)) :
    (coefficientPredualSection (A := A))
      ((OperatorBoundedProduct.predualEquiv (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) ((coefficientProductBidualExtension (A := A)) F)) =
        arensProduct (coefficientBidualSupportProjection (A := A)) F := by
  apply ContinuousLinearMap.ext
  intro f
  rw [coefficientPredualSection_apply, OperatorBoundedProduct.predualEquiv_apply,
    coefficientPredualRestriction_pairing, coefficientPredualRestriction_compression]
  exact congrArg (fun G : StrongDual ℂ (StrongDual ℂ A) => G f)
    (coefficientBidualSupportProjection_central F).symm

/-- The section is a right inverse on the entire actual predual dual. -/
theorem coefficientPredualSection_right_inverse (G : StrongDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))) :
    (OperatorBoundedProduct.predualEquiv (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))
      ((coefficientProductBidualExtension (A := A)) ((coefficientPredualSection (A := A)) G)) = G := by
  apply ContinuousLinearMap.ext
  intro f
  have hp := coefficientPredualRestriction_pairing f ((coefficientPredualSection (A := A)) G)
  have he := congrArg G (coefficientPredualCompression_restriction f)
  exact hp.trans he

/-- The section range lies in the same actual central support. -/
theorem coefficientPredualSection_supported (G : StrongDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))) :
    arensProduct (coefficientBidualSupportProjection (A := A)) ((coefficientPredualSection (A := A)) G) =
      (coefficientPredualSection (A := A)) G := by
  have h := coefficientPredualSection_quotient ((coefficientPredualSection (A := A)) G)
  have he := congrArg (coefficientPredualSection (A := A)) (coefficientPredualSection_right_inverse G)
  exact h.symm.trans he

/-- Actual weak-star continuity follows from fixed predual pairings. -/
theorem coefficientPredualSection_weakStarContinuous :
    Continuous (fun G : WeakDual ℂ ((OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) =>
      StrongDual.toWeakDual ((coefficientPredualSection (A := A)) (WeakDual.toStrongDual G))) := by
  apply WeakDual.continuous_of_continuous_eval
  intro f
  exact WeakDual.eval_continuous ((coefficientPredualCompression (A := A)) f)

/-- The quotient direction is continuous for the whole product predual,
not merely coordinate WOT. -/
theorem coefficientProductBidualExtension_weakStarContinuous :
    Continuous (fun F : WeakDual ℂ (StrongDual ℂ A) =>
      StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))
        ((coefficientProductBidualExtension (A := A)) (WeakDual.toStrongDual F)))) := by
  apply WeakDual.continuous_of_continuous_eval
  intro f
  have he := fun (F : WeakDual ℂ (StrongDual ℂ A)) =>
    coefficientPredualRestriction_pairing f (WeakDual.toStrongDual F)
  exact (WeakDual.eval_continuous (coefficientPredualRestriction (A := A) f)).congr
    (fun F => (he F).symm)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
