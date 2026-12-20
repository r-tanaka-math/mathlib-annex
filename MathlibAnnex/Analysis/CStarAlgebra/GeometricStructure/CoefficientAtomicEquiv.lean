/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicRange

/-!
# The actual atomic support corner and the full coefficient operator product

The source is the existing corner of the actual all-state enveloping algebra,
at the central support of the actual coefficient representation. Its forward
map is the actual Banach-bidual coordinate extension after the inverse of the
existing envelope equivalence. Its inverse is uniquely determined by the
same support compression of any actual bidual preimage.

The bundled equivalence preserves the inherited norm, multiplication and
star. The original nonunital algebra inclusion is its actual support
compression. No weak-star normality or general Ding--Ng descent is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 480000
set_option synthInstance.maxSize 2048
noncomputable section
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

/-- The same central support as in the literal-bidual construction, now as
an element of the existing concrete envelope. -/
def coefficientEnvelopingSupportProjection :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
  envelopingRepresentationSupportProjection (coefficientAtomicRepresentation (A := A))
    isNondegenerate_coefficientAtomicRepresentation

theorem isStarProjection_coefficientEnvelopingSupportProjection :
    IsStarProjection (coefficientEnvelopingSupportProjection (A := A)) :=
  ⟨envelopingRepresentationSupportProjection_idem _ _,
    envelopingRepresentationSupportProjection_star _ _⟩

theorem coefficientEnvelopingSupportProjection_central
    (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) :
    (coefficientEnvelopingSupportProjection (A := A)) * S = S * (coefficientEnvelopingSupportProjection (A := A)) :=
  envelopingRepresentationSupportProjection_central _ _ S

/-- The existing norm-closed corner, without a replacement carrier or norm. -/
abbrev coefficientAtomicCorner :
    NonUnitalStarSubalgebra ℂ (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
  VonNeumannAlgebra.corner (envelopingVonNeumannAlgebra (A := A))
    (coefficientEnvelopingSupportProjection (A := A)) isStarProjection_coefficientEnvelopingSupportProjection

/-- The distinguished identity of the actual corner is its support projection. -/
def coefficientAtomicCornerUnit : coefficientAtomicCorner (A := A) :=
  VonNeumannAlgebra.cornerUnit _ _ isStarProjection_coefficientEnvelopingSupportProjection

/-- Literal support compression in the existing concrete envelope. -/
def coefficientAtomicCornerCompression :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra →ₗ[ℂ]
      coefficientAtomicCorner (A := A) :=
  VonNeumannAlgebra.cornerCompression _ _ isStarProjection_coefficientEnvelopingSupportProjection

@[simp]
theorem coe_coefficientAtomicCornerCompression
    (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) :
    ((coefficientAtomicCornerCompression (A := A)) S :
      (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) =
      (coefficientEnvelopingSupportProjection (A := A)) * S * (coefficientEnvelopingSupportProjection (A := A)) := rfl

/-- The actual coordinate map on the whole concrete envelope. -/
def coefficientEnvelopingToProduct :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra →⋆ₙₐ[ℂ]
      CoefficientOperatorProduct A where
  toFun S := (coefficientProductBidualExtension (A := A)) ((bidualEnvelopingEquiv (A := A)).symm S)
  map_zero' :=
    (congrArg (coefficientProductBidualExtension (A := A)) ((bidualEnvelopingEquiv (A := A)).symm.map_zero)).trans
      (map_zero (coefficientProductBidualExtension (A := A)))
  map_add' S T :=
    (congrArg (coefficientProductBidualExtension (A := A)) ((bidualEnvelopingEquiv (A := A)).symm.map_add S T)).trans
      (map_add (coefficientProductBidualExtension (A := A))
        ((bidualEnvelopingEquiv (A := A)).symm S) ((bidualEnvelopingEquiv (A := A)).symm T))
  map_smul' c S :=
    (congrArg (coefficientProductBidualExtension (A := A)) ((bidualEnvelopingEquiv (A := A)).symm.map_smul c S)).trans
      (map_smul (coefficientProductBidualExtension (A := A)) c ((bidualEnvelopingEquiv (A := A)).symm S))
  map_mul' S T :=
    (congrArg (coefficientProductBidualExtension (A := A))
      (bidualEnvelopingEquiv_symm_mul (A := A) S T)).trans
      (coefficientProductBidualExtension_arensProduct (A := A)
        ((bidualEnvelopingEquiv (A := A)).symm S) ((bidualEnvelopingEquiv (A := A)).symm T))
  map_star' S :=
    (congrArg (coefficientProductBidualExtension (A := A))
      (bidualEnvelopingEquiv_symm_star (A := A) S)).trans
      (coefficientProductBidualExtension_bidualStar (A := A) ((bidualEnvelopingEquiv (A := A)).symm S))

@[simp]
theorem coefficientEnvelopingToProduct_apply
    (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) :
    (coefficientEnvelopingToProduct (A := A)) S =
      (coefficientProductBidualExtension (A := A)) ((bidualEnvelopingEquiv (A := A)).symm S) := rfl

@[simp]
theorem coefficientEnvelopingToProduct_bidual
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    (coefficientEnvelopingToProduct (A := A)) (bidualEnvelopingEquiv (A := A) F) =
      (coefficientProductBidualExtension (A := A)) F := by
  rw [coefficientEnvelopingToProduct_apply, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem coefficientEnvelopingToProduct_inclusion (a : A) :
    (coefficientEnvelopingToProduct (A := A)) (envelopingInclusion (A := A) a) =
      (coefficientProductEmbedding (A := A)) a := by
  have hi := congrArg (coefficientEnvelopingToProduct (A := A))
    (bidualEnvelopingEquiv_canonical a).symm
  have he := coefficientEnvelopingToProduct_bidual (A := A)
    (NormedSpace.inclusionInDoubleDual ℂ A a)
  exact hi.trans (he.trans (coefficientProductBidualExtension_canonical a))

@[simp]
theorem coefficientEnvelopingToProduct_supportProjection :
    (coefficientEnvelopingToProduct (A := A)) (coefficientEnvelopingSupportProjection (A := A)) =
      OperatorBoundedProduct.identity
        (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) :=
  coefficientProductBidualExtension_supportProjection (A := A)

/-- Its norm is exactly the inherited norm of the same central compression. -/
theorem norm_coefficientEnvelopingToProduct
    (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) :
    ‖(coefficientEnvelopingToProduct (A := A)) S‖ = ‖(coefficientEnvelopingSupportProjection (A := A)) * S‖ := by
  let p := (coefficientEnvelopingSupportProjection (A := A))
  let F := (bidualEnvelopingEquiv (A := A)).symm S
  have hp := (bidualEnvelopingEquiv (A := A)).apply_symm_apply p
  have hs := (bidualEnvelopingEquiv (A := A)).apply_symm_apply S
  have hm := bidualEnvelopingEquiv_arensProduct (A := A)
    ((bidualEnvelopingEquiv (A := A)).symm p) F
  have hproduct := hm.trans (congrArg₂ (· * ·) hp hs)
  have he := (bidualEnvelopingEquiv (A := A)).norm_map
    (arensProduct ((bidualEnvelopingEquiv (A := A)).symm p) F)
  have hn := (norm_arensProduct_coefficientBidualSupportProjection (A := A) F).symm
  exact hn.trans (he.symm.trans (congrArg norm hproduct))

-- Resolve the inherited instances before specializing the ambient Hilbert space.
local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    Norm D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    NonUnitalNonAssocSemiring D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    SeminormedAddCommGroup D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    NormedAddCommGroup D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    Add D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    Mul D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    Star D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    SMul ℂ D := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    @DistribMulAction ℂ D _
    (@AddCommMonoid.toAddMonoid _ (@NonUnitalNonAssocSemiring.toAddCommMonoid _ inferInstance)) := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    @Module ℂ D _
    (@AddCommGroup.toAddCommMonoid _ (@SeminormedAddCommGroup.toAddCommGroup _ inferInstance)) := inferInstance

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra) :
    EMetricSpace D := inferInstance

/-- The actual forward map, restricted to the actual support corner. -/
def coefficientAtomicCornerToProduct :
    coefficientAtomicCorner (A := A) →⋆ₙₐ[ℂ] CoefficientOperatorProduct A :=
  (coefficientEnvelopingToProduct (A := A)).comp
    (NonUnitalStarSubalgebraClass.subtype (R := ℂ) (coefficientAtomicCorner (A := A)))

@[simp]
theorem coefficientAtomicCornerToProduct_apply (S : coefficientAtomicCorner (A := A)) :
    (coefficientAtomicCornerToProduct (A := A)) S =
      (coefficientProductBidualExtension (A := A)) ((bidualEnvelopingEquiv (A := A)).symm
        (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)) := rfl

/-- Compressing any envelope preimage has exactly the same bounded-family value. -/
theorem coefficientAtomicCornerToProduct_compression
    (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) :
    (coefficientAtomicCornerToProduct (A := A)) ((coefficientAtomicCornerCompression (A := A)) S) =
      (coefficientEnvelopingToProduct (A := A)) S := by
  change (coefficientEnvelopingToProduct (A := A))
    ((coefficientEnvelopingSupportProjection (A := A)) * S * (coefficientEnvelopingSupportProjection (A := A))) =
      (coefficientEnvelopingToProduct (A := A)) S
  let p := coefficientEnvelopingSupportProjection (A := A)
  let f := coefficientEnvelopingToProduct (A := A)
  let X := f S
  have hm := f.map_mul' (p * S) p
  have hn := f.map_mul' p S
  have hp := coefficientEnvelopingToProduct_supportProjection (A := A)
  have hleft := hn.trans ((congrArg (fun U : CoefficientOperatorProduct A => U * X)
    hp).trans (OperatorBoundedProduct.identity_mul X))
  have hright := congrArg₂ (fun U V : CoefficientOperatorProduct A => U * V) hleft hp
  exact hm.trans (hright.trans (OperatorBoundedProduct.mul_identity X))

@[simp]
theorem norm_coefficientAtomicCornerToProduct (S : coefficientAtomicCorner (A := A)) :
    ‖(coefficientAtomicCornerToProduct (A := A)) S‖ = ‖S‖ := by
  change ‖(coefficientEnvelopingToProduct (A := A))
    (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)‖ =
      ‖(S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)‖
  simpa only [S.property.1] using
    norm_coefficientEnvelopingToProduct
      (S : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)

theorem isometry_coefficientAtomicCornerToProduct :
    Isometry (coefficientAtomicCornerToProduct (A := A)) := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  exact norm_coefficientAtomicCornerToProduct

theorem coefficientAtomicCornerToProduct_injective :
    Function.Injective (coefficientAtomicCornerToProduct (A := A)) :=
  (isometry_coefficientAtomicCornerToProduct (A := A)).injective

/-- Surjectivity uses actual bidual preimages, followed by the same central
support compression; it does not assume an atomic-model realization. -/
theorem coefficientAtomicCornerToProduct_surjective :
    Function.Surjective (coefficientAtomicCornerToProduct (A := A)) := by
  intro X
  refine (coefficientProductBidualExtension_surjective (A := A) X).elim fun F hF => ?_
  have hc := coefficientAtomicCornerToProduct_compression (A := A)
    (bidualEnvelopingEquiv (A := A) F)
  have hb := coefficientEnvelopingToProduct_bidual (A := A) F
  exact ⟨coefficientAtomicCornerCompression (A := A) (bidualEnvelopingEquiv (A := A) F),
    hc.trans (hb.trans hF)⟩

/-- The actual nonunital star-algebra equivalence from the actual central
support corner to all bounded families over all selected unitary classes. -/
def coefficientAtomicCornerEquiv :
    coefficientAtomicCorner (A := A) ≃⋆ₐ[ℂ] CoefficientOperatorProduct A :=
  StarAlgEquiv.ofBijective (coefficientAtomicCornerToProduct (A := A))
    ⟨coefficientAtomicCornerToProduct_injective, coefficientAtomicCornerToProduct_surjective⟩

@[simp]
theorem coefficientAtomicCornerEquiv_apply (S : coefficientAtomicCorner (A := A)) :
    (coefficientAtomicCornerEquiv (A := A)) S = (coefficientAtomicCornerToProduct (A := A)) S := rfl

@[simp]
theorem norm_coefficientAtomicCornerEquiv (S : coefficientAtomicCorner (A := A)) :
    ‖(coefficientAtomicCornerEquiv (A := A)) S‖ = ‖S‖ := norm_coefficientAtomicCornerToProduct S

/-- The same forward and inverse functions, bundled with the inherited isometry. -/
def coefficientAtomicCornerLinearIsometryEquiv :
    coefficientAtomicCorner (A := A) ≃ₗᵢ[ℂ] CoefficientOperatorProduct A where
  toFun := (coefficientAtomicCornerEquiv (A := A))
  invFun := (coefficientAtomicCornerEquiv (A := A)).symm
  left_inv := (coefficientAtomicCornerEquiv (A := A)).symm_apply_apply
  right_inv := (coefficientAtomicCornerEquiv (A := A)).apply_symm_apply
  map_add' := (coefficientAtomicCornerEquiv (A := A)).map_add'
  map_smul' := (coefficientAtomicCornerEquiv (A := A)).map_smul'
  norm_map' := norm_coefficientAtomicCornerEquiv (A := A)

/-- The actual inverse is the same support compression of every bidual
preimage. In particular it is independent of which preimage was obtained. -/
theorem coefficientAtomicCornerEquiv_symm_apply_bidual
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    (coefficientAtomicCornerEquiv (A := A)).symm ((coefficientProductBidualExtension (A := A)) F) =
      (coefficientAtomicCornerCompression (A := A)) (bidualEnvelopingEquiv (A := A) F) := by
  apply (coefficientAtomicCornerEquiv (A := A)).injective
  have hleft := (coefficientAtomicCornerEquiv (A := A)).apply_symm_apply
    (coefficientProductBidualExtension (A := A) F)
  have hright := coefficientAtomicCornerToProduct_compression (A := A)
    (bidualEnvelopingEquiv (A := A) F)
  exact hleft.trans (hright.trans (coefficientEnvelopingToProduct_bidual (A := A) F)).symm

theorem coefficientAtomicCornerEquiv_symm_eq_compression
    (X : CoefficientOperatorProduct A) (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : (coefficientProductBidualExtension (A := A)) F = X) :
    (coefficientAtomicCornerEquiv (A := A)).symm X =
      (coefficientAtomicCornerCompression (A := A)) (bidualEnvelopingEquiv (A := A) F) := by
  rw [← hF]
  exact coefficientAtomicCornerEquiv_symm_apply_bidual F

/-- Equality of actual represented values gives the same actual compressed
preimage, not merely equal kernels or equal quotient classes. -/
theorem coefficientAtomicCornerCompression_eq_of_product_eq
    (F G : StrongDual ℂ (StrongDual ℂ A))
    (hFG : (coefficientProductBidualExtension (A := A)) F = (coefficientProductBidualExtension (A := A)) G) :
    (coefficientAtomicCornerCompression (A := A)) (bidualEnvelopingEquiv (A := A) F) =
      (coefficientAtomicCornerCompression (A := A)) (bidualEnvelopingEquiv (A := A) G) := by
  apply coefficientAtomicCornerToProduct_injective (A := A)
  have hf := (coefficientAtomicCornerToProduct_compression (A := A)
    (bidualEnvelopingEquiv (A := A) F)).trans (coefficientEnvelopingToProduct_bidual (A := A) F)
  have hg := (coefficientAtomicCornerToProduct_compression (A := A)
    (bidualEnvelopingEquiv (A := A) G)).trans (coefficientEnvelopingToProduct_bidual (A := A) G)
  exact hf.trans (hFG.trans hg.symm)

@[simp]
theorem coefficientAtomicCornerEquiv_unit :
    (coefficientAtomicCornerEquiv (A := A)) (coefficientAtomicCornerUnit (A := A)) =
      OperatorBoundedProduct.identity
        (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) :=
  coefficientEnvelopingToProduct_supportProjection (A := A)

/-- The original algebra inclusion, viewed in the same actual support corner. -/
def coefficientAtomicCornerInclusion : A →⋆ₙₐ[ℂ] coefficientAtomicCorner (A := A) :=
  (coefficientAtomicCornerEquiv (A := A)).symm.toNonUnitalStarAlgHom.comp (coefficientProductEmbedding (A := A))

/-- This is exactly the support compression of the original envelope
inclusion, with no replacement of the original element. -/
theorem coefficientAtomicCornerInclusion_apply (a : A) :
    (coefficientAtomicCornerInclusion (A := A)) a =
      (coefficientAtomicCornerCompression (A := A)) (envelopingInclusion (A := A) a) := by
  change (coefficientAtomicCornerEquiv (A := A)).symm ((coefficientProductEmbedding (A := A)) a) = _
  have hi := congrArg (coefficientAtomicCornerEquiv (A := A)).symm
    (coefficientProductBidualExtension_canonical a).symm
  have he := coefficientAtomicCornerEquiv_symm_apply_bidual (A := A)
    (NormedSpace.inclusionInDoubleDual ℂ A a)
  have hc := congrArg (coefficientAtomicCornerCompression (A := A))
    (bidualEnvelopingEquiv_canonical a)
  exact hi.trans (he.trans hc)

/-- The canonical inclusion diagram commutes on the actual original algebra. -/
@[simp]
theorem coefficientAtomicCornerEquiv_inclusion (a : A) :
    (coefficientAtomicCornerEquiv (A := A)) ((coefficientAtomicCornerInclusion (A := A)) a) =
      (coefficientProductEmbedding (A := A)) a :=
  (coefficientAtomicCornerEquiv (A := A)).apply_symm_apply _

theorem coefficientAtomicCornerInclusion_injective :
    Function.Injective (coefficientAtomicCornerInclusion (A := A)) :=
  (coefficientAtomicCornerEquiv (A := A)).symm.injective.comp
    coefficientProductEmbedding_injective

@[simp]
theorem norm_coefficientAtomicCornerInclusion (a : A) :
    ‖(coefficientAtomicCornerInclusion (A := A)) a‖ = ‖a‖ := by
  calc
    ‖(coefficientAtomicCornerInclusion (A := A)) a‖ =
        ‖(coefficientAtomicCornerEquiv (A := A)) ((coefficientAtomicCornerInclusion (A := A)) a)‖ :=
      (norm_coefficientAtomicCornerEquiv (A := A) ((coefficientAtomicCornerInclusion (A := A)) a)).symm
    _ = ‖(coefficientProductEmbedding (A := A)) a‖ :=
      congrArg norm (coefficientAtomicCornerEquiv_inclusion a)
    _ = ‖a‖ := norm_coefficientProductEmbedding a

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
