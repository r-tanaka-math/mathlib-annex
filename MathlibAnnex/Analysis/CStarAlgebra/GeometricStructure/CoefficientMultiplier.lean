/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.Representation
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.IdealizerAlgebra
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicEquiv

/-!
# Native multipliers in the actual atomic product

Every native double centralizer acts in every selected irreducible
representation. The bounded family is faithful, agrees with the original
algebra embedding, and has range exactly the existing two-sided image
idealizer. The inverse is the previously constructed `ofIdealizer`, with
both inverse equations proved for these actual maps.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open Set MathlibAnnex.RepresentedBidual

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

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- The full original-algebra image acts nondegenerately on every coordinate;
its right operator actions determine the actual bounded family. -/
theorem eq_of_forall_coefficientProductEmbedding_mul_eq
    {X Y : CoefficientOperatorProduct A}
    (h : ∀ a : A, (coefficientProductEmbedding (A := A)) a * X = (coefficientProductEmbedding (A := A)) a * Y) :
    X = Y := by
  apply lp.ext
  funext q
  apply (coefficientComponentRepresentation q).eq_of_forall_representation_mul_eq
    (isNondegenerate_of_isIrreducible _ (isIrreducible_coefficientComponentRepresentation q))
  intro a
  exact congrArg (fun Z : CoefficientOperatorProduct A => Z q) (h a)

variable [PartialOrder A] [StarOrderedRing A]

/-- The actual atomic image of a native double centralizer. -/
def coefficientMultiplierEmbedding :
    DoubleCentralizer ℂ A →⋆ₙₐ[ℂ] CoefficientOperatorProduct A :=
  OperatorBoundedProduct.ofRepresentations (A := DoubleCentralizer ℂ A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    fun q : CoefficientComponentIndex A =>
      (coefficientComponentRepresentation q).multiplierExtension
        (isNondegenerate_of_isIrreducible _ (isIrreducible_coefficientComponentRepresentation q))

@[simp]
theorem coefficientMultiplierEmbedding_apply
    (m : DoubleCentralizer ℂ A) (q : CoefficientComponentIndex A) :
    (coefficientMultiplierEmbedding (A := A)) m q =
      (coefficientComponentRepresentation q).multiplierExtension
        (isNondegenerate_of_isIrreducible _ (isIrreducible_coefficientComponentRepresentation q)) m :=
  rfl

/-- The represented family is the actual bidual coordinate extension at
`L**(1)`; it is not a second realization selected by a range theorem. -/
theorem coefficientMultiplierEmbedding_eq_bidualExtension (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierEmbedding (A := A)) m = (coefficientProductBidualExtension (A := A)) m.bidualValue := by
  apply lp.ext
  rfl

@[simp]
theorem coefficientMultiplierEmbedding_coeHom (a : A) :
    (coefficientMultiplierEmbedding (A := A)) (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a) =
      (coefficientProductEmbedding (A := A)) a := by
  apply lp.ext
  funext q
  exact (coefficientComponentRepresentation q).multiplierExtension_coeHom _ a

/-- The exact left multiplier value in the original algebra. -/
theorem coefficientMultiplierEmbedding_mul (m : DoubleCentralizer ℂ A) (a : A) :
    (coefficientMultiplierEmbedding (A := A)) m * (coefficientProductEmbedding (A := A)) a =
      (coefficientProductEmbedding (A := A)) (m.fst a) := by
  apply lp.ext
  funext q
  exact (coefficientComponentRepresentation q).multiplierExtensionValue_mul m a

/-- The exact right multiplier value in the original algebra. -/
theorem mul_coefficientMultiplierEmbedding (m : DoubleCentralizer ℂ A) (a : A) :
    (coefficientProductEmbedding (A := A)) a * (coefficientMultiplierEmbedding (A := A)) m =
      (coefficientProductEmbedding (A := A)) (m.snd a) := by
  apply lp.ext
  funext q
  exact (coefficientComponentRepresentation q).mul_multiplierExtensionValue m a

@[simp]
theorem coefficientMultiplierEmbedding_one :
    (coefficientMultiplierEmbedding (A := A)) (1 : DoubleCentralizer ℂ A) =
      OperatorBoundedProduct.identity
        (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) := by
  apply lp.ext
  funext q
  exact (coefficientComponentRepresentation q).multiplierExtension_one _

theorem coefficientMultiplierEmbedding_injective :
    Function.Injective (coefficientMultiplierEmbedding (A := A)) := by
  intro m n h
  apply DoubleCentralizer.ext ℂ A
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro a
    apply coefficientProductEmbedding_injective
    rw [← coefficientMultiplierEmbedding_mul, ← coefficientMultiplierEmbedding_mul, h]
  · apply ContinuousLinearMap.ext
    intro a
    apply coefficientProductEmbedding_injective
    rw [← mul_coefficientMultiplierEmbedding, ← mul_coefficientMultiplierEmbedding, h]

@[simp]
theorem norm_coefficientMultiplierEmbedding (m : DoubleCentralizer ℂ A) :
    ‖(coefficientMultiplierEmbedding (A := A)) m‖ = ‖m‖ :=
  NonUnitalStarAlgHom.norm_map (coefficientMultiplierEmbedding (A := A)) (coefficientMultiplierEmbedding_injective (A := A)) m

theorem isometry_coefficientMultiplierEmbedding :
    Isometry (coefficientMultiplierEmbedding (A := A)) :=
  NonUnitalStarAlgHom.isometry (coefficientMultiplierEmbedding (A := A)) (coefficientMultiplierEmbedding_injective (A := A))

/-- Every native multiplier idealizes the actual original image on both sides. -/
theorem coefficientMultiplierEmbedding_mem_rangeIdealizer (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierEmbedding (A := A)) m ∈
      (coefficientProductEmbedding (A := A)).rangeIdealizer :=
  ⟨fun a => ⟨m.fst a, (coefficientMultiplierEmbedding_mul m a).symm⟩,
    fun a => ⟨m.snd a, (mul_coefficientMultiplierEmbedding m a).symm⟩⟩

/-- The existing idealizer construction recovers this same multiplier. -/
@[simp]
theorem ofIdealizer_coefficientMultiplierEmbedding (m : DoubleCentralizer ℂ A) :
    DoubleCentralizer.ofIdealizer (coefficientProductEmbedding (A := A))
      (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) (coefficientProductEmbedding_injective (A := A)))
      ((coefficientMultiplierEmbedding (A := A)) m)
      (coefficientMultiplierEmbedding_mem_rangeIdealizer m) = m := by
  apply DoubleCentralizer.ofIdealizer_eq
  · intro a
    exact (coefficientMultiplierEmbedding_mul m a).symm
  · intro a
    exact (mul_coefficientMultiplierEmbedding m a).symm

/-- Every actual idealizer element is the represented value of its native
double centralizer. Nondegeneracy proves equality of the ambient values. -/
@[simp]
theorem coefficientMultiplierEmbedding_ofIdealizer
    (X : CoefficientOperatorProduct A)
    (hX : X ∈ (coefficientProductEmbedding (A := A)).rangeIdealizer) :
    (coefficientMultiplierEmbedding (A := A))
      (DoubleCentralizer.ofIdealizer (coefficientProductEmbedding (A := A))
        (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) (coefficientProductEmbedding_injective (A := A))) X hX) = X := by
  apply eq_of_forall_coefficientProductEmbedding_mul_eq
  intro a
  rw [mul_coefficientMultiplierEmbedding]
  exact DoubleCentralizer.map_ofIdealizer_snd (coefficientProductEmbedding (A := A))
    (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) (coefficientProductEmbedding_injective (A := A))) X hX a

/-- Exact range equality with the same, previously defined idealizer. -/
theorem range_coefficientMultiplierEmbedding :
    Set.range (coefficientMultiplierEmbedding (A := A)) =
      (coefficientProductEmbedding (A := A)).rangeIdealizer := by
  ext X
  constructor
  · rintro ⟨m, rfl⟩
    exact coefficientMultiplierEmbedding_mem_rangeIdealizer m
  · intro hX
    exact ⟨DoubleCentralizer.ofIdealizer (coefficientProductEmbedding (A := A))
      (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) (coefficientProductEmbedding_injective (A := A))) X hX,
      coefficientMultiplierEmbedding_ofIdealizer X hX⟩

theorem mem_range_coefficientMultiplierEmbedding_iff (X : CoefficientOperatorProduct A) :
    X ∈ Set.range (coefficientMultiplierEmbedding (A := A)) ↔
      (∀ a : A, ∃ b : A, (coefficientProductEmbedding (A := A)) b = X * (coefficientProductEmbedding (A := A)) a) ∧
      (∀ a : A, ∃ b : A, (coefficientProductEmbedding (A := A)) b = (coefficientProductEmbedding (A := A)) a * X) := by
  rw [range_coefficientMultiplierEmbedding]
  rfl

/-- Native multipliers, with their actual image restricted to the proved
image-idealizer algebra. -/
def coefficientMultiplierToIdealizer :
    DoubleCentralizer ℂ A →⋆ₙₐ[ℂ]
      (coefficientProductEmbedding (A := A)).rangeIdealizerSubalgebra where
  toFun m := ⟨(coefficientMultiplierEmbedding (A := A)) m,
    coefficientMultiplierEmbedding_mem_rangeIdealizer m⟩
  map_zero' := Subtype.ext ((coefficientMultiplierEmbedding (A := A)).map_zero')
  map_add' m n := Subtype.ext ((coefficientMultiplierEmbedding (A := A)).map_add' m n)
  map_mul' m n := Subtype.ext ((coefficientMultiplierEmbedding (A := A)).map_mul' m n)
  map_smul' c m := Subtype.ext ((coefficientMultiplierEmbedding (A := A)).map_smul' c m)
  map_star' m := Subtype.ext ((coefficientMultiplierEmbedding (A := A)).map_star' m)

theorem coefficientMultiplierToIdealizer_injective :
    Function.Injective (coefficientMultiplierToIdealizer (A := A)) := by
  intro m n h
  apply coefficientMultiplierEmbedding_injective
  exact congrArg Subtype.val h

theorem coefficientMultiplierToIdealizer_surjective :
    Function.Surjective (coefficientMultiplierToIdealizer (A := A)) := by
  intro X
  refine ⟨DoubleCentralizer.ofIdealizer (coefficientProductEmbedding (A := A))
    (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) (coefficientProductEmbedding_injective (A := A))) X.val X.property, ?_⟩
  exact Subtype.ext (coefficientMultiplierEmbedding_ofIdealizer X.val X.property)

/-- The actual star-algebra equivalence with the same idealizer carrier. -/
def coefficientMultiplierEquivIdealizer :
    DoubleCentralizer ℂ A ≃⋆ₐ[ℂ]
      (coefficientProductEmbedding (A := A)).rangeIdealizerSubalgebra :=
  StarAlgEquiv.ofBijective (coefficientMultiplierToIdealizer (A := A))
    ⟨coefficientMultiplierToIdealizer_injective, coefficientMultiplierToIdealizer_surjective⟩

@[simp]
theorem coefficientMultiplierEquivIdealizer_apply (m : DoubleCentralizer ℂ A) :
    ((coefficientMultiplierEquivIdealizer (A := A)) m : CoefficientOperatorProduct A) =
      (coefficientMultiplierEmbedding (A := A)) m := rfl

set_option maxHeartbeats 7000000 in
/-- The inverse has the original, literal `ofIdealizer` value. -/
theorem coefficientMultiplierEquivIdealizer_symm_apply
    (X : (coefficientProductEmbedding (A := A)).rangeIdealizerSubalgebra) :
    (coefficientMultiplierEquivIdealizer (A := A)).symm X =
      DoubleCentralizer.ofIdealizer (coefficientProductEmbedding (A := A))
        (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) (coefficientProductEmbedding_injective (A := A))) X.val X.property := by
  have he := (coefficientMultiplierEquivIdealizer (A := A)).apply_symm_apply X
  have hl := congrArg
    (fun Z : (coefficientProductEmbedding (A := A)).rangeIdealizerSubalgebra => Z.val) he
  have hr := coefficientMultiplierEmbedding_ofIdealizer (A := A) X.val X.property
  have h := hl.trans hr.symm
  exact (coefficientMultiplierEmbedding_injective (A := A)) h

/-- The same forward and inverse, with the inherited actual norm. -/
def coefficientMultiplierLinearIsometryEquivIdealizer :
    DoubleCentralizer ℂ A ≃ₗᵢ[ℂ]
      (coefficientProductEmbedding (A := A)).rangeIdealizerSubalgebra where
  toFun := (coefficientMultiplierEquivIdealizer (A := A))
  invFun := (coefficientMultiplierEquivIdealizer (A := A)).symm
  left_inv := (coefficientMultiplierEquivIdealizer (A := A)).symm_apply_apply
  right_inv := (coefficientMultiplierEquivIdealizer (A := A)).apply_symm_apply
  map_add' := (coefficientMultiplierEquivIdealizer (A := A)).map_add'
  map_smul' := (coefficientMultiplierEquivIdealizer (A := A)).map_smul'
  norm_map' := norm_coefficientMultiplierEmbedding

theorem coefficientMultiplierEquivIdealizer_left_inverse (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierEquivIdealizer (A := A)).symm ((coefficientMultiplierEquivIdealizer (A := A)) m) = m :=
  (coefficientMultiplierEquivIdealizer (A := A)).symm_apply_apply m

theorem coefficientMultiplierEquivIdealizer_right_inverse
    (X : (coefficientProductEmbedding (A := A)).rangeIdealizerSubalgebra) :
    (coefficientMultiplierEquivIdealizer (A := A)) ((coefficientMultiplierEquivIdealizer (A := A)).symm X) = X :=
  (coefficientMultiplierEquivIdealizer (A := A)).apply_symm_apply X

/-- The multiplier value in the same supported envelope corner. -/
def coefficientMultiplierCornerEmbedding :
    DoubleCentralizer ℂ A →⋆ₙₐ[ℂ] coefficientAtomicCorner (A := A) :=
  (coefficientAtomicCornerEquiv (A := A)).symm.toNonUnitalStarAlgHom.comp (coefficientMultiplierEmbedding (A := A))

@[simp]
theorem coefficientAtomicCornerEquiv_multiplier (m : DoubleCentralizer ℂ A) :
    (coefficientAtomicCornerEquiv (A := A)) ((coefficientMultiplierCornerEmbedding (A := A)) m) =
      (coefficientMultiplierEmbedding (A := A)) m := (coefficientAtomicCornerEquiv (A := A)).apply_symm_apply _

theorem coefficientMultiplierCornerEmbedding_eq_compression (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierCornerEmbedding (A := A)) m =
      (coefficientAtomicCornerCompression (A := A)) (bidualEnvelopingEquiv (A := A) m.bidualValue) := by
  change (coefficientAtomicCornerEquiv (A := A)).symm ((coefficientMultiplierEmbedding (A := A)) m) = _
  have h := congrArg (coefficientAtomicCornerEquiv (A := A)).symm
    (coefficientMultiplierEmbedding_eq_bidualExtension (A := A) m)
  exact h.trans (coefficientAtomicCornerEquiv_symm_apply_bidual (A := A) m.bidualValue)

@[simp]
theorem coefficientMultiplierCornerEmbedding_coeHom (a : A) :
    (coefficientMultiplierCornerEmbedding (A := A)) (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a) =
      (coefficientAtomicCornerInclusion (A := A)) a := by
  change (coefficientAtomicCornerEquiv (A := A)).symm
    ((coefficientMultiplierEmbedding (A := A)) (DoubleCentralizer.coeHom a)) =
      (coefficientAtomicCornerEquiv (A := A)).symm ((coefficientProductEmbedding (A := A)) a)
  exact congrArg (coefficientAtomicCornerEquiv (A := A)).symm
    (coefficientMultiplierEmbedding_coeHom (A := A) a)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
