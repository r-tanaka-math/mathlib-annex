/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicRange
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.Representation.FiniteOperatorProduct
import MathlibAnnex.Analysis.Normed.Module.FiniteDoubleDual

/-!
# The actual finite full-operator product of a nonunital C*-algebra

For finite-dimensional `A`, the literal canonical map into its Banach bidual
is onto. The established full atomic-range theorem therefore applies already
to `A`, not only to its bidual. Finite-dimensionality of that actual bounded
product forces finitely many coefficient classes and finite nonzero Hilbert
fibers. Chosen orthonormal coordinates give one common finite operator model
for all subsequent closure and lifting transports.

The public input is a nonzero `NonUnitalCStarAlgebra`; no unital or order
instance is required of a caller. Multiplication, star, complex scalars,
norm and the actual inverse belong to the same constructed equivalence.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped ENNReal

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [FiniteDimensional ℂ A]

/-- The actual algebra image already is the entire atomic bounded product. -/
theorem coefficientProductEmbedding_surjective_of_finiteDimensional :
    Function.Surjective (coefficientProductEmbedding (A := A)) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro X
  obtain ⟨F, hF⟩ := coefficientProductBidualExtension_surjective (A := A) X
  obtain ⟨a, rfl⟩ :=
    NormedSpace.inclusionInDoubleDual_surjective_of_finiteDimensional (𝕜 := ℂ) (E := A) F
  exact ⟨a, (coefficientProductBidualExtension_canonical a).symm.trans hF⟩

def finiteCoefficientProductStarAlgEquiv : A ≃⋆ₐ[ℂ] CoefficientOperatorProduct A :=
  StarAlgEquiv.ofBijective (coefficientProductEmbedding (A := A))
    ⟨coefficientProductEmbedding_injective,
      coefficientProductEmbedding_surjective_of_finiteDimensional⟩

@[simp] theorem finiteCoefficientProductStarAlgEquiv_apply (a : A) :
    (finiteCoefficientProductStarAlgEquiv (A := A)) a = (coefficientProductEmbedding (A := A)) a := rfl

@[simp] theorem finiteCoefficientProductStarAlgEquiv_symm_apply_apply (a : A) :
    (finiteCoefficientProductStarAlgEquiv (A := A)).symm ((coefficientProductEmbedding (A := A)) a) = a :=
  (finiteCoefficientProductStarAlgEquiv (A := A)).symm_apply_apply a

instance finiteDimensional_coefficientOperatorProduct :
    FiniteDimensional ℂ (CoefficientOperatorProduct A) :=
  FiniteDimensional.of_surjective
    ({ toFun := coefficientProductEmbedding (A := A)
       map_add' := (coefficientProductEmbedding (A := A)).map_add'
       map_smul' := (coefficientProductEmbedding (A := A)).map_smul' } :
      A →ₗ[ℂ] CoefficientOperatorProduct A)
    coefficientProductEmbedding_surjective_of_finiteDimensional

theorem nontrivial_coefficientComponentHilbert (q : CoefficientComponentIndex A) :
    Nontrivial (CoefficientComponentHilbert q) :=
  nontrivial_of_isNonzero (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q).1

instance finite_coefficientComponentIndex : Finite (CoefficientComponentIndex A) := by
  letI : ∀ q : CoefficientComponentIndex A, Nontrivial (CoefficientComponentHilbert q) :=
    nontrivial_coefficientComponentHilbert
  exact OperatorBoundedProduct.finite_index_of_finiteDimensional
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)

instance finiteDimensional_coefficientComponentHilbert (q : CoefficientComponentIndex A) :
    FiniteDimensional ℂ (CoefficientComponentHilbert q) := by
  letI : ∀ q : CoefficientComponentIndex A, Nontrivial (CoefficientComponentHilbert q) :=
    nontrivial_coefficientComponentHilbert
  exact OperatorBoundedProduct.finiteDimensional_hilbert_of_finiteDimensional
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) q

theorem nonempty_coefficientComponentIndex : Nonempty (CoefficientComponentIndex A) := by
  by_contra hn
  haveI : IsEmpty (CoefficientComponentIndex A) := not_nonempty_iff.mp hn
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  apply ha
  apply eq_zero_of_coefficientComponentRepresentation_eq_zero
  intro q
  exact isEmptyElim q

variable (A)

/-- A small finite index of the actual coefficient classes. -/
abbrev FiniteCStarIndex := Fin (Nat.card (CoefficientComponentIndex A))

def finiteCStarComponentEquiv : FiniteCStarIndex A ≃ CoefficientComponentIndex A := by
  classical
  letI : Fintype (CoefficientComponentIndex A) := Fintype.ofFinite _
  exact (Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])).symm

instance nonempty_finiteCStarIndex : Nonempty (FiniteCStarIndex A) :=
  (nonempty_coefficientComponentIndex (A := A)).map (finiteCStarComponentEquiv A).symm

/-- The sizes are the dimensions of the actual selected irreducible spaces. -/
def finiteCStarSize (i : FiniteCStarIndex A) : ℕ :=
  Module.finrank ℂ (CoefficientComponentHilbert (finiteCStarComponentEquiv A i))

theorem finiteCStarSize_pos (i : FiniteCStarIndex A) : 0 < finiteCStarSize A i := by
  letI := nontrivial_coefficientComponentHilbert (finiteCStarComponentEquiv A i)
  exact (Module.finrank_pos_iff_of_free ℂ _).2 inferInstance

instance finiteCStarSize_neZero (i : FiniteCStarIndex A) : NeZero (finiteCStarSize A i) :=
  ⟨Nat.ne_of_gt (finiteCStarSize_pos A i)⟩

/-- The same chosen orthonormal coordinate map used in the algebra model. -/
def finiteCStarHilbertEquiv (i : FiniteCStarIndex A) :
    CoefficientComponentHilbert (finiteCStarComponentEquiv A i) ≃ₗᵢ[ℂ]
      FiniteOperator.Hilbert (finiteCStarSize A i) :=
  (stdOrthonormalBasis ℂ _).repr

/-- Reindex the whole actual product and conjugate every coordinate by the
same chosen Hilbert equivalence. -/
def finiteCStarProductCoordinateEquiv :
    CoefficientOperatorProduct A ≃⋆ₐ[ℂ]
      FiniteOperator.ProductAlgebra (finiteCStarSize A) := by
  classical
  letI : Fintype (CoefficientComponentIndex A) := Fintype.ofFinite _
  letI : ∀ q : CoefficientComponentIndex A, Nontrivial (CoefficientComponentHilbert q) :=
    nontrivial_coefficientComponentHilbert
  let e := finiteCStarComponentEquiv A
  let P := fun q : CoefficientComponentIndex A =>
    CoefficientComponentHilbert q →L[ℂ] CoefficientComponentHilbert q
  let E : (∀ q, P q) ≃⋆ₐ[ℂ]
      FiniteOperator.ProductAlgebra (finiteCStarSize A) :=
    { toEquiv := (Equiv.piCongrLeft P e).symm.trans
        (Equiv.piCongrRight fun i => (finiteCStarHilbertEquiv A i).conjStarAlgEquiv.toEquiv)
      map_add' := fun X Y => funext fun i => map_add (finiteCStarHilbertEquiv A i).conjStarAlgEquiv (X (e i)) (Y (e i))
      map_mul' := fun X Y => funext fun i => map_mul (finiteCStarHilbertEquiv A i).conjStarAlgEquiv (X (e i)) (Y (e i))
      map_smul' := fun c X => funext fun i => map_smul (finiteCStarHilbertEquiv A i).conjStarAlgEquiv c (X (e i))
      map_star' := fun X => funext fun i => map_star (finiteCStarHilbertEquiv A i).conjStarAlgEquiv (X (e i)) }
  exact (OperatorBoundedProduct.finitePiStarAlgEquiv
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)).trans E

@[simp] theorem finiteCStarProductCoordinateEquiv_apply
    (X : CoefficientOperatorProduct A) (i : FiniteCStarIndex A) :
    finiteCStarProductCoordinateEquiv A X i =
      (finiteCStarHilbertEquiv A i).conjStarAlgEquiv
        (X (finiteCStarComponentEquiv A i)) := rfl

/-- One actual full-operator model for a nonzero finite-dimensional nonunital
C*-algebra. No decomposition is supplied by the caller. -/
def finiteCStarModel : A ≃⋆ₐ[ℂ] FiniteOperator.ProductAlgebra (finiteCStarSize A) :=
  (finiteCoefficientProductStarAlgEquiv (A := A)).trans
    (finiteCStarProductCoordinateEquiv A)

@[simp] theorem finiteCStarModel_apply (a : A) (i : FiniteCStarIndex A) :
    finiteCStarModel A a i = (finiteCStarHilbertEquiv A i).conjStarAlgEquiv
      (coefficientComponentRepresentation (finiteCStarComponentEquiv A i) a) := rfl

@[simp] theorem finiteCStarModel_symm_apply_apply (a : A) :
    (finiteCStarModel A).symm (finiteCStarModel A a) = a :=
  (finiteCStarModel A).symm_apply_apply a

@[simp] theorem finiteCStarModel_apply_symm_apply
    (X : FiniteOperator.ProductAlgebra (finiteCStarSize A)) :
    finiteCStarModel A ((finiteCStarModel A).symm X) = X :=
  (finiteCStarModel A).apply_symm_apply X

theorem finiteCStarModel_surjective : Function.Surjective (finiteCStarModel A) :=
  (finiteCStarModel A).surjective

@[simp] theorem norm_finiteCStarModel (a : A) : ‖finiteCStarModel A a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (finiteCStarModel A) a

@[simp] theorem norm_finiteCStarModel_symm
    (X : FiniteOperator.ProductAlgebra (finiteCStarSize A)) :
    ‖(finiteCStarModel A).symm X‖ = ‖X‖ :=
  StarAlgEquiv.norm_map (finiteCStarModel A).symm X

theorem exists_finite_operator_product_starAlgEquiv :
    ∃ (r : ℕ) (hr : 0 < r) (n : Fin r → ℕ),
      (∀ i, 0 < n i) ∧ Nonempty (A ≃⋆ₐ[ℂ] FiniteOperator.ProductAlgebra n) := by
  refine ⟨Nat.card (CoefficientComponentIndex A), ?_, finiteCStarSize A,
    finiteCStarSize_pos A, ⟨finiteCStarModel A⟩⟩
  haveI := nonempty_finiteCStarIndex A
  exact Fin.pos_iff_nonempty.mpr inferInstance

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
