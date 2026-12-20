/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.AtomicCommutant
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductDiagonal
import MathlibAnnex.Analysis.VonNeumannAlgebra.Generated

/-!
# Bounded diagonal families in an atomic generated algebra

For an arbitrary family of pairwise inequivalent irreducible representations,
the actual atomic commutant is scalar on each coordinate. Every uniformly
bounded operator family therefore belongs to the double commutant. The proof
uses the actual dependent Hilbert sum and its arbitrary-index summation law.
No finite-dimensional, separable, or countable-index premise is imposed.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal lp
open MathlibAnnex.Analysis.InnerProductSpace

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v w
variable {A : Type u} [CStarAlgebra A]
variable {I : Type v} {H : I → Type w}
variable [DecidableEq I]
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- The bounded-product diagonal acts on the same actual coordinate copies. -/
theorem OperatorBoundedProduct.diagonalRepresentation_coordinateEmbedding
    (X : OperatorBoundedProduct H) (i : I) (xi : H i) :
    OperatorBoundedProduct.diagonalRepresentation X (coordinateEmbedding i xi) =
      coordinateEmbedding i (X i xi) := by
  classical
  apply lp.ext
  funext j
  by_cases hji : j = i
  · subst j
    simp [OperatorBoundedProduct.diagonalRepresentation_apply,
      coordinateEmbedding_apply, lp.coeFn_single]
  · simp [OperatorBoundedProduct.diagonalRepresentation_apply,
      coordinateEmbedding_apply, lp.coeFn_single, hji, Ne.symm hji]

private theorem eq_of_apply_coordinateEmbedding_eq
    (S T : HilbertSum H →L[ℂ] HilbertSum H)
    (h : ∀ (i : I) (xi : H i), S (coordinateEmbedding i xi) = T (coordinateEmbedding i xi)) :
    S = T := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : HasSum (fun i => coordinateEmbedding i (x i)) x := by
    simpa only [coordinateEmbedding_apply] using
      (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x)
  have hS : HasSum (fun i => S (coordinateEmbedding i (x i))) (S x) := hx.mapL S
  have hT : HasSum (fun i => T (coordinateEmbedding i (x i))) (T x) := hx.mapL T
  have hS' : HasSum (fun i => T (coordinateEmbedding i (x i))) (S x) :=
    hS.congr_fun fun i => (h i (x i)).symm
  exact hS'.unique hT

variable [∀ i, Nontrivial (H i)]

/-- The same actual atomic commutant operator is scalar on every coordinate.
The scalar may depend on the coordinate. -/
theorem exists_scalar_coordinateEmbedding_of_atomic_inCommutant
    (pi : ∀ i, Representation A (H i))
    (hirr : ∀ i, StarAlgHom.IsIrreducible (pi i))
    (hno : ∀ ⦃i j : I⦄, i ≠ j → ∀ U : H i ≃ₗᵢ[ℂ] H j,
      ¬ StarAlgHom.Intertwines (pi i) (pi j) (U : H i →L[ℂ] H j))
    (T : HilbertSum H →L[ℂ] HilbertSum H)
    (hT : StarAlgHom.InCommutant (atomicRepresentation pi) T) :
    ∃ z : I → ℂ, ∀ (i : I) (xi : H i),
      T (coordinateEmbedding i xi) = coordinateEmbedding i (z i • xi) := by
  have hdiag (i : I) : ∃ z : ℂ,
      atomicBlock T i i = algebraMap ℂ (H i →L[ℂ] H i) z := by
    apply StarAlgHom.eq_algebraMap_of_irreducible (pi i) (hirr i)
    intro a
    exact intertwines_atomicBlock_of_inCommutant pi T hT i i a
  choose z hz using hdiag
  have hoff {i j : I} (hij : i ≠ j) : atomicBlock T i j = 0 :=
    (intertwines_atomicBlock_of_inCommutant pi T hT i j).eq_zero_of_no_unitary
      (hirr i) (hirr j) (hno hij)
  refine ⟨z, ?_⟩
  intro i xi
  apply lp.ext
  funext j
  by_cases hji : j = i
  · subst j
    have h := congrArg (fun R : H i →L[ℂ] H i => R xi) (hz i)
    simpa [atomicBlock, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.algebraMap_apply] using h
  · have h := congrArg (fun R : H i →L[ℂ] H j => R xi) (hoff (Ne.symm hji))
    simpa [atomicBlock, ContinuousLinearMap.comp_apply,
      coordinateEmbedding_apply, hji] using h

/-- Every bounded diagonal family commutes with every operator in the
atomic commutant, by the same actual coordinatewise scalar action. -/
theorem commute_diagonalRepresentation_of_atomic_inCommutant
    (pi : ∀ i, Representation A (H i))
    (hirr : ∀ i, StarAlgHom.IsIrreducible (pi i))
    (hno : ∀ ⦃i j : I⦄, i ≠ j → ∀ U : H i ≃ₗᵢ[ℂ] H j,
      ¬ StarAlgHom.Intertwines (pi i) (pi j) (U : H i →L[ℂ] H j))
    (T : HilbertSum H →L[ℂ] HilbertSum H)
    (hT : StarAlgHom.InCommutant (atomicRepresentation pi) T)
    (X : OperatorBoundedProduct H) :
    Commute T (OperatorBoundedProduct.diagonalRepresentation X) := by
  obtain ⟨z, hz⟩ := exists_scalar_coordinateEmbedding_of_atomic_inCommutant pi hirr hno T hT
  change T * OperatorBoundedProduct.diagonalRepresentation X =
    OperatorBoundedProduct.diagonalRepresentation X * T
  apply eq_of_apply_coordinateEmbedding_eq
  intro i xi
  change T (OperatorBoundedProduct.diagonalRepresentation X (coordinateEmbedding i xi)) =
    OperatorBoundedProduct.diagonalRepresentation X (T (coordinateEmbedding i xi))
  simp only [OperatorBoundedProduct.diagonalRepresentation_coordinateEmbedding, hz, map_smul]

/-- Every actual bounded operator family is in the algebra generated by
the given inequivalent irreducible atomic family. -/
theorem diagonalRepresentation_mem_generated_atomicRepresentation
    (pi : ∀ i, Representation A (H i))
    (hirr : ∀ i, StarAlgHom.IsIrreducible (pi i))
    (hno : ∀ ⦃i j : I⦄, i ≠ j → ∀ U : H i ≃ₗᵢ[ℂ] H j,
      ¬ StarAlgHom.Intertwines (pi i) (pi j) (U : H i →L[ℂ] H j))
    (X : OperatorBoundedProduct H) :
    OperatorBoundedProduct.diagonalRepresentation X ∈
      VonNeumannAlgebra.generated (atomicRepresentation pi).range := by
  rw [VonNeumannAlgebra.mem_generated_iff]
  intro T hT
  have hcomm : StarAlgHom.InCommutant (atomicRepresentation pi) T := by
    intro a
    change T * atomicRepresentation pi a = atomicRepresentation pi a * T
    exact (hT (atomicRepresentation pi a) ⟨a, rfl⟩).symm
  exact (commute_diagonalRepresentation_of_atomic_inCommutant pi hirr hno T hcomm X).eq

end MathlibAnnex.Analysis.CStarAlgebra
