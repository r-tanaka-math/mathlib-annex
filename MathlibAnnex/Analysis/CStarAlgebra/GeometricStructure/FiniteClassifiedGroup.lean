/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteSizeWreath
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteParityCosets

/-!
# Scalar symmetric factors and noncommutative projective-unitary wreath factors

This is the full finite simultaneous-closure automorphism group. The
noncommutative factor of matrix size n is the natural permutation wreath
product of PU(n)² semidirect C₂² with the actual set of components of that
size. The scalar factor is the symmetric group on the actual scalar
components. No equality of distinct matrix sizes is assumed.

The final endpoint starts with the original finite nonunital C⋆-algebra
and its actual arbitrary automorphism. Its inverse is the inverse of the
same group equivalence; no supplied decomposition or supplied local data
occurs in the theorem type.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter Projectivization

/-- The classified factor of one size. Size0 is an auxiliary totalization
which never occurs in `MatrixSizeSupport` of a positive-size model. -/
def MatrixSizeClassifiedBlock (I : Type u) : ℕ → Type u
  | 0 => Equiv.Perm I
  | 1 => Equiv.Perm I
  | k + 2 => PermutationWreathProduct
      ((ProjectiveUnitaryGroup (Hilbert (k + 2)) × ProjectiveUnitaryGroup (Hilbert (k + 2)))
        ⋊[localProjectiveUnitarySignatureAction (k + 2)] LocalOperatorSignature) I

instance matrixSizeClassifiedBlock_group (I : Type u) (k : ℕ) :
    Group (MatrixSizeClassifiedBlock I k) := by
  cases k with
  | zero => exact inferInstanceAs (Group (Equiv.Perm I))
  | succ k =>
    cases k with
    | zero => exact inferInstanceAs (Group (Equiv.Perm I))
    | succ k => exact inferInstanceAs (Group (PermutationWreathProduct
        ((ProjectiveUnitaryGroup (Hilbert (k + 2)) × ProjectiveUnitaryGroup (Hilbert (k + 2)))
          ⋊[localProjectiveUnitarySignatureAction (k + 2)] LocalOperatorSignature) I))

variable {ι : Type u} (n : ι → ℕ) [∀ a, NeZero (n a)]

abbrev MatrixSizeClassifiedGroup :=
  ∀ k : MatrixSizeSupport n, MatrixSizeClassifiedBlock (MatrixSizeFiber n k) k.val

/-- Replace the actual local group by its proved PU² semidirect model,
and remove the trivial local group exactly in the scalar fiber. -/
def matrixSizeClassifiedBlockEquiv (k : MatrixSizeSupport n) :
    PermutationWreathProduct (LocalOperatorActionGroup (Hilbert k.val)) (MatrixSizeFiber n k) ≃*
      MatrixSizeClassifiedBlock (MatrixSizeFiber n k) k.val := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    apply False.elim
    obtain ⟨a, ha⟩ := hk
    exact (NeZero.ne (n a)) ha
  | succ k =>
    cases k with
    | zero =>
      letI : Subsingleton (ℙ ℂ (Hilbert 1)) := subsingleton_ray_Hilbert_one
      letI : Subsingleton (LocalOperatorActionGroup (Hilbert 1)) :=
        ⟨fun g h => Subtype.ext (Equiv.ext fun p => Subsingleton.elim _ _)⟩
      exact PermutationWreathProduct.rightMulEquiv
    | succ k =>
      exact (PermutationWreathProduct.congr
        (localProjectiveUnitarySemidirectProductEquiv (k + 2) (by omega))).symm

/-- The size-wise product of the actual factor isomorphisms. -/
def matrixSizeClassifiedEquiv : MatrixSizeWreathGroup n ≃* MatrixSizeClassifiedGroup n where
  toFun q k := matrixSizeClassifiedBlockEquiv n k (q k)
  invFun q k := (matrixSizeClassifiedBlockEquiv n k).symm (q k)
  left_inv q := by
    funext k
    exact (matrixSizeClassifiedBlockEquiv n k).symm_apply_apply (q k)
  right_inv q := by
    funext k
    exact (matrixSizeClassifiedBlockEquiv n k).apply_symm_apply (q k)
  map_mul' q r := by
    funext k
    exact (matrixSizeClassifiedBlockEquiv n k).map_mul (q k) (r k)

variable [Fintype ι] [Nonempty ι]

/-- The full actual finite-product group: scalar symmetric factor and one
PU² semidirect C₂² wreath factor for each actual noncommutative size. -/
def finiteProductClassifiedGroupEquiv :
    ClosureAutomorphism (ProductAlgebra n) ≃* MatrixSizeClassifiedGroup n :=
  (finiteProductSizeWreathEquiv n).symm.trans (matrixSizeClassifiedEquiv n)

@[simp] theorem finiteProductClassifiedGroupEquiv_inv
    (h : ClosureAutomorphism (ProductAlgebra n)) :
    finiteProductClassifiedGroupEquiv n h⁻¹ = (finiteProductClassifiedGroupEquiv n h)⁻¹ :=
  map_inv (finiteProductClassifiedGroupEquiv n) h

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A]

/-- Original-h finite group classification, on the original nonunital
algebra, using the proved finite C⋆ model and its same inverse. -/
def finiteClosureAutomorphismClassifiedEquiv :
    ClosureAutomorphism A ≃* FiniteOperator.MatrixSizeClassifiedGroup (finiteCStarSize A) :=
  (finiteCStarClosureAutomorphismEquiv A).trans
    (FiniteOperator.finiteProductClassifiedGroupEquiv (finiteCStarSize A))

@[simp] theorem finiteClosureAutomorphismClassifiedEquiv_inv
    (h : ClosureAutomorphism A) :
    finiteClosureAutomorphismClassifiedEquiv A h⁻¹ =
      (finiteClosureAutomorphismClassifiedEquiv A h)⁻¹ :=
  map_inv (finiteClosureAutomorphismClassifiedEquiv A) h

@[simp] theorem finiteClosureAutomorphismClassifiedEquiv_symm_apply_apply
    (h : ClosureAutomorphism A) :
    (finiteClosureAutomorphismClassifiedEquiv A).symm
      (finiteClosureAutomorphismClassifiedEquiv A h) = h :=
  (finiteClosureAutomorphismClassifiedEquiv A).symm_apply_apply h

/-- The image of the actual arbitrary-BJ-liftable subgroup under the same
classification map. It need not be normal. -/
def classifiedBirkhoffJamesLiftableSubgroup :
    Subgroup (FiniteOperator.MatrixSizeClassifiedGroup (finiteCStarSize A)) :=
  (birkhoffJamesLiftableSubgroup A).map
    (finiteClosureAutomorphismClassifiedEquiv A).toMonoidHom

theorem mem_classifiedBirkhoffJamesLiftableSubgroup_iff
    (h : ClosureAutomorphism A) :
    finiteClosureAutomorphismClassifiedEquiv A h ∈ classifiedBirkhoffJamesLiftableSubgroup A ↔
      ∀ a b : {a : FiniteCStarIndex A // 2 ≤ finiteCStarSize A a},
        finiteComponentParity h.val h.property a = finiteComponentParity h.val h.property b := by
  constructor
  · rintro ⟨g, hg, hgh⟩
    have heq : g = h := (finiteClosureAutomorphismClassifiedEquiv A).injective hgh
    subst g
    exact (mem_birkhoffJamesLiftableSubgroup_iff_finiteComponentParity_constant A h).1 hg
  · intro hp
    exact ⟨h, (mem_birkhoffJamesLiftableSubgroup_iff_finiteComponentParity_constant A h).2 hp, rfl⟩

/-- The same classified subgroup has the original exact coset index.
The formula includes the zero-noncommutative case as index1. -/
theorem index_classifiedBirkhoffJamesLiftableSubgroup :
    (classifiedBirkhoffJamesLiftableSubgroup A).index =
      2 ^ (Fintype.card (FiniteOperator.NoncommutativeBlock (finiteCStarSize A)) - 1) := by
  exact (Subgroup.index_map_equiv (H := birkhoffJamesLiftableSubgroup A)
    (e := finiteClosureAutomorphismClassifiedEquiv A)).trans
      (index_birkhoffJamesLiftableSubgroup_of_finiteDimensional A)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
