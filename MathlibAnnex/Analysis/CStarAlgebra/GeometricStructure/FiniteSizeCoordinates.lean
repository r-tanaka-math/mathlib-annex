/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.HomogeneousFiniteGroup

/-! # Literal matrix-size fibers of finite coefficient coordinates -/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

/-- Only sizes actually occurring in the specified finite model. -/
abbrev MatrixSizeSupport {ι : Type u} (n : ι → ℕ) := Set.range n

abbrev MatrixSizeFiber {ι : Type u} (n : ι → ℕ) (k : MatrixSizeSupport n) :=
  {a : ι // n a = k.val}

def rayPairCast {n m : ℕ} (h : n = m) : RayPair n ≃ RayPair m := by
  cases h
  exact Equiv.refl _

@[simp] theorem rayPairCast_rfl (n : ℕ) : rayPairCast (rfl : n = n) = Equiv.refl _ := rfl

@[simp] theorem rayPairCast_symm {n m : ℕ} (h : n = m) :
    rayPairCast h.symm = (rayPairCast h).symm := by cases h; rfl

def castImplementation {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (d : LocalOperatorImplementation (Hilbert n) (Hilbert m)) :
    LocalOperatorImplementation (Hilbert n') (Hilbert m') := by
  cases hn
  cases hm
  exact d

/-- Both casts are the literal dependent type transport. -/
theorem rayAction_castImplementation {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (d : LocalOperatorImplementation (Hilbert n) (Hilbert m)) (p : RayPair n') :
    (castImplementation hn hm d).rayAction p =
      rayPairCast hm (d.rayAction ((rayPairCast hn).symm p)) := by
  cases hn
  cases hm
  rfl

variable {ι : Type u} (n : ι → ℕ)

instance matrixSizeSupport_neZero [∀ a, NeZero (n a)] (k : MatrixSizeSupport n) :
    NeZero k.val := by
  obtain ⟨a, ha⟩ := k.property
  exact ⟨by rw [← ha]; exact NeZero.ne (n a)⟩

theorem matrixSizeFiber_nonempty (k : MatrixSizeSupport n) : Nonempty (MatrixSizeFiber n k) := by
  obtain ⟨a, ha⟩ := k.property
  exact ⟨⟨a, ha⟩⟩

/-- Reindex the actual components by their actual size and their position
within that fiber. No cardinality or arbitrary enumeration is used. -/
def matrixSizeIndexEquiv : ι ≃ Σ k : MatrixSizeSupport n, MatrixSizeFiber n k where
  toFun a := ⟨⟨n a, ⟨a, rfl⟩⟩, ⟨a, rfl⟩⟩
  invFun p := p.2.val
  left_inv a := rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨a, ha⟩⟩
    cases ha
    rfl

abbrev MatrixSizeCoordinate :=
  Σ k : MatrixSizeSupport n, MatrixSizeFiber n k × RayPair k.val

/-- The same reindexing on coefficient coordinates; only the necessary
dimension equality is transported. -/
def matrixSizeCoordinateEquiv : ProductCoordinate n ≃ MatrixSizeCoordinate n where
  toFun p := ⟨⟨n p.1, ⟨p.1, rfl⟩⟩, ⟨p.1, rfl⟩, p.2⟩
  invFun p := ⟨p.2.1.val, rayPairCast p.2.1.property.symm p.2.2⟩
  left_inv p := by rcases p with ⟨a, p⟩; rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨a, ha⟩, p⟩
    cases ha
    rfl

/-- Restrict the same component permutation to one actual size fiber. -/
def matrixSizeBlockEquiv (s : Equiv.Perm ι) (hs : ∀ a, n (s a) = n a)
    (k : MatrixSizeSupport n) : Equiv.Perm (MatrixSizeFiber n k) where
  toFun a := ⟨s a.val, (hs a.val).trans a.property⟩
  invFun a := ⟨s.symm a.val, by
    rw [← hs (s.symm a.val), s.apply_symm_apply]
    exact a.property⟩
  left_inv a := Subtype.ext (s.symm_apply_apply a.val)
  right_inv a := Subtype.ext (s.apply_symm_apply a.val)

@[simp] theorem matrixSizeBlockEquiv_apply_val
    (s : Equiv.Perm ι) (hs : ∀ a, n (s a) = n a)
    (k : MatrixSizeSupport n) (a : MatrixSizeFiber n k) :
    (matrixSizeBlockEquiv n s hs k a).val = s a.val := rfl

@[simp] theorem matrixSizeBlockEquiv_symm_apply_val
    (s : Equiv.Perm ι) (hs : ∀ a, n (s a) = n a)
    (k : MatrixSizeSupport n) (a : MatrixSizeFiber n k) :
    ((matrixSizeBlockEquiv n s hs k).symm a).val = s.symm a.val := rfl

section ActualFilters

variable [Fintype ι] [Nonempty ι] [∀ a, NeZero (n a)]

/-- A coordinate Equiv on the whole existing maximal-filter carrier. -/
def matrixSizeFilterEquiv : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) ≃
    MatrixSizeCoordinate n :=
  (productCoordinateEquiv n).symm.trans (matrixSizeCoordinateEquiv n)

@[simp] theorem matrixSizeFilterEquiv_coefficient (a : ι) (p : RayPair (n a)) :
    matrixSizeFilterEquiv n (productCoefficientFilter n ⟨a, p⟩) =
      ⟨⟨n a, ⟨a, rfl⟩⟩, ⟨a, rfl⟩, p⟩ := by
  change matrixSizeCoordinateEquiv n
    ((productCoordinateEquiv n).symm (productCoordinateEquiv n ⟨a, p⟩)) = _
  rw [Equiv.symm_apply_apply] <;> rfl

def sizeCoefficientFilter (k : MatrixSizeSupport n) (a : MatrixSizeFiber n k)
    (p : RayPair k.val) : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) :=
  (matrixSizeFilterEquiv n).symm ⟨k, a, p⟩

@[simp] theorem sizeCoefficientFilter_eq (k : MatrixSizeSupport n)
    (a : MatrixSizeFiber n k) (p : RayPair k.val) :
    sizeCoefficientFilter n k a p =
      productCoefficientFilter n ⟨a.val, rayPairCast a.property.symm p⟩ := rfl

@[simp] theorem matrixSizeFilterEquiv_sizeCoefficientFilter
    (k : MatrixSizeSupport n) (a : MatrixSizeFiber n k) (p : RayPair k.val) :
    matrixSizeFilterEquiv n (sizeCoefficientFilter n k a p) = ⟨k, a, p⟩ :=
  (matrixSizeFilterEquiv n).apply_symm_apply ⟨k, a, p⟩

/-- Target dimension transport cancels on the same actual coefficient
filter. This is the cast identity needed in the full group reconstruction. -/
theorem sizeCoefficientFilter_castImplementation
    (k : MatrixSizeSupport n) (a b : MatrixSizeFiber n k)
    (d : LocalOperatorImplementation (Hilbert (n a.val)) (Hilbert (n b.val)))
    (p : RayPair k.val) :
    sizeCoefficientFilter n k b
      ((castImplementation a.property b.property d).rayAction p) =
        productCoefficientFilter n
          ⟨b.val, d.rayAction (rayPairCast a.property.symm p)⟩ := by
  rw [sizeCoefficientFilter_eq, rayAction_castImplementation,
    rayPairCast_symm b.property, Equiv.symm_apply_apply, rayPairCast_symm a.property]

end ActualFilters

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
