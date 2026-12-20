/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Continuous functions vanishing at one point

For a compact Hausdorff space `X` and `p : X`, the closed nonunital star
subalgebra of functions vanishing at `p` is canonically `C₀({p}ᶜ, ℂ)`.
The restriction and extension maps use the actual one-point compactification
homeomorphism. In particular an isolated `p` and an empty complement are allowed.
-/

set_option autoImplicit false
noncomputable section
open Set OnePoint
open scoped ZeroAtInfty

namespace OnePoint

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- Recover the original compact space from the complement of one point. -/
def complSingletonHomeomorph (p : X) : OnePoint ({p}ᶜ : Set X) ≃ₜ X :=
  equivOfIsEmbeddingOfRangeEq p Subtype.val Topology.IsEmbedding.subtypeVal (by
    ext x
    simp)

@[simp] theorem complSingletonHomeomorph_apply_coe (p : X) (x : ({p}ᶜ : Set X)) :
    complSingletonHomeomorph p (x : OnePoint ({p}ᶜ : Set X)) = x := rfl

@[simp] theorem complSingletonHomeomorph_apply_infty (p : X) :
    complSingletonHomeomorph p ∞ = p := rfl

@[simp] theorem complSingletonHomeomorph_symm_apply_coe
    (p : X) (x : ({p}ᶜ : Set X)) :
    (complSingletonHomeomorph p).symm (x : X) = (x : OnePoint ({p}ᶜ : Set X)) := by
  apply (complSingletonHomeomorph p).injective
  simp

@[simp] theorem complSingletonHomeomorph_symm_apply_point (p : X) :
    (complSingletonHomeomorph p).symm p = ∞ := by
  apply (complSingletonHomeomorph p).injective
  simp

end OnePoint

namespace ContinuousMap

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- Restriction to the punctured space, after subtracting the value at the
removed point. The subtraction makes the map defined on every continuous map. -/
def restrictSubPoint (p : X) (f : C(X, ℂ)) : C₀(({p}ᶜ : Set X), ℂ) :=
  (f.comp ⟨OnePoint.complSingletonHomeomorph p,
    (OnePoint.complSingletonHomeomorph p).continuous⟩).toZeroAtInfty

@[simp] theorem restrictSubPoint_apply (p : X) (f : C(X, ℂ))
    (x : ({p}ᶜ : Set X)) : restrictSubPoint p f x = f x - f p := by
  simp [restrictSubPoint]

/-- Extension by zero at the removed point. Continuity is supplied by the
one-point compactification, including at the removed point itself. -/
def extendZeroAtPoint (p : X) (f : C₀(({p}ᶜ : Set X), ℂ)) : C(X, ℂ) :=
  f.toOnePoint.comp ⟨(OnePoint.complSingletonHomeomorph p).symm,
    (OnePoint.complSingletonHomeomorph p).symm.continuous⟩

@[simp] theorem extendZeroAtPoint_apply_point
    (p : X) (f : C₀(({p}ᶜ : Set X), ℂ)) : extendZeroAtPoint p f p = 0 := by
  simp [extendZeroAtPoint]

@[simp] theorem extendZeroAtPoint_apply_coe
    (p : X) (f : C₀(({p}ᶜ : Set X), ℂ)) (x : ({p}ᶜ : Set X)) :
    extendZeroAtPoint p f x = f x := by
  simp [extendZeroAtPoint]

@[simp] theorem restrictSubPoint_extendZeroAtPoint
    (p : X) (f : C₀(({p}ᶜ : Set X), ℂ)) :
    restrictSubPoint p (extendZeroAtPoint p f) = f := by
  ext x
  simp

theorem extendZeroAtPoint_restrictSubPoint
    (p : X) (f : C(X, ℂ)) (hf : f p = 0) :
    extendZeroAtPoint p (restrictSubPoint p f) = f := by
  classical
  ext x
  by_cases hx : x = p
  · subst x
    simp [hf]
  · let x' : ({p}ᶜ : Set X) := ⟨x, hx⟩
    change extendZeroAtPoint p (restrictSubPoint p f) (x' : X) = f x'
    simp [hf]

/-- The actual closed ideal at a point, viewed as a nonunital star subalgebra. -/
def zeroAtPointSubalgebra (p : X) : NonUnitalStarSubalgebra ℂ C(X, ℂ) where
  carrier := {f | f p = 0}
  zero_mem' := rfl
  add_mem' := by intros f g hf hg; change f p + g p = 0; rw [hf, hg, add_zero]
  mul_mem' := by intros f g hf hg; change f p * g p = 0; rw [hf, zero_mul]
  smul_mem' := by intros c f hf; change c • f p = 0; rw [hf, smul_zero]
  star_mem' := by intros f hf; change star (f p) = 0; rw [hf, star_zero]

@[simp] theorem mem_zeroAtPointSubalgebra (p : X) (f : C(X, ℂ)) :
    f ∈ zeroAtPointSubalgebra p ↔ f p = 0 := Iff.rfl

instance isClosed_zeroAtPointSubalgebra (p : X) :
    IsClosed ((zeroAtPointSubalgebra p : NonUnitalStarSubalgebra ℂ C(X, ℂ)) : Set C(X, ℂ)) :=
  isClosed_eq (continuous_eval_const p) continuous_const

/-- Restriction and extension by zero as an actual nonunital star equivalence. -/
def zeroAtPointStarAlgEquiv (p : X) :
    zeroAtPointSubalgebra p ≃⋆ₐ[ℂ] C₀(({p}ᶜ : Set X), ℂ) where
  toFun f := restrictSubPoint p f.val
  invFun f := ⟨extendZeroAtPoint p f, extendZeroAtPoint_apply_point p f⟩
  left_inv f := Subtype.ext (extendZeroAtPoint_restrictSubPoint p f.val f.property)
  right_inv f := restrictSubPoint_extendZeroAtPoint p f
  map_add' f g := by ext x; simp [show f.val p = 0 from f.property, show g.val p = 0 from g.property]
  map_mul' f g := by ext x; simp [show f.val p = 0 from f.property, show g.val p = 0 from g.property]
  map_star' f := by ext x; simp [show f.val p = 0 from f.property]
  map_smul' c f := by ext x; simp [show f.val p = 0 from f.property]

@[simp] theorem zeroAtPointStarAlgEquiv_apply
    (p : X) (f : zeroAtPointSubalgebra p) (x : ({p}ᶜ : Set X)) :
    zeroAtPointStarAlgEquiv p f x = f.val x := by
  simp [zeroAtPointStarAlgEquiv, show f.val p = 0 from f.property]

@[simp] theorem zeroAtPointStarAlgEquiv_symm_apply
    (p : X) (f : C₀(({p}ᶜ : Set X), ℂ)) :
    ((zeroAtPointStarAlgEquiv p).symm f : C(X, ℂ)) = extendZeroAtPoint p f := rfl

end ContinuousMap
