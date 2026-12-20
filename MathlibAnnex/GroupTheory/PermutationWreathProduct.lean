/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The wreath product for the natural permutation action

The base group is indexed by the permuted set itself. This is the
permutational wreath product, rather than the regular wreath product whose
base is indexed by the whole acting group.
-/

set_option autoImplicit false

universe u v w z

namespace PermutationWreathProduct

variable (G : Type u) (ι : Type v) [Group G]

/-- Permute a function's coordinates by the inverse permutation. -/
def permutationAction : Equiv.Perm ι →* MulAut (ι → G) where
  toFun s :=
    { toFun f := fun i => f (s.symm i)
      invFun f := fun i => f (s i)
      left_inv f := by funext i; exact congrArg f (s.symm_apply_apply i)
      right_inv f := by funext i; exact congrArg f (s.apply_symm_apply i)
      map_mul' f g := rfl }
  map_one' := by ext f i; rfl
  map_mul' s t := by ext f i; rfl

@[simp] theorem permutationAction_apply (s : Equiv.Perm ι) (f : ι → G) (i : ι) :
    permutationAction G ι s f i = f (s.symm i) := rfl

end PermutationWreathProduct

/-- The group of coordinate values and a permutation, with the literal
natural permutation action on those coordinates. -/
abbrev PermutationWreathProduct (G : Type u) (ι : Type v) [Group G] :=
  (ι → G) ⋊[PermutationWreathProduct.permutationAction G ι] Equiv.Perm ι

namespace PermutationWreathProduct

variable {G : Type u} {K : Type w} {ι : Type v} [Group G] [Group K]

@[simp] theorem mul_left_apply (p q : PermutationWreathProduct G ι) (i : ι) :
    (p * q).left i = p.left i * q.left (p.right.symm i) := rfl

@[simp] theorem mul_right_apply (p q : PermutationWreathProduct G ι) (i : ι) :
    (p * q).right i = p.right (q.right i) := rfl

/-- An actual pointwise group equivalence, used for the same local group at
each block of a fixed size. -/
def functionMulEquiv (e : G ≃* K) : (ι → G) ≃* (ι → K) where
  toFun f := fun i => e (f i)
  invFun f := fun i => e.symm (f i)
  left_inv f := by funext i; exact e.symm_apply_apply (f i)
  right_inv f := by funext i; exact e.apply_symm_apply (f i)
  map_mul' f g := by funext i; exact e.map_mul (f i) (g i)

/-- Replacing every local group by the same proved group isomorphism
commutes with the permutation action. -/
def congr (e : G ≃* K) :
    PermutationWreathProduct G ι ≃* PermutationWreathProduct K ι :=
  SemidirectProduct.congr (functionMulEquiv e) (MulEquiv.refl (Equiv.Perm ι))
    (by intro s; ext f i; rfl)

@[simp] theorem congr_apply_left (e : G ≃* K)
    (p : PermutationWreathProduct G ι) (i : ι) :
    (congr e p).left i = e (p.left i) := rfl

@[simp] theorem congr_apply_right (e : G ≃* K)
    (p : PermutationWreathProduct G ι) : (congr e p).right = p.right := rfl

/-- Trivial local groups leave precisely the symmetric group on the index
set. This also covers the empty index set. -/
def rightMulEquiv [Subsingleton G] : PermutationWreathProduct G ι ≃* Equiv.Perm ι where
  toFun p := p.right
  invFun s := ⟨1, s⟩
  left_inv p := by
    apply SemidirectProduct.ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv s := rfl
  map_mul' p q := rfl

variable {P : Type z}

/-- The natural action on index/value pairs, with the base function indexed
by the target coordinate. -/
def coordinateActionHom (ρ : G →* Equiv.Perm P) :
    PermutationWreathProduct G ι →* Equiv.Perm (ι × P) where
  toFun q :=
    { toFun x := (q.right x.1, ρ (q.left (q.right x.1)) x.2)
      invFun x := (q.right.symm x.1, (ρ (q.left x.1)).symm x.2)
      left_inv x := by simp
      right_inv x := by simp }
  map_one' := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    change (i, ρ 1 x) = (i, x)
    rw [map_one] <;> rfl
  map_mul' q r := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    change (q.right (r.right i),
      ρ (q.left (q.right (r.right i)) * r.left (q.right.symm (q.right (r.right i)))) x) =
      (q.right (r.right i), ρ (q.left (q.right (r.right i)))
        (ρ (r.left (r.right i)) x))
    rw [q.right.symm_apply_apply, map_mul] <;> rfl

@[simp] theorem coordinateActionHom_apply (ρ : G →* Equiv.Perm P)
    (q : PermutationWreathProduct G ι) (i : ι) (x : P) :
    coordinateActionHom ρ q (i, x) = (q.right i, ρ (q.left (q.right i)) x) := rfl

theorem coordinateActionHom_injective [Nonempty P]
    (ρ : G →* Equiv.Perm P) (hρ : Function.Injective ρ) :
    Function.Injective (coordinateActionHom (ι := ι) ρ) := by
  intro p q hpq
  obtain ⟨x₀⟩ := ‹Nonempty P›
  have hright : p.right = q.right := by
    apply Equiv.ext
    intro i
    exact congrArg Prod.fst (congrArg (fun e : Equiv.Perm (ι × P) => e (i, x₀)) hpq)
  refine SemidirectProduct.ext ?_ hright
  funext i
  apply hρ
  apply Equiv.ext
  intro x
  have h := congrArg Prod.snd
    (congrArg (fun e : Equiv.Perm (ι × P) => e (p.right.symm i, x)) hpq)
  simpa only [coordinateActionHom_apply, hright, Equiv.apply_symm_apply] using h

end PermutationWreathProduct
