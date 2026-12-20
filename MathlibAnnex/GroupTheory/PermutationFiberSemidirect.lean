/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Perm.Basic

/-!
# Permutations over an actual base permutation group

The full function group of permutations of the fiber is the kernel. A base
permutation acts by precomposition with its own inverse. The section retains
the actual fiber coordinate, and the split product is constructed on every
element. No finite-support restriction is imposed.
-/

set_option autoImplicit false
noncomputable section

universe u v

namespace Equiv

variable {Q : Type u} {F : Type v}

def fiberBaseSubgroup (G : Subgroup (Perm Q)) : Subgroup (Perm (Q × F)) where
  carrier := {h | ∃ g : G, ∀ x : Q × F, (h x).1 = g.val x.1}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := by
    rintro h k ⟨g, hg⟩ ⟨l, hl⟩
    exact ⟨g * l, fun x => (hg (k x)).trans (congrArg g.val (hl x))⟩
  inv_mem' := by
    rintro h ⟨g, hg⟩
    refine ⟨g⁻¹, fun x => ?_⟩
    have hx := hg (h.symm x)
    rw [h.apply_symm_apply] at hx
    exact (g.val.eq_symm_apply.mpr hx.symm)

def fiberPrecomposition (G : Subgroup (Perm Q)) :
    G →* MulAut (Q → Perm F) where
  toFun g :=
    { toFun ε q := ε (g.val.symm q)
      invFun ε q := ε (g.val q)
      left_inv ε := by funext q; simp only [Equiv.symm_apply_apply]
      right_inv ε := by funext q; simp only [Equiv.apply_symm_apply]
      map_mul' ε η := rfl }
  map_one' := by ext ε q x; rfl
  map_mul' g k := by ext ε q x; rfl

def fiberSignHom (G : Subgroup (Perm Q)) :
    (Q → Perm F) →* fiberBaseSubgroup (F := F) G where
  toFun ε :=
    ⟨{ toFun x := (x.1, ε x.1 x.2)
       invFun x := (x.1, (ε x.1).symm x.2)
       left_inv x := by simp
       right_inv x := by simp }, 1, fun _ => rfl⟩
  map_one' := by apply Subtype.ext; apply Equiv.ext; intro x; rfl
  map_mul' ε η := by apply Subtype.ext; apply Equiv.ext; intro x; rfl

def fiberBaseSection (G : Subgroup (Perm Q)) :
    G →* fiberBaseSubgroup (F := F) G where
  toFun g := ⟨g.val.prodCongr (Equiv.refl F), g, fun _ => rfl⟩
  map_one' := by apply Subtype.ext; apply Equiv.ext; intro x; rfl
  map_mul' g k := by apply Subtype.ext; apply Equiv.ext; intro x; rfl

@[simp] theorem fiberSignHom_apply (G : Subgroup (Perm Q))
    (ε : Q → Perm F) (x : Q × F) :
    (fiberSignHom G ε).val x = (x.1, ε x.1 x.2) := rfl

@[simp] theorem fiberBaseSection_apply (G : Subgroup (Perm Q))
    (g : G) (x : Q × F) :
    (fiberBaseSection (F := F) G g).val x = (g.val x.1, x.2) := rfl

/-- Conjugation uses exactly the inverse of the specified base permutation. -/
theorem fiberBaseSection_conjugation (G : Subgroup (Perm Q)) (g : G) (ε : Q → Perm F) :
    fiberSignHom G (fiberPrecomposition (F := F) G g ε) =
      fiberBaseSection G g * fiberSignHom G ε * fiberBaseSection G g⁻¹ := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Prod.ext
  · exact (g.val.apply_symm_apply x.1).symm
  · rfl

def fiberSemidirectHom (G : Subgroup (Perm Q)) :
    (Q → Perm F) ⋊[fiberPrecomposition G] G →* fiberBaseSubgroup (F := F) G :=
  SemidirectProduct.lift (fiberSignHom G) (fiberBaseSection G) (by
    intro g
    ext ε : 1
    exact fiberBaseSection_conjugation G g ε)

@[simp] theorem fiberSemidirectHom_apply (G : Subgroup (Perm Q))
    (a : (Q → Perm F) ⋊[fiberPrecomposition G] G) (x : Q × F) :
    (fiberSemidirectHom G a).val x = (a.right.val x.1, a.left (a.right.val x.1) x.2) := rfl

/-- Restriction of a whole actual permutation to a prescribed moved fiber. -/
def fiberPermutation (h : Perm (Q × F)) (g : Perm Q)
    (hg : ∀ x : Q × F, (h x).1 = g x.1) (q : Q) : Perm F where
  toFun b := (h (g.symm q, b)).2
  invFun b := (h.symm (q, b)).2
  left_inv b := by
    have hx : h (g.symm q, b) = (q, (h (g.symm q, b)).2) :=
      Prod.ext ((hg _).trans (g.apply_symm_apply q)) rfl
    have hi := congrArg Prod.snd (h.symm_apply_apply (g.symm q, b))
    rwa [hx] at hi
  right_inv b := by
    have hx : (h.symm (q, b)).1 = g.symm q := by
      apply g.injective
      rw [g.apply_symm_apply]
      have hi := hg (h.symm (q, b))
      rw [h.apply_symm_apply] at hi
      exact hi.symm
    have hz : h.symm (q, b) = (g.symm q, (h.symm (q, b)).2) := Prod.ext hx rfl
    have hi := congrArg Prod.snd (h.apply_symm_apply (q, b))
    rwa [hz] at hi

theorem fiberSemidirectHom_surjective (G : Subgroup (Perm Q)) :
    Function.Surjective (fiberSemidirectHom (F := F) G) := by
  rintro ⟨h, g, hg⟩
  refine ⟨⟨fiberPermutation h g.val hg, g⟩, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Prod.ext
  · exact (hg x).symm
  · change (h (g.val.symm (g.val x.1), x.2)).2 = (h x).2
    rw [g.val.symm_apply_apply]

theorem fiberSemidirectHom_injective [Nonempty F] (G : Subgroup (Perm Q)) :
    Function.Injective (fiberSemidirectHom (F := F) G) := by
  classical
  intro a b hab
  let x₀ : F := Classical.choice inferInstance
  have hg : a.right = b.right := by
    apply Subtype.ext
    ext q
    exact congrArg (fun h : fiberBaseSubgroup (F := F) G => (h.val (q, x₀)).1) hab
  have hε : a.left = b.left := by
    funext q
    apply Equiv.ext
    intro x
    have hx := congrArg (fun h : fiberBaseSubgroup (F := F) G =>
      (h.val (a.right.val.symm q, x)).2) hab
    simpa only [fiberSemidirectHom_apply, hg, Equiv.apply_symm_apply] using hx
  exact SemidirectProduct.ext hε hg

/-- Full function group semidirect the specified actual base permutation
group. The multiplication is the literal action on the actual product. -/
def fiberSemidirectEquiv [Nonempty F] (G : Subgroup (Perm Q)) :
    (Q → Perm F) ⋊[fiberPrecomposition G] G ≃* fiberBaseSubgroup (F := F) G :=
  MulEquiv.ofBijective (fiberSemidirectHom G)
    ⟨fiberSemidirectHom_injective G, fiberSemidirectHom_surjective G⟩

end Equiv
