/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Logic.Equiv.Set

/-!
# Coordinates on a map with two-point fibers

A classical selection of one point in each proved two-point fiber gives an
actual product equivalence. It retains the specified projection and uses the
specified fixed-point-free involution. No regularity of the selection is
asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

universe u v

namespace Equiv

variable {X : Type u} {Q : Type v}

def twoPointFiberEquiv (π : X → Q) (hπ : Function.Surjective π)
    (r : X ≃ X) (hr : Function.Involutive r) (hne : ∀ x, r x ≠ x)
    (hπr : ∀ x, π (r x) = π x)
    (hfiber : ∀ x y, π x = π y ↔ y = x ∨ y = r x) : X ≃ Q × Bool := by
  let c : Q → X := fun q => (hπ q).choose
  have hc (q : Q) : π (c q) = q := (hπ q).choose_spec
  refine
    { toFun := fun x => (π x, if x = c (π x) then false else true)
      invFun := fun q => if q.2 then r (c q.1) else c q.1
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    by_cases hx : x = c (π x)
    · simp only [if_pos hx, Bool.false_eq_true, if_false]; exact hx.symm
    · have hpair := (hfiber (c (π x)) x).mp (hc (π x))
      rcases hpair with he | he
      · exact False.elim (hx he)
      · simp only [if_neg hx, if_pos rfl]
        exact he.symm
  · rintro ⟨q, b⟩
    cases b
    · simp only [Bool.false_eq_true, if_false, hc, if_pos, Prod.mk.injEq, and_self]
    · simp only [if_pos rfl, if_true, hπr, hc, if_neg (hne (c q))]

@[simp] theorem twoPointFiberEquiv_fst (π : X → Q) (hπ : Function.Surjective π)
    (r : X ≃ X) (hr : Function.Involutive r) (hne : ∀ x, r x ≠ x)
    (hπr : ∀ x, π (r x) = π x)
    (hfiber : ∀ x y, π x = π y ↔ y = x ∨ y = r x) (x : X) :
    (twoPointFiberEquiv π hπ r hr hne hπr hfiber x).1 = π x := rfl

@[simp] theorem twoPointFiberEquiv_symm_projection (π : X → Q) (hπ : Function.Surjective π)
    (r : X ≃ X) (hr : Function.Involutive r) (hne : ∀ x, r x ≠ x)
    (hπr : ∀ x, π (r x) = π x)
    (hfiber : ∀ x y, π x = π y ↔ y = x ∨ y = r x) (q : Q × Bool) :
    π ((twoPointFiberEquiv π hπ r hr hne hπr hfiber).symm q) = q.1 := by
  have h := congrArg Prod.fst ((twoPointFiberEquiv π hπ r hr hne hπr hfiber).apply_symm_apply q)
  exact h

end Equiv
