/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Closure

/-!
# Equivalences preserving closure operators

A closure equivalence transports the closure of every subset by direct image.
The closure operators need not preserve the empty set.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace ClosureOperator

variable {α : Type u} {β : Type v} {γ : Type w}

/-- An equivalence preserving the closure of every subset. -/
def IsClosureEquiv (c : ClosureOperator (Set α)) (d : ClosureOperator (Set β))
    (e : α ≃ β) : Prop :=
  ∀ S : Set α, e '' c S = d (e '' S)

namespace IsClosureEquiv

/-- The identity equivalence preserves any closure operator. -/
theorem refl (c : ClosureOperator (Set α)) : IsClosureEquiv c c (Equiv.refl α) := by
  intro S
  simp

variable {c : ClosureOperator (Set α)} {d : ClosureOperator (Set β)}
  {k : ClosureOperator (Set γ)} {e : α ≃ β} {f : β ≃ γ}

/-- The inverse of a closure equivalence is a closure equivalence. -/
theorem symm (h : IsClosureEquiv c d e) : IsClosureEquiv d c e.symm := by
  intro S
  have hS := congrArg (Set.image e.symm) (h (e.symm '' S))
  simpa only [Equiv.symm_image_image, Equiv.image_symm_image] using hS.symm

/-- The composite of two closure equivalences is a closure equivalence. -/
theorem trans (he : IsClosureEquiv c d e) (hf : IsClosureEquiv d k f) :
    IsClosureEquiv c k (e.trans f) := by
  intro S
  calc
    (e.trans f) '' c S = f '' (e '' c S) := (Set.image_image f e (c S)).symm
    _ = f '' d (e '' S) := congrArg (Set.image f) (he S)
    _ = k (f '' (e '' S)) := hf (e '' S)
    _ = k ((e.trans f) '' S) := congrArg k (Set.image_image f e S)

/-- Direct image under a closure equivalence preserves and reflects closedness. -/
theorem isClosed_image_iff (h : IsClosureEquiv c d e) (S : Set α) :
    d.IsClosed (e '' S) ↔ c.IsClosed S := by
  rw [d.isClosed_iff, c.isClosed_iff]
  change d (e '' S) = e '' S ↔ c S = S
  rw [← h S, Set.image_eq_image e.injective]

/-- Preimage under a closure equivalence preserves and reflects closedness. -/
theorem isClosed_preimage_iff (h : IsClosureEquiv c d e) (S : Set β) :
    c.IsClosed (e ⁻¹' S) ↔ d.IsClosed S := by
  simpa only [Equiv.image_symm_eq_preimage] using h.symm.isClosed_image_iff S

end IsClosureEquiv

end ClosureOperator
