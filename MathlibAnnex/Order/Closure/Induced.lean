/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Order.Closure.Equiv

/-!
# Closure operators induced along arbitrary maps

The induced operator has value `f ⁻¹' d (f '' S)`. Its construction does not
require surjectivity or preservation of the empty set. Surjectivity gives the
exact direct-image formula. Commuting squares transport closure equivalences
in both directions, with surjectivity needed only for descent.
-/

@[expose] public section

set_option autoImplicit false

universe u v w z

namespace ClosureOperator

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}

/-- Pull back a closure operator along an arbitrary function. -/
def induced (d : ClosureOperator (Set β)) (f : α → β) :
    ClosureOperator (Set α) :=
  ClosureOperator.mk' (fun S => f ⁻¹' d (f '' S))
    (by
      intro S T h x hx
      exact d.monotone (Set.image_mono h) hx)
    (by
      intro S x hx
      exact d.le_closure (f '' S) ⟨x, hx, rfl⟩)
    (by
      intro S x hx
      have hx' : f x ∈ d (d (f '' S)) :=
        d.monotone (Set.image_preimage_subset f (d (f '' S))) hx
      change f x ∈ d (f '' S)
      simpa only [d.idempotent] using hx')

/-- The value of the induced operator is the indicated preimage. -/
@[simp]
theorem induced_apply (d : ClosureOperator (Set β)) (f : α → β) (S : Set α) :
    ClosureOperator.induced d f S = f ⁻¹' d (f '' S) :=
  rfl

/-- A surjective inducing map sends the induced closure onto the target closure. -/
theorem image_induced (d : ClosureOperator (Set β)) (f : α → β)
    (hf : Function.Surjective f) (S : Set α) :
    f '' ClosureOperator.induced d f S = d (f '' S) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy, rfl⟩

/-- If target singletons are closed, a source singleton closes to its actual fiber. -/
theorem induced_singleton (d : ClosureOperator (Set β)) (f : α → β)
    (hd : ∀ y : β, d {y} = {y}) (x : α) :
    ClosureOperator.induced d f {x} = f ⁻¹' {f x} := by
  rw [induced_apply, Set.image_singleton, hd]

namespace IsClosureEquiv

variable {c : ClosureOperator (Set β)} {d : ClosureOperator (Set δ)}
variable {f : α → β} {g : γ → δ} {e : α ≃ γ} {h : β ≃ δ}

/-- A commuting square of equivalences transports the induced operators. -/
theorem induced (hh : ClosureOperator.IsClosureEquiv c d h)
    (hcomm : ∀ x : α, g (e x) = h (f x)) :
    ClosureOperator.IsClosureEquiv
      (ClosureOperator.induced c f) (ClosureOperator.induced d g) e := by
  intro S
  have himage : g '' (e '' S) = h '' (f '' S) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, hcomm x⟩
  change e '' (f ⁻¹' c (f '' S)) = g ⁻¹' d (g '' (e '' S))
  rw [himage, ← hh (f '' S)]
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f x, hx, (hcomm x).symm⟩
  · intro hy
    obtain ⟨x, rfl⟩ := e.surjective y
    rcases hy with ⟨z, hz, heq⟩
    have hzx : z = f x := h.injective (heq.trans (hcomm x))
    refine ⟨x, ?_, rfl⟩
    change f x ∈ c (f '' S)
    exact hzx ▸ hz

/-- A closure equivalence of induced operators descends along surjective maps. -/
theorem of_induced (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ClosureOperator.IsClosureEquiv
      (ClosureOperator.induced c f) (ClosureOperator.induced d g) e)
    (hcomm : ∀ x : α, g (e x) = h (f x)) :
    ClosureOperator.IsClosureEquiv c d h := by
  have himage (S : Set α) : g '' (e '' S) = h '' (f '' S) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, hcomm x⟩
  intro S
  have hfS : f '' (f ⁻¹' S) = S := by
    apply Set.Subset.antisymm (Set.image_preimage_subset f S)
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy, rfl⟩
  calc
    h '' c S = h '' (f '' ClosureOperator.induced c f (f ⁻¹' S)) := by
      rw [image_induced c f hf, hfS]
    _ = g '' (e '' ClosureOperator.induced c f (f ⁻¹' S)) :=
      (himage _).symm
    _ = g '' ClosureOperator.induced d g (e '' (f ⁻¹' S)) :=
      congrArg (Set.image g) (he (f ⁻¹' S))
    _ = d (g '' (e '' (f ⁻¹' S))) := image_induced d g hg _
    _ = d (h '' S) := by rw [himage, hfS]

end IsClosureEquiv

end ClosureOperator
