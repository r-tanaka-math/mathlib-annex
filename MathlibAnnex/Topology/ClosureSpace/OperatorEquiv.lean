/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Order.Closure.Equiv
public import MathlibAnnex.Topology.ClosureSpace.Maps

/-!
# Closure equivalences and homeomorphisms of closure spaces

For closure spaces, equivalences of their underlying closure operators are exactly
homeomorphisms. Preservation of the empty set is already part of the input spaces.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace ClosureSpace.Homeomorph

variable {α : Type u} {β : Type v} {c : ClosureSpace α} {d : ClosureSpace β}

/-- A homeomorphism preserves the underlying closure operators. -/
theorem isClosureEquiv (h : ClosureSpace.Homeomorph c d) :
    ClosureOperator.IsClosureEquiv c.toClosureOperator d.toClosureOperator h.toEquiv :=
  fun S => h.image_closure S

/-- A closure equivalence between closure spaces defines a homeomorphism. -/
def ofIsClosureEquiv (c : ClosureSpace α) (d : ClosureSpace β) (e : α ≃ β)
    (he : ClosureOperator.IsClosureEquiv c.toClosureOperator d.toClosureOperator e) :
    ClosureSpace.Homeomorph c d :=
  ofImageClosure c d e he

/-- The homeomorphism constructed from a closure equivalence has the same equivalence. -/
@[simp]
theorem ofIsClosureEquiv_toEquiv (c : ClosureSpace α) (d : ClosureSpace β) (e : α ≃ β)
    (he : ClosureOperator.IsClosureEquiv c.toClosureOperator d.toClosureOperator e) :
    (ofIsClosureEquiv c d e he).toEquiv = e :=
  rfl

end ClosureSpace.Homeomorph
