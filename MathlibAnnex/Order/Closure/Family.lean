/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Order.Closure

/-!
# The union-and-closure operator on a family of sets

For a closure operator `d` on `Set α` and an arbitrary family `F : Set (Set α)`,
`familyJoinClosure d F S` consists of the members of `F` contained in the
`d`-closure of the union of `S`.

No member of `F` is assumed to be `d`-closed, and no empty-set condition is imposed.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace ClosureOperator

variable {α : Type u} (d : ClosureOperator (Set α)) (F : Set (Set α))

/-- The closure on a family of sets obtained by taking their union and then
applying an ambient closure operator. The family need not consist of closed sets. -/
def familyJoinClosure : ClosureOperator (Set F) :=
  ClosureOperator.mk₂
    (fun S : Set F => {U : F | U.val ⊆ d (⋃ V ∈ S, V.val)})
    (by
      intro S U hU x hx
      exact d.le_closure _
        (Set.mem_iUnion.2 ⟨U, Set.mem_iUnion.2 ⟨hU, hx⟩⟩))
    (by
      intro S T hST U hU x hx
      have hUnion : (⋃ V ∈ S, V.val) ⊆ d (⋃ V ∈ T, V.val) := by
        intro y hy
        rcases Set.mem_iUnion.1 hy with ⟨V, hy⟩
        rcases Set.mem_iUnion.1 hy with ⟨hV, hy⟩
        exact hST hV hy
      have hClosure : d (⋃ V ∈ S, V.val) ⊆ d (⋃ V ∈ T, V.val) := by
        calc
          d (⋃ V ∈ S, V.val) ⊆ d (d (⋃ V ∈ T, V.val)) := d.monotone hUnion
          _ = d (⋃ V ∈ T, V.val) := d.idempotent _
      exact hClosure (hU hx))

/-- The defining set formula for the union-and-closure operator. -/
theorem familyJoinClosure_apply (S : Set F) :
    familyJoinClosure d F S = {U : F | U.val ⊆ d (⋃ V ∈ S, V.val)} :=
  rfl

/-- Membership is inclusion in the ambient closure of the union. -/
@[simp]
theorem mem_familyJoinClosure {S : Set F} {U : F} :
    U ∈ familyJoinClosure d F S ↔ U.val ⊆ d (⋃ V ∈ S, V.val) :=
  Iff.rfl

/-- Every subfamily is contained in its union-and-closure. -/
theorem subset_familyJoinClosure (S : Set F) :
    S ⊆ familyJoinClosure d F S :=
  (familyJoinClosure d F).le_closure S

/-- The union-and-closure operator is monotone. -/
theorem monotone_familyJoinClosure : Monotone (familyJoinClosure d F) :=
  (familyJoinClosure d F).monotone

/-- The union-and-closure operator is idempotent. -/
@[simp]
theorem familyJoinClosure_idempotent (S : Set F) :
    familyJoinClosure d F (familyJoinClosure d F S) = familyJoinClosure d F S :=
  (familyJoinClosure d F).idempotent S

/-- Passing to the family closure enlarges the union. -/
theorem iUnion_subset_iUnion_familyJoinClosure (S : Set F) :
    (⋃ U ∈ S, U.val) ⊆ ⋃ U ∈ familyJoinClosure d F S, U.val := by
  intro x hx
  rcases Set.mem_iUnion.1 hx with ⟨U, hx⟩
  rcases Set.mem_iUnion.1 hx with ⟨hU, hx⟩
  exact Set.mem_iUnion.2
    ⟨U, Set.mem_iUnion.2 ⟨subset_familyJoinClosure d F S hU, hx⟩⟩

/-- The enlarged union is still contained in the ambient closure of the original union. -/
theorem iUnion_familyJoinClosure_subset (S : Set F) :
    (⋃ U ∈ familyJoinClosure d F S, U.val) ⊆ d (⋃ U ∈ S, U.val) := by
  intro x hx
  rcases Set.mem_iUnion.1 hx with ⟨U, hx⟩
  rcases Set.mem_iUnion.1 hx with ⟨hU, hx⟩
  exact hU hx

/-- The ambient closure of the union is unchanged by the family closure. -/
theorem closure_iUnion_familyJoinClosure (S : Set F) :
    d (⋃ U ∈ familyJoinClosure d F S, U.val) = d (⋃ U ∈ S, U.val) := by
  apply Set.Subset.antisymm
  · calc
      d (⋃ U ∈ familyJoinClosure d F S, U.val) ⊆ d (d (⋃ U ∈ S, U.val)) :=
        d.monotone (iUnion_familyJoinClosure_subset d F S)
      _ = d (⋃ U ∈ S, U.val) := d.idempotent _
  · exact d.monotone (iUnion_subset_iUnion_familyJoinClosure d F S)

end ClosureOperator
