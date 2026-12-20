/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Order.Closure.PairAdjacency
public import MathlibAnnex.Topology.ClosureSpace.Components

/-!
# Pair adjacency and the existing closure-space components

The reflexive `Linked` relation is equality or strict pair adjacency. Its
existing equivalence closure is the finite-walk reachability relation of the
strict graph, and the support of the actual graph connected component is the
existing component itself. This does not assert that arbitrary points in a
pair closure lie in the component of either seed.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace ClosureSpace

/-- Equality steps in `Linked` are separate from strict graph edges, even
when singleton sets need not be closed. -/
theorem linked_iff_eq_or_adj_pairAdjacencyGraph
    {α : Type u} (c : ClosureSpace α) (x y : α) :
    c.Linked x y ↔ x = y ∨ c.toClosureOperator.pairAdjacencyGraph.Adj x y := by
  constructor
  · rintro (hxy | hclosed)
    · exact Or.inl hxy
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr ⟨hxy,
          (c.toClosureOperator.not_isClosed_pair_iff_exists_mem_ne x y).mp hclosed⟩
  · rintro (hxy | hadj)
    · exact Or.inl hxy
    · exact Or.inr
        ((c.toClosureOperator.not_isClosed_pair_iff_exists_mem_ne x y).mpr hadj.2)

/-- The existing equivalence closure of linked pairs is the equivalence
closure of the strict adjacency relation. -/
theorem related_iff_eqvGen_pairAdjacencyGraph
    {α : Type u} (c : ClosureSpace α) (x y : α) :
    c.Related x y ↔ Relation.EqvGen c.toClosureOperator.pairAdjacencyGraph.Adj x y := by
  constructor
  · intro h
    change Relation.EqvGen c.Linked x y at h
    induction h with
    | rel a b hab =>
        rcases (linked_iff_eq_or_adj_pairAdjacencyGraph c a b).mp hab with hab | hab
        · subst b
          exact Relation.EqvGen.refl a
        · exact Relation.EqvGen.rel a b hab
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm a b ih
    | trans a b z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans a b z ih₁ ih₂
  · intro h
    change Relation.EqvGen c.Linked x y
    induction h with
    | rel a b hab =>
        exact Relation.EqvGen.rel a b
          ((linked_iff_eq_or_adj_pairAdjacencyGraph c a b).mpr (Or.inr hab))
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm a b ih
    | trans a b z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans a b z ih₁ ih₂

/-- Existing relatedness is actual finite-walk reachability in the strict
pair-adjacency graph. -/
theorem related_iff_reachable_pairAdjacencyGraph
    {α : Type u} (c : ClosureSpace α) (x y : α) :
    c.Related x y ↔ c.toClosureOperator.pairAdjacencyGraph.Reachable x y := by
  let : Std.Symm c.toClosureOperator.pairAdjacencyGraph.Adj :=
    c.toClosureOperator.pairAdjacencyGraph.symm
  rw [related_iff_eqvGen_pairAdjacencyGraph,
    SimpleGraph.reachable_iff_reflTransGen, Relation.EqvGen.eqvGen_eq_reflTransGen]

/-- The support of the actual connected-component quotient point is the
existing component, without taking an additional closure. -/
theorem connectedComponent_pairAdjacencyGraph_supp_eq_component
    {α : Type u} (c : ClosureSpace α) (x : α) :
    (c.toClosureOperator.pairAdjacencyGraph.connectedComponentMk x).supp = c.component x := by
  ext y
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  change c.toClosureOperator.pairAdjacencyGraph.Reachable y x ↔ c.Related x y
  rw [SimpleGraph.reachable_comm]
  exact (related_iff_reachable_pairAdjacencyGraph c x y).symm

end ClosureSpace
