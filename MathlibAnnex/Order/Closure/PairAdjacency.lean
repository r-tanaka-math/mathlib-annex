/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Order.Closure.Equiv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Strict pair adjacency for raw closure operators

Two distinct points are adjacent when the closure of their pair contains a
third point. The closure operator need not preserve the empty set, and no
separation or nonemptiness assumption is imposed on its carrier. A prescribed
closure equivalence induces a graph isomorphism with exactly the same map and
inverse.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace ClosureOperator

/-- A pair fails to be closed exactly when its closure contains a point
different from both of its entries, including when the entries coincide. -/
theorem not_isClosed_pair_iff_exists_mem_ne
    {α : Type u} (c : ClosureOperator (Set α)) (x y : α) :
    ¬ c.IsClosed ({x, y} : Set α) ↔
      ∃ z : α, z ∈ c ({x, y} : Set α) ∧ z ≠ x ∧ z ≠ y := by
  rw [ClosureOperator.isClosed_iff_closure_le]
  change ¬ c ({x, y} : Set α) ⊆ ({x, y} : Set α) ↔ _
  simp only [Set.not_subset, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- The strict graph of pairs whose raw closure contains a third point. -/
def pairAdjacencyGraph
    {α : Type u} (c : ClosureOperator (Set α)) :
    SimpleGraph α where
  Adj x y := x ≠ y ∧ ∃ z : α, z ∈ c ({x, y} : Set α) ∧ z ≠ x ∧ z ≠ y
  symm := ⟨by
    intro x y h
    obtain ⟨hxy, z, hz, hzx, hzy⟩ := h
    refine ⟨hxy.symm, z, ?_, hzy, hzx⟩
    simpa only [Set.pair_comm] using hz⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph retains both the strict inequality and the actual third-point
witness in the raw pair closure. -/
theorem pairAdjacencyGraph_adj
    {α : Type u} (c : ClosureOperator (Set α)) (x y : α) :
    c.pairAdjacencyGraph.Adj x y ↔
      x ≠ y ∧ ∃ z : α, z ∈ c ({x, y} : Set α) ∧ z ≠ x ∧ z ≠ y :=
  Iff.rfl

namespace IsClosureEquiv

/-- The graph isomorphism induced by the supplied raw closure equivalence;
its underlying equivalence is the supplied `e`. -/
def pairAdjacencyGraphIso
    {α : Type u} {β : Type v}
    {c : ClosureOperator (Set α)} {d : ClosureOperator (Set β)}
    {e : α ≃ β} (he : ClosureOperator.IsClosureEquiv c d e) :
    c.pairAdjacencyGraph ≃g d.pairAdjacencyGraph where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    rw [pairAdjacencyGraph_adj, pairAdjacencyGraph_adj,
      ← not_isClosed_pair_iff_exists_mem_ne,
      ← not_isClosed_pair_iff_exists_mem_ne]
    have hclosed : d.IsClosed ({e x, e y} : Set β) ↔ c.IsClosed ({x, y} : Set α) := by
      simpa only [Set.image_pair] using he.isClosed_image_iff ({x, y} : Set α)
    exact and_congr (not_congr e.injective.eq_iff) (not_congr hclosed)

/-- The induced graph isomorphism has exactly the prescribed underlying
equivalence, and therefore exactly its prescribed inverse. -/
theorem pairAdjacencyGraphIso_toEquiv
    {α : Type u} {β : Type v}
    {c : ClosureOperator (Set α)} {d : ClosureOperator (Set β)}
    {e : α ≃ β} (he : ClosureOperator.IsClosureEquiv c d e) :
    he.pairAdjacencyGraphIso.toEquiv = e :=
  rfl

end IsClosureEquiv

end ClosureOperator
