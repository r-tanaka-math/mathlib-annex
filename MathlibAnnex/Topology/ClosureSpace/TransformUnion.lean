/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Topology.ClosureSpace.Transforms

/-!
# Union formulas for the G- and P-transforms

The G-points are the existing quotient by finite chains. Their actual ambient
sets identify them with the family of components. P-points retain their
existing subtype carrier. All formulas concern `ClosureSpace`, including its
empty-preservation axiom; no such axiom is imposed on raw closure operators.
-/

set_option autoImplicit false
noncomputable section
open Set

universe u

namespace ClosureSpace

variable {α : Type u}

/-- The actual component represented by a G-point. -/
def gPointCarrier (c : ClosureSpace α) : c.GPoint → Set α :=
  Quotient.lift c.component (fun _ _ h => c.component_eq_of_related h)

@[simp]
theorem gPointCarrier_toGPoint (c : ClosureSpace α) (x : α) :
    c.gPointCarrier (c.toGPoint x) = c.component x := rfl

theorem gPointCarrier_mem_range (c : ClosureSpace α) (p : c.GPoint) :
    c.gPointCarrier p ∈ Set.range c.component := by
  induction p using Quotient.inductionOn with
  | h x => exact ⟨x, rfl⟩

theorem gPointCarrier_injective (c : ClosureSpace α) :
    Function.Injective c.gPointCarrier := by
  intro p q
  induction p using Quotient.inductionOn with
  | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
      intro h
      change c.component x = c.component y at h
      have hx : x ∈ c.component y := h ▸ c.mem_component x
      exact Quotient.sound (c.related_symm hx)

theorem range_gPointCarrier (c : ClosureSpace α) :
    Set.range c.gPointCarrier = Set.range c.component := by
  ext s
  constructor
  · rintro ⟨p, rfl⟩
    exact c.gPointCarrier_mem_range p
  · rintro ⟨x, rfl⟩
    exact ⟨c.toGPoint x, rfl⟩

/-- Identify the existing quotient with the literal family of component sets. -/
def gPointEquivComponentFamily (c : ClosureSpace α) :
    c.GPoint ≃ {s : Set α // s ∈ Set.range c.component} :=
  Equiv.ofBijective (fun p => ⟨c.gPointCarrier p, c.gPointCarrier_mem_range p⟩)
    ⟨fun _ _ h => c.gPointCarrier_injective (congrArg Subtype.val h), by
      rintro ⟨s, x, rfl⟩
      exact ⟨c.toGPoint x, rfl⟩⟩

@[simp]
theorem gPointEquivComponentFamily_apply_val (c : ClosureSpace α) (p : c.GPoint) :
    (c.gPointEquivComponentFamily p).val = c.gPointCarrier p := rfl

@[simp]
theorem gPointCarrier_gPointEquivComponentFamily_symm (c : ClosureSpace α)
    (s : {s : Set α // s ∈ Set.range c.component}) :
    c.gPointCarrier (c.gPointEquivComponentFamily.symm s) = s.val :=
  congrArg Subtype.val (c.gPointEquivComponentFamily.apply_symm_apply s)

@[simp]
theorem delta_val_eq_closure_gPointCarrier (c : ClosureSpace α) (p : c.GPoint) :
    (c.delta p).val = c.closure (c.gPointCarrier p) := by
  induction p using Quotient.inductionOn with
  | h x => rfl

theorem preimage_toPPoint_subset_iUnion (c : ClosureSpace α) (T : Set c.PPoint) :
    c.toPPoint ⁻¹' T ⊆ ⋃ p ∈ T, p.val := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨c.toPPoint x,
    Set.mem_iUnion.2 ⟨hx, c.mem_componentClosure x⟩⟩

theorem iUnion_pPoint_subset_closure_preimage (c : ClosureSpace α)
    (T : Set c.PPoint) :
    (⋃ p ∈ T, p.val) ⊆ c.closure (c.toPPoint ⁻¹' T) := by
  intro x hx
  rcases Set.mem_iUnion.1 hx with ⟨p, hx⟩
  rcases Set.mem_iUnion.1 hx with ⟨hp, hxp⟩
  rcases p with ⟨s, y, rfl⟩
  exact c.closure_mono (c.component_subset_preimage_toPPoint T hp) hxp

/-- Closing the defining point-preimage equals closing the literal union of
all selected P-sets, including the empty family. -/
theorem closure_preimage_toPPoint_eq_closure_iUnion
    (c : ClosureSpace α) (T : Set c.PPoint) :
    c.closure (c.toPPoint ⁻¹' T) = c.closure (⋃ p ∈ T, p.val) := by
  exact Set.Subset.antisymm
    (c.closure_mono (c.preimage_toPPoint_subset_iUnion T))
    (c.closure_min (c.iUnion_pPoint_subset_closure_preimage T)
      (c.isClosed_closure _))

/-- The P-transform union formula on the original P-point subtype. -/
theorem pTransform_closure_eq_setOf_subset_closure_iUnion
    (c : ClosureSpace α) (T : Set c.PPoint) :
    c.pTransform.closure T = {p | p.val ⊆ c.closure (⋃ q ∈ T, q.val)} := by
  change {p : c.PPoint | p.val ⊆ c.closure (c.toPPoint ⁻¹' T)} = _
  rw [c.closure_preimage_toPPoint_eq_closure_iUnion]

/-- Closing a union of closed components is the same as closing the union
of the components themselves. Repeated component closures are allowed. -/
theorem closure_iUnion_delta_image (c : ClosureSpace α) (S : Set c.GPoint) :
    c.closure (⋃ q ∈ c.delta '' S, q.val) =
      c.closure (⋃ p ∈ S, c.gPointCarrier p) := by
  apply Set.Subset.antisymm
  · apply c.closure_min _ (c.isClosed_closure _)
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨q, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨⟨p, hp, rfl⟩, hxp⟩
    rw [c.delta_val_eq_closure_gPointCarrier] at hxp
    exact c.closure_mono
      (fun y hy => Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, hy⟩⟩) hxp
  · apply c.closure_mono
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨p, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hp, hxp⟩
    refine Set.mem_iUnion.2 ⟨c.delta p, Set.mem_iUnion.2 ⟨⟨p, hp, rfl⟩, ?_⟩⟩
    rw [c.delta_val_eq_closure_gPointCarrier]
    exact c.subset_closure _ hxp

/-- The G-transform union formula uses the actual component, rather than
silently identifying distinct components with equal closures. -/
theorem gTransform_closure_eq_setOf_subset_closure_iUnion
    (c : ClosureSpace α) (S : Set c.GPoint) :
    c.gTransform.closure S =
      {p | c.gPointCarrier p ⊆ c.closure (⋃ q ∈ S, c.gPointCarrier q)} := by
  ext p
  rw [c.gTransform_closure, c.pTransform_closure_eq_setOf_subset_closure_iUnion]
  change ((c.delta p).val ⊆ c.closure (⋃ q ∈ c.delta '' S, q.val)) ↔ _
  rw [c.delta_val_eq_closure_gPointCarrier, c.closure_iUnion_delta_image]
  exact ⟨fun h => (c.subset_closure _).trans h,
    fun h => c.closure_min h (c.isClosed_closure _)⟩

/-- Literal family form of the G-union formula, with the actual quotient-to-set
equivalence retained. -/
theorem image_gPointEquivComponentFamily_gTransform_closure
    (c : ClosureSpace α) (S : Set c.GPoint) :
    c.gPointEquivComponentFamily '' c.gTransform.closure S =
      {C | C.val ⊆ c.closure
        (⋃ D ∈ c.gPointEquivComponentFamily '' S, D.val)} := by
  have hunion : (⋃ D ∈ c.gPointEquivComponentFamily '' S, D.val) =
      ⋃ q ∈ S, c.gPointCarrier q := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨D, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨⟨p, hp, rfl⟩, hxp⟩
      exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, hxp⟩⟩
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨p, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨hp, hxp⟩
      exact Set.mem_iUnion.2 ⟨c.gPointEquivComponentFamily p,
        Set.mem_iUnion.2 ⟨⟨p, hp, rfl⟩, hxp⟩⟩
  rw [hunion, c.gTransform_closure_eq_setOf_subset_closure_iUnion]
  ext C
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hC
    refine ⟨c.gPointEquivComponentFamily.symm C, ?_,
      c.gPointEquivComponentFamily.apply_symm_apply C⟩
    simpa only [Set.mem_setOf_eq, c.gPointCarrier_gPointEquivComponentFamily_symm] using hC

end ClosureSpace
