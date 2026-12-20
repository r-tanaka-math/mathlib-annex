/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuous selection between two disjoint branches

A continuous pointwise choice between two continuous, everywhere distinct
maps is constant as a choice on a preconnected domain. Applied to identity
and a fixed-point-free involution, independent orbit switches reduce to one
global switch. No discreteness or measurability assumption is substituted
for continuity.
-/

set_option autoImplicit false

universe u v
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [PreconnectedSpace X]
variable [TopologicalSpace Y] [T2Space Y]

namespace Continuous

theorem eq_or_eq_of_forall_eq_or_eq
    (f g h : X → Y) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hne : ∀ x, f x ≠ g x) (hchoice : ∀ x, h x = f x ∨ h x = g x) :
    h = f ∨ h = g := by
  have hcover : (Set.univ : Set X) ⊆ {x | h x = f x} ∪ {x | h x = g x} := by
    intro x _
    exact hchoice x
  have hdisj : (Set.univ : Set X) ∩ ({x | h x = f x} ∩ {x | h x = g x}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_, hxf, hxg⟩
    exact hne x (hxf.symm.trans hxg)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ)
      {x | h x = f x} {x | h x = g x}
      (isClosed_eq hh hf) (isClosed_eq hh hg) hcover hdisj with hleft | hright
  · exact Or.inl (funext fun x => hleft (Set.mem_univ x))
  · exact Or.inr (funext fun x => hright (Set.mem_univ x))

end Continuous
