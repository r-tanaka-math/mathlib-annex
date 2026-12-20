/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Topology.ClosureSpace.HullKernel

/-!
# The raw hull-kernel closure operator

The hull-kernel construction is extensive, monotone, and idempotent for every
family of subsets. It need not preserve the empty set: the empty closure consists
precisely of the members equal to the ambient universe. The hypothesis excluding
that member is used only to compare with the existing `HullKernel.space`.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace ClosureSpace.HullKernel

variable {α : Type u}

/-- The hull-kernel closure operator, with no empty-set preservation hypothesis. -/
def closureOperator (F : Set (Set α)) : ClosureOperator (Set F) :=
  ClosureOperator.mk'
    (fun s => hull F (kernel F s))
    (by
      intro s t hst
      exact hull_antitone F (kernel_antitone F hst))
    (subset_hull_kernel F)
    (by
      intro s
      rw [kernel_hull_kernel])

@[simp]
theorem closureOperator_apply (F : Set (Set α)) (s : Set F) :
    closureOperator F s = hull F (kernel F s) := rfl

@[simp]
theorem mem_closureOperator (F : Set (Set α)) (s : Set F) (I : F) :
    I ∈ closureOperator F s ↔ kernel F s ⊆ I.val := Iff.rfl

/-- Passing to the raw closure leaves the intersection unchanged, also at `s = ∅`. -/
@[simp]
theorem kernel_closureOperator (F : Set (Set α)) (s : Set F) :
    kernel F (closureOperator F s) = kernel F s :=
  kernel_hull_kernel F s

/-- Equality of raw closures is exactly equality of their intersections. -/
theorem closureOperator_eq_iff_kernel_eq (F : Set (Set α)) (s t : Set F) :
    closureOperator F s = closureOperator F t ↔ kernel F s = kernel F t := by
  constructor
  · intro h
    have hk := congrArg (kernel F) h
    simpa only [kernel_closureOperator] using hk
  · intro h
    change hull F (kernel F s) = hull F (kernel F t)
    rw [h]

/-- The empty closure records the ambient universe if it is a member of the family. -/
@[simp]
theorem closureOperator_empty (F : Set (Set α)) :
    closureOperator F ∅ = {I : F | I.val = Set.univ} := by
  apply Set.ext
  intro I
  change (kernel F ∅ ⊆ I.val) ↔ I.val = Set.univ
  rw [kernel_empty]
  constructor
  · intro hI
    exact Set.Subset.antisymm (Set.subset_univ _) hI
  · intro hI
    simpa only [hI] using (show (Set.univ : Set α) ⊆ Set.univ from fun _ hx => hx)

/-- The existing empty-preserving space has this raw operator as its underlying operator. -/
@[simp]
theorem space_toClosureOperator (F : Set (Set α)) (hF : Set.univ ∉ F) :
    (space F hF).toClosureOperator = closureOperator F := rfl

end ClosureSpace.HullKernel
