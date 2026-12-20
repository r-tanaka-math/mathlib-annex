/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterSpaceEquiv
import Mathlib.Topology.Compactness.Compact

/-! # Exhaustion of maximal filters by a compact norming family -/

set_option autoImplicit false
noncomputable section
open Set

namespace NormedSpace.MaximalBirkhoffJamesFilter

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
variable {X : Type v} [TopologicalSpace X]

/-- A family of actual maximal filters is exhaustive when every nonzero
element has a nonempty compact closed set of norming parameters. The proof
uses the actual upper-set and directedness laws; exhaustion is not a premise. -/
theorem surjective_of_compact_norming_sets
    (F : X → MaximalBirkhoffJamesFilter ℂ E)
    (hne : ∀ a : E, a ≠ 0 → ({x | a ∈ (F x : Set E)} : Set X).Nonempty)
    (hcompact : ∀ a : E, a ≠ 0 → IsCompact {x | a ∈ (F x : Set E)})
    (hclosed : ∀ a : E, IsClosed {x | a ∈ (F x : Set E)}) :
    Function.Surjective F := by
  classical
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  intro U
  let I := {a : E // a ∈ U ∧ a ≠ 0}
  obtain ⟨a₀, ha₀U, ha₀⟩ := U.isMaximal.exists_ne_zero ℂ
  letI : Nonempty I := ⟨⟨a₀, ha₀U, ha₀⟩⟩
  let N : I → Set X := fun a => {x | a.val ∈ (F x : Set E)}
  have hdir : Directed (· ⊇ ·) N := by
    intro a b
    obtain ⟨c, hcU, hca, hcb⟩ := U.isFilter.directed ℂ a.property.1 b.property.1
    have hc : c ≠ 0 := by
      intro hc0
      have hself : BirkhoffJamesOrthogonal ℂ a.val a.val := by
        apply hca
        rw [hc0, birkhoffJamesOrthogonalSet_zero]
        trivial
      exact a.property.2 ((birkhoffJamesOrthogonal_self_iff (𝕜 := ℂ) a.val).1 hself)
    refine ⟨⟨c, hcU, hc⟩, ?_, ?_⟩
    · intro x hx
      exact (F x).isFilter.mem_of_subset ℂ hca hx
    · intro x hx
      exact (F x).isFilter.mem_of_subset ℂ hcb hx
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    N hdir (fun a => hne a.val a.property.2)
    (fun a => hcompact a.val a.property.2) (fun a => hclosed a.val)
  refine ⟨x, ?_⟩
  symm
  apply subset_iff_eq.mp
  intro a ha
  by_cases ha0 : a = 0
  · simpa only [ha0] using! (F x).zero_mem
  · exact Set.mem_iInter.mp hx (⟨a, ha, ha0⟩ : I)

end NormedSpace.MaximalBirkhoffJamesFilter
