/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Topology.CompactClosure

/-!
# The topology whose proper closed sets are compact

This is a genuine `TopologicalSpace`, defined on the same carrier as the
original Hausdorff space. Its closed sets are the original compact sets and
the whole space. For a carrier with at least two points, it is Hausdorff
exactly when the original space is compact. No identification with the
original topology is made in the noncompact case.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace MathlibAnnex.Topology

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

def compactClosedTopology : TopologicalSpace X :=
  TopologicalSpace.ofClosed {K : Set X | IsCompact K ∨ K = univ}
    (Or.inl isCompact_empty)
    (by
      intro S hS
      by_cases hproper : ∃ K ∈ S, K ≠ univ
      · obtain ⟨K, hKS, hKtop⟩ := hproper
        have hK : IsCompact K := (hS hKS).resolve_right hKtop
        have hclosed : IsClosed (⋂₀ S) := by
          apply isClosed_sInter
          intro L hLS
          rcases hS hLS with hL | rfl
          · exact hL.isClosed
          · exact isClosed_univ
        exact Or.inl (hK.of_isClosed_subset hclosed (sInter_subset_of_mem hKS))
      · right
        apply Set.eq_univ_of_forall
        intro x
        apply mem_sInter.2
        intro K hKS
        have hK : K = univ := by
          by_contra hK
          exact hproper ⟨K, hKS, hK⟩
        rw [hK]
        trivial)
    (by
      intro K hK L hL
      rcases hK with hK | rfl
      · rcases hL with hL | rfl
        · exact Or.inl (hK.union hL)
        · exact Or.inr (union_univ K)
      · exact Or.inr (univ_union L))

theorem isOpen_compactClosedTopology (U : Set X) :
    @IsOpen X (compactClosedTopology (X := X)) U ↔ IsCompact Uᶜ ∨ U = ∅ := by
  change (IsCompact Uᶜ ∨ Uᶜ = univ) ↔ _
  simp only [Set.compl_univ_iff]

theorem isClosed_compactClosedTopology (K : Set X) :
    @IsClosed X (compactClosedTopology (X := X)) K ↔ IsCompact K ∨ K = univ := by
  rw [← @isOpen_compl_iff X K (compactClosedTopology (X := X)),
    isOpen_compactClosedTopology, compl_compl, Set.compl_empty_iff]

theorem compactClosedTopology_eq_of_isCompact_univ
    (hX : IsCompact (univ : Set X)) :
    compactClosedTopology (X := X) = ‹TopologicalSpace X› := by
  apply TopologicalSpace.ext_iff_isClosed.2
  intro K
  rw [isClosed_compactClosedTopology]
  constructor
  · rintro (hK | rfl)
    · exact hK.isClosed
    · exact isClosed_univ
  · intro hK
    exact Or.inl (hX.of_isClosed_subset hK (subset_univ _))

/-- Literal Hausdorff detection for the actual compact-closed topology. -/
theorem t2Space_compactClosedTopology_iff [Nontrivial X] :
    @T2Space X (compactClosedTopology (X := X)) ↔ IsCompact (univ : Set X) := by
  constructor
  · intro hT
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
      @t2_separation X (compactClosedTopology (X := X)) hT x y hxy
    have hUc : IsCompact Uᶜ := ((isOpen_compactClosedTopology U).1 hU).resolve_right
      (fun h => by simpa only [h, mem_empty_iff_false] using hxU)
    have hVc : IsCompact Vᶜ := ((isOpen_compactClosedTopology V).1 hV).resolve_right
      (fun h => by simpa only [h, mem_empty_iff_false] using hyV)
    have hcover : Uᶜ ∪ Vᶜ = univ := by
      rw [← compl_inter, Set.disjoint_iff_inter_eq_empty.mp hUV, compl_empty]
    rw [← hcover]
    exact hUc.union hVc
  · intro hX
    rw [compactClosedTopology_eq_of_isCompact_univ hX]
    infer_instance

/-- Every two nonempty open sets in the noncompact case intersect. -/
theorem inter_nonempty_of_isOpen_compactClosedTopology
    (hX : ¬ IsCompact (univ : Set X)) {U V : Set X}
    (hU : @IsOpen X (compactClosedTopology (X := X)) U)
    (hV : @IsOpen X (compactClosedTopology (X := X)) V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) : (U ∩ V).Nonempty := by
  have hUc : IsCompact Uᶜ := ((isOpen_compactClosedTopology U).1 hU).resolve_right
    hUne.ne_empty
  have hVc : IsCompact Vᶜ := ((isOpen_compactClosedTopology V).1 hV).resolve_right
    hVne.ne_empty
  by_contra h
  have hempty : U ∩ V = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hcover : Uᶜ ∪ Vᶜ = univ := by rw [← compl_inter, hempty, compl_empty]
  exact hX (hcover ▸ hUc.union hVc)

/-- The genuine topological closure of the constructed topology is precisely
the compact/noncompact closure formula. -/
theorem closure_compactClosedTopology (E : Set X) :
    @closure X (compactClosedTopology (X := X)) E = compactClosure E := by
  have hnewClosed : @IsClosed X (compactClosedTopology (X := X)) (@closure X (compactClosedTopology (X := X)) E) := @isClosed_closure X (compactClosedTopology (X := X)) E
  have holdClosed : IsClosed (@closure X (compactClosedTopology (X := X)) E) := by
    rcases (isClosed_compactClosedTopology _).1 hnewClosed with hK | hK
    · exact hK.isClosed
    · rw [hK]
      exact isClosed_univ
  have hsubset : E ⊆ @closure X (compactClosedTopology (X := X)) E := @subset_closure X (compactClosedTopology (X := X)) E
  have hordinary : closure E ⊆ @closure X (compactClosedTopology (X := X)) E := closure_minimal hsubset holdClosed
  by_cases hE : IsCompact (closure E)
  · rw [compactClosure_of_isCompact_closure hE]
    apply Subset.antisymm _ hordinary
    exact @closure_minimal X (compactClosedTopology (X := X)) E (closure E) subset_closure
      ((isClosed_compactClosedTopology _).2 (Or.inl hE))
  · rw [compactClosure_of_not_isCompact_closure hE]
    rcases (isClosed_compactClosedTopology _).1 hnewClosed with hK | hK
    · exact (hE (hK.of_isClosed_subset isClosed_closure hordinary)).elim
    · exact hK

end MathlibAnnex.Topology
