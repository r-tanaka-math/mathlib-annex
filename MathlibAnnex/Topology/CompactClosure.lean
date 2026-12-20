/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-!
# Recovering a locally compact Hausdorff topology from compact closed sets

The closure which closes relatively compact sets in the ordinary topology and
sends all remaining sets to the whole carrier determines the original LCH
topology.  Recovery uses the same given equivalence and its actual inverse.
The compact/noncompact distinction is proved using a cover of a compact
Hausdorff space by two proper compact subsets; no false identification with the
original topology in the noncompact case is made.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set

namespace MathlibAnnex.Topology

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def compactClosure (E : Set X) : Set X :=
  if IsCompact (closure E) then closure E else univ

theorem compactClosure_of_isCompact_closure {E : Set X}
    (hE : IsCompact (closure E)) : compactClosure E = closure E := by
  simp only [compactClosure, if_pos hE]

theorem compactClosure_of_not_isCompact_closure {E : Set X}
    (hE : ¬ IsCompact (closure E)) : compactClosure E = univ := by
  simp only [compactClosure, if_neg hE]

@[simp] theorem compactClosure_univ : compactClosure (univ : Set X) = univ := by
  simp [compactClosure]

@[simp] theorem compactClosure_empty : compactClosure (∅ : Set X) = ∅ := by
  simp [compactClosure]

theorem compactClosure_eq_self_iff [T2Space X] (E : Set X) :
    compactClosure E = E ↔ IsCompact E ∨ E = univ := by
  constructor
  · intro h
    by_cases hE : IsCompact (closure E)
    · left
      rw [compactClosure_of_isCompact_closure hE] at h
      exact h ▸ hE
    · right
      exact h.symm.trans (compactClosure_of_not_isCompact_closure hE)
  · rintro (hE | rfl)
    · simp only [compactClosure, hE.isClosed.closure_eq, if_pos hE]
    · exact compactClosure_univ

theorem compactClosure_union [T2Space X] (E F : Set X) :
    compactClosure (E ∪ F) = compactClosure E ∪ compactClosure F := by
  have hiff : IsCompact (closure E ∪ closure F) ↔
      IsCompact (closure E) ∧ IsCompact (closure F) := by
    constructor
    · intro h
      exact ⟨h.of_isClosed_subset isClosed_closure subset_union_left,
        h.of_isClosed_subset isClosed_closure subset_union_right⟩
    · rintro ⟨hE, hF⟩
      exact hE.union hF
  by_cases hE : IsCompact (closure E) <;>
    by_cases hF : IsCompact (closure F) <;>
    simp [compactClosure, closure_union, hiff, hE, hF]

/-- The exact image-closure equation for a prescribed underlying equivalence. -/
def PreservesCompactClosure (e : X ≃ Y) : Prop :=
  ∀ E : Set X, e '' compactClosure E = compactClosure (e '' E)

theorem PreservesCompactClosure.symm {e : X ≃ Y}
    (he : PreservesCompactClosure e) : PreservesCompactClosure e.symm := by
  intro E
  have h := congrArg (fun S => e.symm '' S) (he (e.symm '' E))
  simpa only [Equiv.symm_image_image, Equiv.image_symm_image] using h.symm

theorem PreservesCompactClosure.image_isCompact_of_ne_univ
    [T2Space X] [T2Space Y] {e : X ≃ Y}
    (he : PreservesCompactClosure e) {K : Set X}
    (hK : IsCompact K) (hne : K ≠ univ) : IsCompact (e '' K) := by
  have hfix : compactClosure (e '' K) = e '' K := by
    rw [← he K, (compactClosure_eq_self_iff K).2 (Or.inl hK)]
  rcases (compactClosure_eq_self_iff (e '' K)).1 hfix with h | h
  · exact h
  · exfalso
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    have hx : e x ∈ e '' K := by rw [h]; trivial
    obtain ⟨y, hy, hyx⟩ := hx
    exact e.injective hyx ▸ hy

/-- Compactness of the whole space is recognized intrinsically. Two disjoint
nonempty open sets give a cover by two proper compact closed subsets. -/
theorem PreservesCompactClosure.isCompact_univ
    [T2Space X] [T2Space Y] [Nontrivial X] {e : X ≃ Y}
    (he : PreservesCompactClosure e) (hX : IsCompact (univ : Set X)) :
    IsCompact (univ : Set Y) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  have hUc : IsCompact Uᶜ := hX.of_isClosed_subset hU.isClosed_compl (subset_univ _)
  have hVc : IsCompact Vᶜ := hX.of_isClosed_subset hV.isClosed_compl (subset_univ _)
  have hUn : Uᶜ ≠ univ := by
    intro h
    have hx : x ∈ Uᶜ := by rw [h]; trivial
    exact hx hxU
  have hVn : Vᶜ ≠ univ := by
    intro h
    have hy : y ∈ Vᶜ := by rw [h]; trivial
    exact hy hyV
  have hcover : Uᶜ ∪ Vᶜ = univ := by
    rw [← compl_inter, (Set.disjoint_iff_inter_eq_empty.mp hUV), compl_empty]
  have hcover' : e '' Uᶜ ∪ e '' Vᶜ = univ := by
    rw [← image_union, hcover]
    simpa only [image_univ] using e.surjective.range_eq
  rw [← hcover']
  exact (he.image_isCompact_of_ne_univ hUc hUn).union
    (he.image_isCompact_of_ne_univ hVc hVn)

theorem PreservesCompactClosure.image_isCompact
    [T2Space X] [T2Space Y] [Nontrivial X] {e : X ≃ Y}
    (he : PreservesCompactClosure e) {K : Set X} (hK : IsCompact K) :
    IsCompact (e '' K) := by
  by_cases hKtop : K = univ
  · subst K
    simpa only [image_univ, e.surjective.range_eq] using he.isCompact_univ hK
  · exact he.image_isCompact_of_ne_univ hK hKtop

theorem PreservesCompactClosure.isCompact_image_iff
    [T2Space X] [T2Space Y] [Nontrivial X] [Nontrivial Y] {e : X ≃ Y}
    (he : PreservesCompactClosure e) (K : Set X) :
    IsCompact (e '' K) ↔ IsCompact K := by
  constructor
  · intro hK
    simpa only [Equiv.symm_image_image] using he.symm.image_isCompact hK
  · exact he.image_isCompact

/-- The compact-test proof of continuity. This lemma records the actual use of
the Hausdorff k-space criterion, rather than assuming continuity of restrictions. -/
theorem continuous_of_compact_images
    [T2Space X] [T2Space Y] [CompactlyGeneratedSpace X]
    (e : X ≃ Y)
    (hforward : ∀ K : Set X, IsCompact K → IsCompact (e '' K))
    (hbackward : ∀ K : Set Y, IsCompact K → IsCompact (e.symm '' K)) :
    Continuous e := by
  apply continuous_iff_isClosed.2
  intro F hF
  apply CompactlyGeneratedSpace.isClosed
  intro K hK
  have himage : IsCompact (e '' K) := hforward K hK
  have hcut : IsCompact (F ∩ e '' K) :=
    himage.of_isClosed_subset (hF.inter himage.isClosed) inter_subset_right
  have hpre : IsCompact (e.symm '' (F ∩ e '' K)) := hbackward _ hcut
  have heq : e.symm '' (F ∩ e '' K) = e ⁻¹' F ∩ K := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyF, z, hzK, rfl⟩, rfl⟩
      simpa only [Equiv.symm_apply_apply, mem_inter_iff, mem_preimage] using! And.intro hyF hzK
    · rintro ⟨hxF, hxK⟩
      exact ⟨e x, ⟨hxF, ⟨x, hxK, rfl⟩⟩, e.symm_apply_apply x⟩
  exact heq ▸ hpre.isClosed

/-- Compactness-preserving equivalences between LCH spaces are homeomorphisms.
Both continuity proofs use the same given equivalence and inverse. -/
def homeomorphOfCompactImages
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (e : X ≃ Y)
    (hforward : ∀ K : Set X, IsCompact K → IsCompact (e '' K))
    (hbackward : ∀ K : Set Y, IsCompact K → IsCompact (e.symm '' K)) : X ≃ₜ Y where
  toEquiv := e
  continuous_toFun := continuous_of_compact_images e hforward hbackward
  continuous_invFun := continuous_of_compact_images e.symm hbackward hforward

/-- Exact recovery of the original topology from compact closure, including
empty and one-point carriers. -/
def homeomorphOfCompactClosure
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (e : X ≃ Y) (he : PreservesCompactClosure e) : X ≃ₜ Y := by
  classical
  by_cases hsub : Subsingleton X
  · letI : Subsingleton X := hsub
    letI : Subsingleton Y := ⟨fun y z => e.symm.injective (Subsingleton.elim _ _)⟩
    exact { toEquiv := e
            continuous_toFun := continuous_of_discreteTopology
            continuous_invFun := continuous_of_discreteTopology }
  · letI : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    letI : Nontrivial Y := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      exact ⟨⟨e x, e y, fun h => hxy (e.injective h)⟩⟩
    exact homeomorphOfCompactImages e
      (fun _ hK => he.image_isCompact hK)
      (fun _ hK => he.symm.image_isCompact hK)

@[simp] theorem homeomorphOfCompactClosure_apply
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (e : X ≃ Y) (he : PreservesCompactClosure e) (x : X) :
    homeomorphOfCompactClosure e he x = e x := by
  classical
  unfold homeomorphOfCompactClosure
  split <;> rfl

@[simp] theorem homeomorphOfCompactClosure_symm_apply
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (e : X ≃ Y) (he : PreservesCompactClosure e) (y : Y) :
    (homeomorphOfCompactClosure e he).symm y = e.symm y := by
  classical
  unfold homeomorphOfCompactClosure
  split <;> rfl

/-- On every compact subset, the recovered homeomorphism is literally the
restriction of the prescribed map. -/
def compactRestrictionHomeomorph
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (e : X ≃ Y) (he : PreservesCompactClosure e) (K : Set X) (_hK : IsCompact K) :
    K ≃ₜ e '' K := by
  have hset : (homeomorphOfCompactClosure e he) '' K = e '' K := by
    ext y
    simp only [mem_image, homeomorphOfCompactClosure_apply]
  exact ((homeomorphOfCompactClosure e he).image K).trans (Homeomorph.setCongr hset)

end MathlibAnnex.Topology
