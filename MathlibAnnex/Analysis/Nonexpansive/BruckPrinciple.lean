/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proof for the weakly compact case of Bruck (1974), Theorem 1.
DOI 10.2140/pjm.1974.53.59. See also the FPP article v1, §8.3.
-/
import MathlibAnnex.Analysis.Nonexpansive.BruckOrbit
import Mathlib.Order.Zorn

/-!
# Bruck's retraction principle

We prove a sufficient condition for a retraction, adapted from the compact
case of Bruck (1974), Theorem 3(a), condition (FP)′, p. 60. This is used
in the proof of Theorem 1. A partial assignment in the graph of
a nonexpansive map is required to take values in the target `H`. For a chain
of such assignments we use compactness of the maps realizing the assignments,
without assuming any closedness of `H`.
-/

open Set

namespace MathlibAnnex.Nonexpansive

open WeakSelfMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- If each point can be moved into `H` by a nonexpansive selfmap fixing
`H` pointwise, a single such map moves all points into `H`. -/
theorem exists_retraction_of_orbits (hw : WeaklyCompact C) (H : Set C)
    (horb : ∀ x : C, ∃ f : C → C, LipschitzWith 1 f ∧
      (∀ y ∈ H, f y = y) ∧ f x ∈ H) :
    ∃ r : C → C, LipschitzWith 1 r ∧ (∀ y ∈ H, r y = y) ∧ ∀ x, r x ∈ H := by
  let : T2Space (WeakCarrier C) := weakCarrierT2Space C
  let S := {g : WeakSelfMap C | LipschitzWith 1 (toNorm g) ∧ ∀ y ∈ H, toNorm g y = y}
  let R (A : Set (C × H)) :=
    S ∩ {g : WeakSelfMap C | ∀ p ∈ A, g p.1 = normToWeak C p.2.val}
  have hR (A : Set (C × H)) : IsCompact (R A) := by
    apply (isCompact_fixingMaps hw H).inter_right
    simp only [ofPred_forall]
    exact isClosed_biInter fun p _ => isClosed_eq (continuous_apply p.1) continuous_const
  have hanti : Antitone R := by
    intro A B hAB g hg
    exact ⟨hg.1, fun p hp => hg.2 p (hAB hp)⟩
  let P := {A | (R A).Nonempty}
  have h0 : ∅ ∈ P := by
    refine ⟨ofNorm id, ?_, fun p hp => False.elim hp⟩
    simp only [S, mem_ofPred_eq, toNorm_ofNorm]
    exact ⟨LipschitzWith.id, fun _ _ => rfl⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc hne
    let : Nonempty c := hne.to_subtype
    have hd : Directed (· ⊇ ·) (fun s : c => R s.val) := by
      intro A B
      obtain ⟨D, hD, hAD, hBD⟩ := hcc.directedOn _ A.prop _ B.prop
      exact ⟨⟨D, hD⟩, hanti hAD, hanti hBD⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun s : c => R s.val) hd (fun s => hc s.prop) (fun s => hR s.val)
      (fun s => (hR s.val).isClosed)
    obtain ⟨A, hA⟩ := hne
    refine ⟨⋃₀ c, ⟨g, (mem_iInter.mp hg ⟨A, hA⟩).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    intro p hp
    obtain ⟨B, hB, hpB⟩ := mem_sUnion.mp hp
    exact (mem_iInter.mp hg ⟨B, hB⟩).2 p hpB
  obtain ⟨A, -, ⟨g, ⟨hg, hgfix⟩, hgA⟩, hmax⟩ := zorn_subset_nonempty P hchain ∅ h0
  refine ⟨toNorm g, hg, hgfix, fun x => ?_⟩
  obtain ⟨f, hf, hffix, hx⟩ := horb (toNorm g x)
  let q : C × H := (x, ⟨f (toNorm g x), hx⟩)
  have hnew : insert q A ∈ P := by
    refine ⟨ofNorm (f ∘ toNorm g), ?_, ?_⟩
    · simp only [S, mem_ofPred_eq, toNorm_ofNorm]
      refine ⟨by simpa using hf.comp hg, fun y hy => ?_⟩
      rw [Function.comp_apply, hgfix y hy, hffix y hy]
    · intro p hp
      rcases hp with rfl | hp
      · rfl
      · have he : toNorm g p.1 = p.2.val := by
          rw [toNorm, hgA p hp, Equiv.symm_apply_apply]
        rw [ofNorm, Function.comp_apply, he, hffix _ p.2.prop]
  have hq : q ∈ A := hmax hnew (subset_insert q A) (mem_insert q A)
  have he : toNorm g q.1 = q.2.val := by
    rw [toNorm, hgA q hq, Equiv.symm_apply_apply]
  exact he.symm ▸ q.2.prop

end MathlibAnnex.Nonexpansive
