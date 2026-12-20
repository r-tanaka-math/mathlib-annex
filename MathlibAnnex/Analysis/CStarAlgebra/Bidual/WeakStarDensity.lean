/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.EnvelopingEquivalence

/-!
# Weak-star density of the actual canonical original-algebra copy

The existing all-state weak-star/WOT homeomorphism identifies the literal
bidual with the actual WOT closure of the original representation. This
gives density on the original carriers, without a boundedness premise or
a sequential replacement of the weak-star topology.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped CStarAlgebra
noncomputable section

open Set Topology
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The canonical image is dense for the actual weak-star topology of
the literal Banach bidual. No nontriviality or unit is required. -/
theorem denseRange_weakStarCanonical :
    DenseRange (fun a : A => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A a)) := by
  let e := bidualEnvelopingWeakStarEquiv (A := A)
  let j : A → WeakDual ℂ (StrongDual ℂ A) := fun a =>
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a)
  let f : WeakDual ℂ (StrongDual ℂ A) →
      UniversalHilbertSpace A →WOT[ℂ] UniversalHilbertSpace A := fun F => (e F).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have himage : f '' Set.range j =
      ContinuousLinearMapWOT.ofCLM '' Set.range (universalRepresentation (A := A)) := by
    apply Set.ext
    intro T
    constructor
    · rintro ⟨y, ⟨a, hy⟩, ha⟩
      subst y
      refine ⟨universalRepresentation (A := A) a, ⟨a, rfl⟩, ?_⟩
      rw [← ContinuousLinearMapWOT.ofCLM_toCLM (f (j a))] at ha
      dsimp only [f, e, j] at ha
      rw [bidualEnvelopingWeakStarEquiv_apply, bidualEnvelopingEquiv_apply_coe] at ha
      change ContinuousLinearMapWOT.ofCLM (extension (universalRepresentation (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A a)) = T at ha
      rw [extension_canonical] at ha
      exact ha
    · rintro ⟨y, ⟨a, hy⟩, ha⟩
      subst y
      refine ⟨j a, ⟨a, rfl⟩, ?_⟩
      rw [← ContinuousLinearMapWOT.ofCLM_toCLM (f (j a))]
      dsimp only [f, e, j]
      rw [bidualEnvelopingWeakStarEquiv_apply, bidualEnvelopingEquiv_apply_coe]
      change ContinuousLinearMapWOT.ofCLM (extension (universalRepresentation (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A a)) = T
      rw [extension_canonical]
      exact ha
  intro F
  change F ∈ closure (Set.range j)
  rw [hf.closure_eq_preimage_closure_image, Set.mem_preimage, himage]
  simpa only [f, ContinuousLinearMapWOT.ofCLM_toCLM] using
    ((mem_envelopingVonNeumannAlgebra_iff_mem_wotClosure (e F).val.toCLM).mp
      (e F).property)

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
