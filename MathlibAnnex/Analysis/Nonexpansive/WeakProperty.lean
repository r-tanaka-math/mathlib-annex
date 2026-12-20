/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proofs accompanying §§1–2 of the Exact Mathematics FPP article v1.
-/
import MathlibAnnex.Analysis.Nonexpansive.GeometricFixedPoint

/-! # Weak fixed-point property and numerical radii on the minimal set -/

open Filter Topology
namespace MathlibAnnex.Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The weak fixed-point property. Weak compactness is a domain condition. -/
def HasWeakNonexpansiveFixedPointProperty (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  ∀ C : Set X, C.Nonempty → WeaklyCompact C → Convex ℝ C →
    ∀ f : C → C, NonexpansiveOn C f → ∃ x : C, f x = x

theorem HasNonexpansiveFixedPointProperty.weak (hX : HasNonexpansiveFixedPointProperty X) :
    HasWeakNonexpansiveFixedPointProperty X :=
  fun C hn hw hc => hX C hn hw.isClosed hw.isBounded hc

theorem HasSmallSliceProperty.weak_fixedPointProperty [CompleteSpace X]
    (hX : HasSmallSliceProperty X) : HasWeakNonexpansiveFixedPointProperty X :=
  fun C hn hw hc f hf => exists_fixedPoint_of_hasSmallSliceProperty hX C hn hw hc f
    ((nonexpansiveOn_iff_lipschitzWith_one C f).mp hf)

/-- The numerical asymptotic radius in §2.1. The sublevel-set proof of
`diametral` gives the stronger ordinary convergence used here. -/
theorem WeakNormalizedData.limsup_norm_sub_eq_one
    (D : WeakNormalizedData (X := X)) (u : ℕ → D.carrier)
    (hu : Tendsto (fun n => ‖(D.selfMap (u n) : X) - u n‖) atTop (𝓝 0)) (z : D.carrier) :
    limsup (fun n => ‖(z : X) - u n‖) atTop = 1 := by
  simpa only [norm_sub_rev (z : X)] using (D.diametral u hu z).limsup_eq

/-- The radius about any point equals the diameter. -/
theorem WeakNormalizedData.iSup_norm_sub_eq_one [CompleteSpace X]
    (D : WeakNormalizedData (X := X)) (z : D.carrier) :
    (⨆ w : D.carrier, ‖(z : X) - w‖) = 1 := by
  let : Nonempty D.carrier := D.nonempty.to_subtype
  have hb : BddAbove (Set.range fun w : D.carrier => ‖(z : X) - w‖) := by
    exact ⟨1, by rintro _ ⟨w, rfl⟩; exact D.norm_sub_le_one z w⟩
  refine le_antisymm (ciSup_le (D.norm_sub_le_one z)) ?_
  have ht := D.diametral D.terminal
    (terminalSequence_defect_tendsto D.closed D.convex D.selfMap D.nonexpansive
      D.norm_sub_le_one D.anchor.x) z
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  rw [norm_sub_rev]
  exact le_ciSup hb (D.terminal n)

end MathlibAnnex.Nonexpansive
