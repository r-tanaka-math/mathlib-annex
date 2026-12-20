/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/CandidatePreparation.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references.
Updated declaration names and their uses in MathlibAnnex.
The tree construction uses only weak compactness of the invariant set.
-/
import MathlibAnnex.Analysis.Nonexpansive.WeakCompactDetector
import MathlibAnnex.Analysis.Nonexpansive.CandidateThreshold
import MathlibAnnex.Analysis.Nonexpansive.TailMaps
import MathlibAnnex.Analysis.Nonexpansive.TreeFrontier
import MathlibAnnex.Analysis.Nonexpansive.PrefixPredictionOutputs

namespace MathlibAnnex

/-!
# Preparing a candidate from the completed history

The actual compact prediction set and all ancestor displacement constants
are fixed before selecting a candidate map.  Their detector scale and
finite sum determine one tail threshold.  Every map in that tail then has
a detector and satisfies the ancestor displacement budget at every input.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace Nonexpansive

universe u v w

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [CompleteSpace X]

/-- Prepare one tail threshold from the existing finite frontier and its
earlier outputs.  The quantified candidate map and its input occur only
after that threshold has been selected.  The detector separates the
candidate output from every point of the actual compact prediction set,
including its prescribed dense prefix.

Each ancestor constant is obtained from its `Generated` derivation.  The
same threshold controls their total displacement; no additional geometric
assumption or assumed candidate-selection law is used. -/
theorem exists_prepared_candidate_threshold
    (D : WeakNormalizedData (X := X)) (F : TreeFrontier D.carrier)
    {I : Type v} {A : Type w} [Fintype I] [Fintype A]
    (parent : I → Fin F.size) (y : I → D.carrier)
    (b : ℕ → D.carrier) (U : Ultrafilter ℕ) (k : ℕ)
    (G : A → D.carrier → D.carrier)
    (hG : ∀ a, Generated D.closed D.convex D.selfMap D.nonexpansive (G a))
    {e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g : D.carrier → D.carrier,
      g ∈ tailFamily D.closed D.convex D.selfMap D.nonexpansive m →
      Generated D.closed D.convex D.selfMap D.nonexpansive g ∧
        ∀ x : D.carrier, ∃ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
          (∀ z ∈ Prediction.Prefix.detectorSet F.convex F.map F.evaluate
            parent y D.weak_compact b U D.z k,
            1 - e ≤ f ((g x : X) - z)) ∧
          (∑ a, ‖(G a (g x) : X) - (g x : X)‖) ≤ e := by
  classical
  have hconstants : ∀ a : A, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : D.carrier,
      ‖(G a x : X) - (x : X)‖ ≤ c * ‖(D.selfMap x : X) - (x : X)‖ :=
    fun a => generated_displacement (hG a)
  choose c hc hdisplacement using hconstants
  have hnonempty := Prediction.Prefix.detectorSet_nonempty
    F.convex F.map F.evaluate parent y D.weak_compact b U D.z k
  have hsubset := Prediction.Prefix.detectorSet_subset
    F.convex F.map F.evaluate parent y D.weak_compact b U D.z k
  have hcompact := Prediction.Prefix.isCompact_detectorSet
    F.convex F.map F.evaluate parent y F.nonexpansive
    (fun H H' ε h => F.evaluate_norm_sub_le_of_forall H H' h)
    D.weak_compact D.norm_sub_le_one b U D.z k
  obtain ⟨δ, hδ, hdetector⟩ := D.compact_detector hnonempty hsubset hcompact he
  obtain ⟨m, hm, hdetectorScale, hancestorScale⟩ :=
    exists_candidate_threshold (C := ∑ a, c a) hδ he
  refine ⟨m, hm, ?_⟩
  intro g hg
  refine ⟨tailFamily_generated D.closed D.convex D.selfMap D.nonexpansive hg, ?_⟩
  intro x
  have hdefect := tailFamily_defect_le D.closed D.convex D.selfMap D.nonexpansive
    D.norm_sub_le_one hm hg x
  obtain ⟨f, hf, hseparate⟩ :=
    hdetector (g x) (hdefect.trans hdetectorScale.le)
  refine ⟨f, hf, hseparate, ?_⟩
  exact candidate_ancestor_displacement (fun a => (G a (g x) : X)) c (g x : X)
    hc (fun a => hdisplacement a (g x)) hdefect hancestorScale

end Nonexpansive

end

end MathlibAnnex
