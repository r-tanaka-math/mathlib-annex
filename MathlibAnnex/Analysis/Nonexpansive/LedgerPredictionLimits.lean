/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/LedgerPredictionLimits.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references. The original mathematical argument is retained.
-/
import MathlibAnnex.Analysis.Nonexpansive.PredictionCutoff
import MathlibAnnex.Analysis.Nonexpansive.BlockEstimates

namespace MathlibAnnex

/-!
# Actual ideal-cutoff limits for a completed candidate ledger

Once the nonnegative child weights are fixed, the exact cutoff identity
identifies the prediction limit with the weak limit of the nonlinear
ideal cutoff outputs along the chosen ultrafilter.
-/

noncomputable section

open Filter
open scoped Topology

namespace Nonexpansive.CandidateLedger

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : OrderedTree} {W : WeightedTree T} {K : Set X} {k : ℕ}
variable (L : CandidateLedger T k K) (E : TreeEvaluation W K)

/-- The actual retained parameter inserted into the completed prediction family. -/
def predictionLimit (hK : WeaklyCompact K) (b : ℕ → K) (U : Ultrafilter ℕ)
    (v : T.Node (k + 1)) : K :=
  Prediction.predictionWeakLimit E k (L.earlierParent v) (L.earlierPoint v)
    hK b U (L.actualParameter W v)

/-- The limit comes from already evaluated nonlinear cutoff outputs. -/
theorem tendsto_predictionLimit (hK : WeaklyCompact K)
    (b : ℕ → K) (U : Ultrafilter ℕ) (v : T.Node (k + 1)) :
    Tendsto (fun j => toWeakSpace ℝ X (E.evaluate (k + 1) (L.idealOutput v (b j)) : X))
      (U : Filter ℕ) (𝓝 (toWeakSpace ℝ X (L.predictionLimit E hK b U v : X))) := by
  have h := Prediction.tendsto_predictionWeakLimit E k (L.earlierParent v)
    (L.earlierPoint v) hK b U (L.actualParameter W v)
  simpa only [L.evaluate_idealOutput E, predictionLimit] using h

/-- Once the actual retained labels are identified, the ledger cutoff is
exactly the switching construction's ideal cutoff. -/
theorem idealOutput_eq_idealCutoff (x : K)
    (hlabels : ∀ w, L.retainedPoint w = E.map (k + 1) w x)
    (v : T.Node (k + 1)) (b : K) :
    L.idealOutput v b = E.idealCutoff (k + 1) x b v := by
  funext w
  simp only [idealOutput, TreeEvaluation.idealCutoff, hlabels]

/-- The prediction is an actual weak limit of the ideal cutoff in the
final evaluated tree, with its original maps and weights. -/
theorem tendsto_predictionLimit_idealCutoff (hK : WeaklyCompact K)
    (b : ℕ → K) (U : Ultrafilter ℕ) (x : K)
    (hlabels : ∀ w, L.retainedPoint w = E.map (k + 1) w x)
    (v : T.Node (k + 1)) :
    Tendsto (fun j => toWeakSpace ℝ X
      (E.evaluate (k + 1) (E.idealCutoff (k + 1) x (b j) v) : X))
      (U : Filter ℕ) (𝓝 (toWeakSpace ℝ X (L.predictionLimit E hK b U v : X))) := by
  have h := L.tendsto_predictionLimit E hK b U v
  simpa only [L.idealOutput_eq_idealCutoff E x hlabels] using h

end Nonexpansive.CandidateLedger

end

end MathlibAnnex
