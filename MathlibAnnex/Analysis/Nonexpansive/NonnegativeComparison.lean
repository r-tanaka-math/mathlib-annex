/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proofs for §5.2 of the Exact Mathematics fixed point article, v1.
The finite history API is adapted from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a,
lean/OAI/Analysis/Nonexpansive/{CandidateLedgerJoin,CandidatePredictions,PredictionCutoff}.lean.
See LICENSES/OPENAI_MATH_APACHE_2_0.txt and LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
-/
import MathlibAnnex.Analysis.Nonexpansive.NonnegativeTreeProducer

/-!
# Comparison outputs for the full nonnegative coefficient construction

All earlier records, even those of zero weight, have their own comparison
parameters. The actual weights are substituted only at the end.
-/

noncomputable section

namespace MathlibAnnex.Nonexpansive.FullWeightRule

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {D : WeakNormalizedData (X := X)}
variable {A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive)}
variable (R : FullWeightRule D A) (U : Ultrafilter ℕ)

/-- Specialization to the positive perturbation recovers the same tower,
including the evaluators and the sequence of extension weights. -/
theorem tower_positive :
    tower (positive D A) U = AnchoredCandidateContext.tower D A U := by
  let data := fun S : FrontierTower D.carrier =>
    (⟨S.frontier, S.step⟩ : Σ f : ℕ → TreeFrontier D.carrier, (k : ℕ) → FrontierExtension (f k))
  have hinj : Function.Injective data := by
    rintro ⟨_, f, s, _, _⟩ ⟨_, g, t, _, _⟩ h
    obtain ⟨hfg, hst⟩ := Sigma.mk.inj h
    change f = g at hfg
    change HEq s t at hst
    subst g
    have hst' : s = t := eq_of_heq hst
    subst t
    rfl
  apply hinj
  let assemble := fun S : ℕ → AnchoredCandidateContext D A =>
    (⟨fun k => (S k).val.frontier,
      fun k => (S k).val.selectedExtension A (S k).property⟩ :
        Σ f : ℕ → TreeFrontier D.carrier, (k : ℕ) → FrontierExtension (f k))
  exact congrArg assemble (funext (stages_positive (D := D) (A := A) U))

variable (k : ℕ) (v : (tower R U).toOrderedTree.Node (k + 1))

/-- Reindexing the literal history does not remove any coordinate. -/
def earlierNode (i : Fin (history R U k v).length) : (tower R U).toOrderedTree.Node (k + 1) :=
  (pointLedger R U k).earlierInclusion v (historyIndex R U k v i)

theorem strictMono_earlierNode : StrictMono (earlierNode R U k v) :=
  fun _ _ h => h

theorem range_earlierNode :
    Set.range (earlierNode R U k v) = Set.Iio v := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt.trans_eq (history_length R U k v)
  · intro hw
    refine ⟨⟨w.val, ?_⟩, rfl⟩
    rw [history_length]
    exact hw


/-- The actual parameter is the restriction of the final weights. -/
theorem historyParameter_apply (i : Fin (history R U k v).length) :
    (historyParameter R U k v).val i =
      (tower R U).toWeightedTree.weight k (earlierNode R U k v i) :=
  (pointLedger R U k).coefficient_retain (tower R U).toWeightedTree (earlierNode R U k v i)

/-- Even a zero edge has a comparison coordinate at every later node. -/
theorem exists_historyParameter_eq_zero {w : (tower R U).toOrderedTree.Node (k + 1)}
    (hw : w < v) (hz : (tower R U).toWeightedTree.weight k w = 0) :
    ∃ i, earlierNode R U k v i = w ∧ (historyParameter R U k v).val i = 0 := by
  obtain ⟨i, hi⟩ := (show w ∈ Set.range (earlierNode R U k v) by
    rw [range_earlierNode]
    exact hw)
  exact ⟨i, hi, by rw [historyParameter_apply, hi, hz]⟩

/-- A parameter equal to one at the given coordinate and zero elsewhere
is admissible, independently of the actual coefficient chosen later. -/
theorem exists_parameter_eq_one (i : Fin (history R U k v).length) :
    ∃ θ : Prediction.coefficientSet ((context R U k).historyParent (history R U k v)),
      θ.val i = 1 := by
  let p := (context R U k).historyParent (history R U k v)
  let a := fun j => if j = i then (1 : ℝ) else 0
  have ha : a ∈ Prediction.coefficientSet p := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [a]
      split <;> norm_num
    · unfold Prediction.coefficientSum
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [Prediction.groupedCoefficient]
        split <;> simp [a]
      · intro j _ h
        simp [Prediction.groupedCoefficient, a, h]
  exact ⟨⟨a, ha⟩, by simp [a]⟩

/-- Reindex the whole parameter set, before substituting any actual weight. -/
def historyParameterEquiv :
    Prediction.coefficientSet ((pointLedger R U k).earlierParent v) ≃
      Prediction.coefficientSet
        ((context R U k).historyParent (history R U k v)) :=
  Prediction.Prefix.pullCoeffEquiv (historyIndex R U k v)
    (fun i => (history_parent R U k v i).symm)

/-- The comparison output on the stored history, for arbitrary input and coefficients. -/
def historyComparison (b : D.carrier)
    (θ : Prediction.coefficientSet
      ((context R U k).historyParent (history R U k v))) : D.carrier :=
  Prediction.Prefix.evaluatedPrediction
    (context R U k).frontier.convex (context R U k).frontier.map
    (context R U k).frontier.evaluate
    ((context R U k).historyParent (history R U k v))
    ((context R U k).historyPoint (history R U k v)) b θ

/-- The estimate (5.18) holds uniformly in the terminal point. -/
theorem historyComparison_norm_sub_le (b : D.carrier)
    (θ η : Prediction.coefficientSet
      ((context R U k).historyParent (history R U k v))) :
    ‖(historyComparison R U k v b θ : X) - historyComparison R U k v b η‖ ≤
      ∑ i, |θ.val i - η.val i| := by
  let C := context R U k
  exact Prediction.Prefix.evaluatedPrediction_norm_sub_le
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (C.historyParent (history R U k v)) (C.historyPoint (history R U k v))
    C.frontier.nonexpansive
    (fun H H' ε h => C.frontier.evaluate_norm_sub_le_of_forall H H' (ε := ε) h)
    D.norm_sub_le_one b θ η

/-- Every member of the comparison family agrees with the final tree evaluator. -/
theorem historyComparison_eq (b : D.carrier)
    (θ : Prediction.coefficientSet ((pointLedger R U k).earlierParent v)) :
    historyComparison R U k v b (historyParameterEquiv R U k v θ) =
      Prediction.evaluatedPrediction (tower R U).toEvaluation k
        ((pointLedger R U k).earlierParent v)
        ((pointLedger R U k).earlierPoint v) b θ := by
  let C := context R U k
  let L := pointLedger R U k
  have h := Prediction.Prefix.evaluatedPrediction_pullCoeff
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (historyIndex R U k v)
    (fun i => (history_parent R U k v i).symm)
    (C.historyPoint (history R U k v)) (L.earlierPoint v)
    (fun i => (history_point R U k v i).symm) b θ
  exact h.trans (Prediction.Prefix.evaluatedPrediction_congr_evaluate
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (L.earlierParent v) (L.earlierPoint v)
    (fun H => (tower R U).evaluate_agreement k H) b θ)

/-- Equation (5.29) is a finite identity for each input prior to taking any limit. -/
theorem historyComparison_actual (b : D.carrier) :
    historyComparison R U k v b (historyParameter R U k v) =
      (tower R U).toEvaluation.evaluate (k + 1)
        ((tower R U).toEvaluation.idealCutoff (k + 1) A.x b v) := by
  let L := pointLedger R U k
  have h := historyComparison_eq R U k v b
    (L.actualParameter (tower R U).toWeightedTree v)
  have hout := L.evaluate_idealOutput (tower R U).toEvaluation v b
  rw [L.idealOutput_eq_idealCutoff (tower R U).toEvaluation A.x
    (fun _ => rfl) v b] at hout
  exact h.trans hout.symm

/-- Equation (6.17) compares the actual after-block root with the prediction
obtained from the history. No equality of these two outputs is required. -/
theorem afterBlock_norm_sub_historyComparison_le
    {N : ℕ} (h : k + 1 ≤ N) (b : D.carrier)
    (hterminal : (tower R U).toEvaluation.terminalDefect N b ≤
      OrderedTree.retainedBudget (label R U) ⟨k, v⟩) :
    ‖((tower R U).toEvaluation.afterBlock h
        (fun s => (tower R U).toEvaluation.map N s A.x) b v : X) -
      historyComparison R U k v b (historyParameter R U k v)‖ ≤
        OrderedTree.retainedBudget (label R U) ⟨k, v⟩ := by
  rw [historyComparison_actual]
  let e := OrderedTree.retainedBudget (label R U)
  exact (tower R U).toEvaluation.afterBlock_norm_sub_ideal_le A.x b
    ((tower R U).toOrderedTree.tolerance e) h v
    (fun d _ => child_average R U d)
    ((tower R U).toOrderedTree.tolerance_tail_le_budget e
      (OrderedTree.retainedBudget_pos (label R U)) (Nat.le_refl _) h v)
    hterminal

/-- Both the dense tests and the entire set of prediction limits are preserved. -/
theorem history_detectorSet_eq :
    (context R U k).detectorSet (history R U k v) =
      Prediction.detectorSet (tower R U).toEvaluation k
        ((pointLedger R U k).earlierParent v)
        ((pointLedger R U k).earlierPoint v) D.weak_compact
        (terminalSequence D.closed D.convex D.selfMap D.nonexpansive A.x) U D.z := by
  let C := context R U k
  let L := pointLedger R U k
  have h := Prediction.Prefix.detectorSet_reindex
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (historyIndex R U k v)
    (fun i => (history_parent R U k v i).symm)
    (C.historyPoint (history R U k v)) (L.earlierPoint v)
    (fun i => (history_point R U k v i).symm)
    D.weak_compact C.terminal C.ultrafilter D.z C.depth
  refine h.trans ?_
  have hev : C.frontier.evaluate = (tower R U).toEvaluation.evaluate k :=
    funext ((tower R U).evaluate_agreement k)
  rw [hev, show C.depth = k + 1 from depth_eq R U k,
    show C.ultrafilter = U from ultrafilter_eq R U k,
    show C.terminal = _ from terminal_eq R U k]
  rfl

/-- One functional detects every comparison limit, with the original budget. -/
theorem prediction_detector_of_parameter
    (θ : Prediction.coefficientSet ((pointLedger R U k).earlierParent v)) :
    1 - OrderedTree.retainedBudget (label R U) ⟨k, v⟩ ≤
      (record R U k v).functional
        (((tower R U).toEvaluation.map (k + 1) v A.x : X) -
          Prediction.predictionWeakLimit (tower R U).toEvaluation k
            ((pointLedger R U k).earlierParent v)
            ((pointLedger R U k).earlierPoint v) D.weak_compact
            (terminalSequence D.closed D.convex D.selfMap D.nonexpansive A.x) U θ) := by
  apply detector R U
  rw [history_detectorSet_eq]
  exact Prediction.mem_detectorSet_predictionWeakLimit _ _ _ _ _ _ _ _ θ

end MathlibAnnex.Nonexpansive.FullWeightRule

end
