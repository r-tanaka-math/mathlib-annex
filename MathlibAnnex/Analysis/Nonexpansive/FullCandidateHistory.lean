/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proofs for §5.2 of the Exact Mathematics fixed point article, v1.
The ledger, finite prefix and prediction APIs are adapted from openai/math
at 1581d4cbdd69a0faf34b2089614fe2a814316a6a, lean/OAI/Analysis/Nonexpansive/
{CandidateLedgerJoin,CandidatePredictions,PredictionCutoff,TreeProducer}.lean.
See LICENSES/OPENAI_MATH_APACHE_2_0.txt and LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
-/
import MathlibAnnex.Analysis.Nonexpansive.TreeProducer

/-!
# Complete chronological histories of the ordered switching tree

Surjectivity of the actual selector propagates to the global ledger. In
particular the entries preceding a node are precisely the earlier nodes in
its level, with their original parent, map, functional and budget. The
comparison family can be computed on the finite frontier or on the tower.
At the actual coefficients its value is the ideal cutoff, for every input.
-/

noncomputable section

namespace MathlibAnnex.Nonexpansive

namespace Prediction

variable {P I : Type*} [DecidableEq P] [Fintype I]

/-- The article's coefficient cube with the mass condition at each parent. -/
theorem coefficientSet_eq_Icc_inter [Fintype P] (parent : I → P) :
    coefficientSet parent = Set.Icc 0 1 ∩
      {θ | ∀ p, ∑ i ∈ Finset.univ.filter (fun i => parent i = p), θ i ≤ 1} := by
  ext θ
  constructor
  · intro h
    refine ⟨⟨h.1, coefficient_le_one parent h⟩, ?_⟩
    intro p
    rw [Finset.sum_filter]
    exact h.2 p
  · intro h
    refine ⟨h.1.1, ?_⟩
    intro p
    simpa only [coefficientSum, groupedCoefficient, Finset.sum_filter] using h.2 p

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The uniform estimate before applying a parent map only uses the parameters
belonging to that parent. -/
theorem residualPoint_norm_sub_le_sum_filter (parent : I → P)
    (y : I → X) (b : X) (hdiam : ∀ i, ‖y i - b‖ ≤ 1) (θ η : I → ℝ) (p : P) :
    ‖residualPoint parent y b θ p - residualPoint parent y b η p‖ ≤
      ∑ i ∈ Finset.univ.filter (fun i => parent i = p), |θ i - η i| := by
  simp only [residualPoint, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← sub_smul, Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases h : parent i = p
  · simp only [groupedCoefficient, h, ite_true, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hdiam i)
  · simp [groupedCoefficient, h]

end Prediction

namespace CandidateLedger

/-- A full ledger preserves even the numerical positions of the nodes.
Count the two prefixes by summing one along the embedding and the identity. -/
theorem retain_val_of_surjective {T : OrderedTree} {k : ℕ} {Y : Type*}
    (L : CandidateLedger T k Y) (h : Function.Surjective L.retain) (v : T.Node (k + 1)) :
    (L.retain v).val = v.val := by
  have h₁ := FinitePrefix.sum_prefix_eq_sum_retained L.retain v (fun _ => (1 : ℕ))
    (fun i hi => (hi (h i)).elim)
  have h₂ := FinitePrefix.sum_prefix_eq_sum_retained
    (OrderIso.refl (T.Node (k + 1))).toOrderEmbedding v (fun _ => (1 : ℕ))
    (fun i hi => (hi ⟨i, rfl⟩).elim)
  have hcount := h₁.trans h₂.symm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcount
  exact hcount

end CandidateLedger

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace CandidateContext

variable {D : WeakNormalizedData (X := X)} (C : CandidateContext D)
variable (A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive))
variable (hanchor : C.anchor = A.x)

/-- Every local index survives when the chosen group is installed. -/
theorem group_retain_surjective {τ : ℝ} (hτ : 0 < τ) (p : Fin C.frontier.size) :
    Function.Surjective (C.group A hanchor hτ p).retain :=
  C.selectParent_retain_surjective A hanchor (C.parentAt p.val)
    (C.levelStates A hanchor hτ p.val) hτ

/-- Concatenation keeps every candidate of every parent, in the same order. -/
theorem retainedCandidate_surjective :
    Function.Surjective (C.retainedCandidate A hanchor) := by
  intro i
  obtain ⟨⟨p, j⟩, rfl⟩ := (OrderedGroupConcat.equiv
    (fun p => (C.group A hanchor C.runTolerance_pos p).candidateCount)).surjective i
  obtain ⟨l, rfl⟩ := C.group_retain_surjective A hanchor C.runTolerance_pos p j
  exact ⟨_, C.retainedCandidate_group A hanchor p l⟩

/-- Every coefficient in a selected extension is strictly positive, even when
the underlying evaluation theory allows zero weights. -/
theorem levelExtension_weight_pos {τ : ℝ} (hτ : 0 < τ)
    (i : Fin (C.levelExtension A hanchor hτ).size) :
    0 < (C.levelExtension A hanchor hτ).weight i := by
  obtain ⟨⟨p, j⟩, rfl⟩ :=
    (OrderedGroupConcat.equiv (fun p => (C.group A hanchor hτ p).q)).surjective i
  change 0 < (C.levelExtension A hanchor hτ).weight
    (OrderedGroupConcat.group (fun p => (C.group A hanchor hτ p).q) p j)
  rw [C.levelExtension_weight_group]
  exact (C.group A hanchor hτ p).retained_pos j

end CandidateContext

namespace AnchoredCandidateContext

variable (D : WeakNormalizedData (X := X))
variable (A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive))
variable (U : Ultrafilter ℕ)

/-- Positivity on the constructed tree is a consequence of the selected return. -/
theorem tower_weight_pos (k : ℕ) (v : (tower D A U).toOrderedTree.Node (k + 1)) :
    0 < (tower D A U).toWeightedTree.weight k v :=
  (context D A U k).levelExtension_weight_pos A (context_anchor D A U k)
    (context D A U k).runTolerance_pos ((tower D A U).nextNode k v)

theorem tower_pathWeight_pos (k : ℕ) (v : (tower D A U).toOrderedTree.Node k) :
    0 < (tower D A U).toWeightedTree.pathWeight k v :=
  (tower D A U).toWeightedTree.pathWeight_pos (tower_weight_pos D A U) k v

/-- The change of indices from one frontier to the tower loses no candidate. -/
theorem candidateLedger_retain_surjective (k : ℕ) :
    Function.Surjective (candidateLedger D A U k).retain :=
  ((context D A U k).retainedCandidate_surjective A (context_anchor D A U k)).comp
    ((tower D A U).nextNode k).surjective

/-- No ordinal in the global sequence is skipped. -/
theorem candidateLabel_bijective : Function.Bijective (candidateLabel D A U) := by
  refine ⟨candidateLabel_injective D A U, ?_⟩
  have hstep (k : ℕ) : (context D A U k).base < (context D A U (k + 1)).base := by
    rw [context_base_succ]
    exact Nat.lt_add_of_pos_right
      ((context D A U k).candidateCount_pos A (context_anchor D A U k))
  intro n
  have hall (k : ℕ) : n < (context D A U k).base → ∃ v, candidateLabel D A U v = n := by
    induction k with
    | zero => simp only [context_base_zero, Nat.not_lt_zero, false_implies]
    | succ k ih =>
      intro hn
      rcases lt_or_ge n (context D A U k).base with h | h
      · exact ih h
      rw [context_base_succ] at hn
      have hi : n - (context D A U k).base < (candidateLedger D A U k).count := by
        rw [candidateLedger_count]
        omega
      obtain ⟨v, hv⟩ := candidateLedger_retain_surjective D A U k ⟨_, hi⟩
      refine ⟨⟨k, v⟩, ?_⟩
      change (context D A U k).base + ((candidateLedger D A U k).retain v).val = n
      rw [hv]
      exact Nat.add_sub_of_le h
  have hmono : StrictMono (fun k => (context D A U k).base) :=
    strictMono_nat_of_lt_succ hstep
  exact hall (n + 1) (Nat.lt_of_succ_le (hmono.id_le _))

/-- The dyadic series of budgets is indexed once by all nonroot nodes. -/
theorem tsum_retainedBudget_eq :
    (∑' v, OrderedTree.retainedBudget (candidateLabel D A U) v) = (1 / 256 : ℝ) :=
  ((Equiv.ofBijective _ (candidateLabel_bijective D A U)).tsum_eq candidateBudget).trans
    tsum_candidateBudget

variable (k : ℕ) (v : (tower D A U).toOrderedTree.Node (k + 1))

theorem candidateLedger_retain_val : ((candidateLedger D A U k).retain v).val = v.val :=
  (candidateLedger D A U k).retain_val_of_surjective
    (candidateLedger_retain_surjective D A U k) v

/-- The actual stored history has precisely one entry per strictly earlier node. -/
theorem candidatePrefix_length_eq_val : (candidatePrefix D A U k v).length = v.val :=
  (candidatePrefix_length D A U k v).trans (candidateLedger_retain_val D A U k v)

/-- The node of the final tree corresponding to an entry of the pre-map prefix. -/
def candidatePrefixNode (i : Fin (candidatePrefix D A U k v).length) :
    (tower D A U).toOrderedTree.Node (k + 1) :=
  ⟨i.val, lt_trans (i.isLt.trans_eq (candidatePrefix_length_eq_val D A U k v)) v.isLt⟩

/-- The inclusion of the prefix respects chronological order. -/
theorem strictMono_candidatePrefixNode : StrictMono (candidatePrefixNode D A U k v) :=
  fun _ _ h => h

/-- Identification of the article's entire set of preceding indices. -/
theorem range_candidatePrefixNode :
    Set.range (candidatePrefixNode D A U k v) = Set.Iio v := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt.trans_eq (candidatePrefix_length_eq_val D A U k v)
  · intro hw
    refine ⟨⟨w.val, ?_⟩, rfl⟩
    rw [candidatePrefix_length_eq_val]
    exact hw

theorem candidateLedger_retain_candidatePrefixNode
    (i : Fin (candidatePrefix D A U k v).length) :
    (candidateLedger D A U k).retain (candidatePrefixNode D A U k v i) =
      (candidateLedger D A U k).earlierInclusion v (candidatePrefixIndex D A U k v i) := by
  apply Fin.ext
  exact candidateLedger_retain_val D A U k _

/-- The complete record survives, including the selected functional. -/
theorem candidatePrefix_get_eq_retainedPoint
    (i : Fin (candidatePrefix D A U k v).length) :
    (candidatePrefix D A U k v).get i =
      (candidateLedger D A U k).retainedPoint (candidatePrefixNode D A U k v i) := by
  rw [candidatePrefix_record, CandidateLedger.retainedPoint,
    candidateLedger_retain_candidatePrefixNode]
  rfl

theorem candidatePrefix_historyParent
    (i : Fin (candidatePrefix D A U k v).length) :
    (context D A U k).historyParent (candidatePrefix D A U k v) i =
      (tower D A U).toOrderedTree.parent k (candidatePrefixNode D A U k v i) := by
  rw [CandidateContext.historyParent, candidatePrefix_get_eq_retainedPoint,
    candidateLedger_retainedPoint_parent]

theorem candidatePrefix_historyPoint
    (i : Fin (candidatePrefix D A U k v).length) :
    (context D A U k).historyPoint (candidatePrefix D A U k v) i =
      (tower D A U).toEvaluation.map (k + 1) (candidatePrefixNode D A U k v i) A.x := by
  rw [CandidateContext.historyPoint, candidatePrefix_get_eq_retainedPoint,
    candidateLedger_retainedPoint_map, context_anchor]

/-- The parameter supplied at the end is the final weight of each earlier node. -/
theorem candidatePrefixParameter_apply
    (i : Fin (candidatePrefix D A U k v).length) :
    (candidatePrefixParameter D A U k v).val i =
      (tower D A U).toWeightedTree.weight k (candidatePrefixNode D A U k v i) := by
  change (candidateLedger D A U k).coefficient (tower D A U).toWeightedTree
    ((candidateLedger D A U k).earlierInclusion v (candidatePrefixIndex D A U k v i)) = _
  rw [← candidateLedger_retain_candidatePrefixNode, CandidateLedger.coefficient_retain]

/-- Reindex the whole parameter set, before substituting any actual weight. -/
def candidateParameterEquiv :
    Prediction.coefficientSet ((candidatePointLedger D A U k).earlierParent v) ≃
      Prediction.coefficientSet
        ((context D A U k).historyParent (candidatePrefix D A U k v)) :=
  Prediction.Prefix.pullCoeffEquiv (candidatePrefixIndex D A U k v)
    (fun i => (candidatePrefix_parent D A U k v i).symm)

/-- The comparison output on the stored history, for arbitrary input and coefficients. -/
def candidateComparison (b : D.carrier)
    (θ : Prediction.coefficientSet
      ((context D A U k).historyParent (candidatePrefix D A U k v))) : D.carrier :=
  Prediction.Prefix.evaluatedPrediction
    (context D A U k).frontier.convex (context D A U k).frontier.map
    (context D A U k).frontier.evaluate
    ((context D A U k).historyParent (candidatePrefix D A U k v))
    ((context D A U k).historyPoint (candidatePrefix D A U k v)) b θ

/-- The estimate (5.18) holds uniformly in the terminal point. -/
theorem candidateComparison_norm_sub_le (b : D.carrier)
    (θ η : Prediction.coefficientSet
      ((context D A U k).historyParent (candidatePrefix D A U k v))) :
    ‖(candidateComparison D A U k v b θ : X) - candidateComparison D A U k v b η‖ ≤
      ∑ i, |θ.val i - η.val i| := by
  let C := context D A U k
  exact Prediction.Prefix.evaluatedPrediction_norm_sub_le
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (C.historyParent (candidatePrefix D A U k v)) (C.historyPoint (candidatePrefix D A U k v))
    C.frontier.nonexpansive
    (fun H H' ε h => C.frontier.evaluate_norm_sub_le_of_forall H H' (ε := ε) h)
    D.norm_sub_le_one b θ η

/-- Every member of the comparison family agrees with the final tree evaluator. -/
theorem candidateComparison_eq (b : D.carrier)
    (θ : Prediction.coefficientSet ((candidatePointLedger D A U k).earlierParent v)) :
    candidateComparison D A U k v b (candidateParameterEquiv D A U k v θ) =
      Prediction.evaluatedPrediction (tower D A U).toEvaluation k
        ((candidatePointLedger D A U k).earlierParent v)
        ((candidatePointLedger D A U k).earlierPoint v) b θ := by
  let C := context D A U k
  let L := candidatePointLedger D A U k
  have h := Prediction.Prefix.evaluatedPrediction_pullCoeff
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (candidatePrefixIndex D A U k v)
    (fun i => (candidatePrefix_parent D A U k v i).symm)
    (C.historyPoint (candidatePrefix D A U k v)) (L.earlierPoint v)
    (fun i => (candidatePrefix_point D A U k v i).symm) b θ
  exact h.trans (Prediction.Prefix.evaluatedPrediction_congr_evaluate
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (L.earlierParent v) (L.earlierPoint v)
    (fun H => (tower D A U).evaluate_agreement k H) b θ)

/-- Equation (5.29) is a finite identity for each input prior to taking any limit. -/
theorem candidateComparison_actual (b : D.carrier) :
    candidateComparison D A U k v b (candidatePrefixParameter D A U k v) =
      (tower D A U).toEvaluation.evaluate (k + 1)
        ((tower D A U).toEvaluation.idealCutoff (k + 1) A.x b v) := by
  let L := candidatePointLedger D A U k
  have h := candidateComparison_eq D A U k v b
    (L.actualParameter (tower D A U).toWeightedTree v)
  have hout := L.evaluate_idealOutput (tower D A U).toEvaluation v b
  rw [L.idealOutput_eq_idealCutoff (tower D A U).toEvaluation A.x
    (candidatePointLedger_retainedPoint D A U k) v b] at hout
  exact h.trans hout.symm

/-- Equation (6.17) compares the actual after-block root with the prediction
obtained from the history. No equality of these two outputs is required. -/
theorem afterBlock_norm_sub_candidateComparison_le
    {N : ℕ} (h : k + 1 ≤ N) (b : D.carrier)
    (hterminal : (tower D A U).toEvaluation.terminalDefect N b ≤
      OrderedTree.retainedBudget (candidateLabel D A U) ⟨k, v⟩) :
    ‖((tower D A U).toEvaluation.afterBlock h
        (fun s => (tower D A U).toEvaluation.map N s A.x) b v : X) -
      candidateComparison D A U k v b (candidatePrefixParameter D A U k v)‖ ≤
        OrderedTree.retainedBudget (candidateLabel D A U) ⟨k, v⟩ := by
  rw [candidateComparison_actual]
  let e := OrderedTree.retainedBudget (candidateLabel D A U)
  exact (tower D A U).toEvaluation.afterBlock_norm_sub_ideal_le A.x b
    ((tower D A U).toOrderedTree.tolerance e) h v
    (fun d _ => tower_child_average D A U d)
    ((tower D A U).toOrderedTree.tolerance_tail_le_budget e
      (OrderedTree.retainedBudget_pos (candidateLabel D A U)) (Nat.le_refl _) h v)
    hterminal

/-- Both the dense tests and the entire set of prediction limits are preserved. -/
theorem candidatePrefix_detectorSet_eq :
    (context D A U k).detectorSet (candidatePrefix D A U k v) =
      Prediction.detectorSet (tower D A U).toEvaluation k
        ((candidatePointLedger D A U k).earlierParent v)
        ((candidatePointLedger D A U k).earlierPoint v) D.weak_compact
        (terminalSequence D.closed D.convex D.selfMap D.nonexpansive A.x) U D.z := by
  let C := context D A U k
  let L := candidatePointLedger D A U k
  have h := Prediction.Prefix.detectorSet_reindex
    C.frontier.convex C.frontier.map C.frontier.evaluate
    (candidatePrefixIndex D A U k v)
    (fun i => (candidatePrefix_parent D A U k v i).symm)
    (C.historyPoint (candidatePrefix D A U k v)) (L.earlierPoint v)
    (fun i => (candidatePrefix_point D A U k v i).symm)
    D.weak_compact C.terminal C.ultrafilter D.z C.depth
  refine h.trans ?_
  have hev : C.frontier.evaluate = (tower D A U).toEvaluation.evaluate k :=
    funext ((tower D A U).evaluate_agreement k)
  rw [hev, show C.depth = k + 1 from context_depth D A U k,
    show C.ultrafilter = U from context_ultrafilter D A U k,
    show C.terminal = _ from context_terminal D A U k]
  rfl

/-- One functional detects every comparison limit, with the original budget. -/
theorem candidateFunctional_prediction_detector
    (θ : Prediction.coefficientSet ((candidatePointLedger D A U k).earlierParent v)) :
    1 - OrderedTree.retainedBudget (candidateLabel D A U) ⟨k, v⟩ ≤
      candidateFunctional D A U k v
        (((tower D A U).toEvaluation.map (k + 1) v A.x : X) -
          Prediction.predictionWeakLimit (tower D A U).toEvaluation k
            ((candidatePointLedger D A U k).earlierParent v)
            ((candidatePointLedger D A U k).earlierPoint v) D.weak_compact
            (terminalSequence D.closed D.convex D.selfMap D.nonexpansive A.x) U θ) := by
  apply candidateFunctional_detector
  rw [candidatePrefix_detectorSet_eq]
  exact Prediction.mem_detectorSet_predictionWeakLimit _ _ _ _ _ _ _ _ θ

end AnchoredCandidateContext
end MathlibAnnex.Nonexpansive

end
