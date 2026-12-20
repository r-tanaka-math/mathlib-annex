/-
MathlibAnnex. Apache-2.0, see LICENSE.
New generalization for §5.2 of the Exact Mathematics fixed point article, v1.
Adapted from the construction in openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a,
lean/OAI/Analysis/Nonexpansive/{CandidateStages,CandidateLabels,CandidateAncestors,
CandidateLedgerJoin,CandidatePredictions,CandidateTreeTolerance,CandidateDetectors,TreeProducer}.lean.
The recursion now accepts arbitrary admissible nonnegative coefficients at every
stage, retaining every candidate, with the identity ledger in the detector proof.
See LICENSES/OPENAI_MATH_APACHE_2_0.txt and LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
-/
import MathlibAnnex.Analysis.Nonexpansive.FullCandidateWeights
import MathlibAnnex.Analysis.Nonexpansive.TreeProducer

/-!
# A switching tree for any admissible rule on the full finite prefixes

The rule selects only the local coefficients on the already chosen candidates.
The next level uses the resulting frontier and therefore sees the true weights,
including zeros. The unperturbed adaptive return gives a concrete rule.
-/

noncomputable section

namespace MathlibAnnex.Nonexpansive

open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Admissible choices of the local finite barycenters, evaluated only on
a previously constructed state and its current level of candidate histories. -/
abbrev FullWeightRule (D : WeakNormalizedData (X := X))
    (A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive)) :=
  (S : AnchoredCandidateContext D A) → S.val.FullWeights A S.property S.val.runTolerance_pos

namespace FullWeightRule

variable {D : WeakNormalizedData (X := X)}
variable {A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive)}

/-- Use the original nonnegative returns on the whole prefix. -/
def raw (D : WeakNormalizedData (X := X))
    (A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive)) :
    FullWeightRule D A :=
  fun S => S.val.rawWeights A S.property S.val.runTolerance_pos

/-- Use the strictly positive perturbations on the whole prefix. -/
def positive (D : WeakNormalizedData (X := X))
    (A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive)) :
    FullWeightRule D A :=
  fun S => S.val.positiveWeights A S.property S.val.runTolerance_pos

variable (R : FullWeightRule D A) (U : Ultrafilter ℕ)

/-- The coefficient choice influences the next stage through the actual
frontier evaluator, not by changing the current candidate history. -/
def stages : ℕ → AnchoredCandidateContext D A
  | 0 => AnchoredCandidateContext.initial D A U
  | k + 1 =>
    let S := stages k
    ⟨S.val.advanceFull A S.property (R S), S.property⟩

theorem stages_positive (k : ℕ) :
    stages (positive D A) U k = AnchoredCandidateContext.stages D A U k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (AnchoredCandidateContext.next D A) ih

def context (k : ℕ) : CandidateContext D := (stages R U k).val

theorem anchor_eq (k : ℕ) : (context R U k).anchor = A.x := (stages R U k).property

theorem depth_eq (k : ℕ) : (context R U k).depth = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem terminal_eq (k : ℕ) : (context R U k).terminal =
    terminalSequence D.closed D.convex D.selfMap D.nonexpansive A.x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem ultrafilter_eq (k : ℕ) : (context R U k).ultrafilter = U := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

def tower : FrontierTower D.carrier where
  convex := D.convex
  frontier k := (context R U k).frontier
  step k := (context R U k).fullExtension A (anchor_eq R U k)
    (context R U k).runTolerance_pos (R (stages R U k))
  zero := rfl
  next _ := rfl

theorem weight_group (k : ℕ) (p : Fin (context R U k).frontier.size)
    (i : Fin ((context R U k).groupN A (anchor_eq R U k) (context R U k).runTolerance_pos p)) :
    (tower R U).toWeightedTree.weight k
      (((tower R U).nextNode k).symm
        (OrderedGroupConcat.group ((context R U k).groupN A (anchor_eq R U k)
          (context R U k).runTolerance_pos) p i)) = (R (stages R U k)).β p i := by
  let c : Fin ((tower R U).step k).size :=
    OrderedGroupConcat.group ((context R U k).groupN A (anchor_eq R U k)
      (context R U k).runTolerance_pos) p i
  change ((tower R U).step k).weight (((tower R U).nextNode k)
    (((tower R U).nextNode k).symm c)) = _
  rw [Equiv.apply_symm_apply]
  exact (context R U k).fullExtension_weight_group A (anchor_eq R U k)
    (context R U k).runTolerance_pos (R (stages R U k)) p i

theorem base_succ (k : ℕ) :
    (context R U (k+1)).base = (context R U k).base + (tower R U).toOrderedTree.size (k+1) := rfl

/-- Every node consumes the actual chronological index, regardless of its weight. -/
def label (v : (tower R U).toOrderedTree.NonrootNode) : ℕ :=
  (context R U v.1).base + v.2.val

theorem label_injective : Function.Injective (label R U) :=
  GlobalCandidateOrdinals.label_injective (fun k => (context R U k).base)
    (base_succ R U) (size := fun k => (tower R U).toOrderedTree.size (k+1))
    (fun _ => (OrderIso.refl _).toOrderEmbedding)

theorem child_average (k : ℕ) (p : (tower R U).toOrderedTree.Node k) :
    ‖((tower R U).toEvaluation.childAverage k
      (fun v => (tower R U).toEvaluation.map (k+1) v A.x) p : X) - (A.x : X)‖ ≤
      (tower R U).toOrderedTree.tolerance (OrderedTree.retainedBudget (label R U)) k := by
  have ht := (tower R U).toOrderedTree.candidateScale_le_tolerance_of_lt
    (label R U) k (context R U k).base (fun _ hi v =>
      GlobalCandidateOrdinals.label_lt_of_level_lt (fun j => (context R U j).base)
        (base_succ R U) (size := fun j => (tower R U).toOrderedTree.size (j+1))
        (fun _ => (OrderIso.refl _).toOrderEmbedding) hi v)
  have hb : (context R U k).runTolerance ≤
      (tower R U).toOrderedTree.tolerance (OrderedTree.retainedBudget (label R U)) k := by
    simpa only [CandidateContext.runTolerance, depth_eq] using ht
  apply le_trans _ hb
  rw [(tower R U).childAverage_agreement]
  have h := (context R U k).fullExtension_near A (anchor_eq R U k)
    (context R U k).runTolerance_pos (R (stages R U k)) p
  change ‖(((tower R U).step k).childAverage
    (fun v => ((tower R U).step k).map v (context R U k).anchor) p : X) -
      ((context R U k).anchor : X)‖ < (context R U k).runTolerance at h
  rw [anchor_eq R U k] at h
  have hmaps : (fun c => (tower R U).toEvaluation.map (k+1)
      (((tower R U).nextNode k).symm c) A.x) =
      (fun c => ((tower R U).step k).map c A.x) := by
    funext c
    exact congrFun (((tower R U).toEvaluation_map_succ k
      (((tower R U).nextNode k).symm c)).trans
      (congrArg ((tower R U).step k).map (Equiv.apply_symm_apply ((tower R U).nextNode k) c))) A.x
  rw [hmaps]
  exact h.le

/-- The node record and its literal, strictly earlier prefix. -/
def record (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) : CandidateRecord (context R U k) :=
  (context R U k).levelRecord A (anchor_eq R U k) (context R U k).runTolerance_pos
    ((tower R U).nextNode k v)

def history (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    List (CandidateRecord (context R U k)) :=
  (context R U k).levelPrefix A (anchor_eq R U k) (context R U k).runTolerance_pos
    ((tower R U).nextNode k v)

theorem history_length (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    (history R U k v).length = v.val :=
  (context R U k).levelPrefix_length A (anchor_eq R U k) (context R U k).runTolerance_pos _

theorem history_legal (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    (context R U k).Legal (history R U k v) (record R U k v) :=
  (context R U k).levelPrefix_legal A (anchor_eq R U k) (context R U k).runTolerance_pos _

theorem history_nextBudget (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    (context R U k).nextBudget (history R U k v) =
      OrderedTree.retainedBudget (label R U) ⟨k,v⟩ := by
  rw [CandidateContext.nextBudget, CandidateContext.nextOrdinal, history_length]
  rfl

theorem record_parent (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    (record R U k v).parent = (tower R U).toOrderedTree.parent k v :=
  ((context R U k).fullExtension_parent A (anchor_eq R U k) (context R U k).runTolerance_pos
    (R (stages R U k)) ((tower R U).nextNode k v)).symm

theorem record_map (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    (record R U k v).map = (tower R U).toEvaluation.map (k+1) v :=
  ((context R U k).fullExtension_map A (anchor_eq R U k) (context R U k).runTolerance_pos
    (R (stages R U k)) ((tower R U).nextNode k v)).symm.trans
      ((tower R U).toEvaluation_map_succ k v).symm

theorem ancestor_sum (k : ℕ) (v : (tower R U).toOrderedTree.Node k) (z : D.carrier) :
    (∑ i : Fin ((context R U k).ancestors v).length,
      ‖((context R U k).ancestorMap v i z : X) - z‖) =
      (tower R U).toEvaluation.pathDisplacement k v z := by
  induction k with
  | zero =>
    rw [(context R U 0).ancestorMap_sum_eq_list v z]
    rfl
  | succ k ih =>
    let p := (tower R U).toOrderedTree.parent k v
    exact ((context R U k).candidateAncestorMap_sum_eq p z).trans
      (congrArg (fun r => r + ‖((context R U k).frontier.map p z : X) - z‖) (ih p))

theorem path_displacement (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    (tower R U).toEvaluation.pathDisplacement (k+1) v
      ((tower R U).toEvaluation.map (k+1) v A.x) ≤ OrderedTree.retainedBudget (label R U) ⟨k,v⟩ := by
  have h := (history_legal R U k v).2.2
  rw [record_parent, record_map, anchor_eq, history_nextBudget] at h
  rw [← ancestor_sum]
  exact h

theorem detector (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1))
    {z : X} (hz : z ∈ (context R U k).detectorSet (history R U k v)) :
    1 - OrderedTree.retainedBudget (label R U) ⟨k,v⟩ ≤
      (record R U k v).functional (((tower R U).toEvaluation.map (k+1) v A.x : X) - z) := by
  have h := (history_legal R U k v).2.1 z hz
  rw [record_map, anchor_eq, history_nextBudget] at h
  exact h

theorem dense_detector (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) (i : ℕ) (hi : i < k+1) :
    1 - OrderedTree.retainedBudget (label R U) ⟨k,v⟩ ≤
      (record R U k v).functional (((tower R U).toEvaluation.map (k+1) v A.x : X) - D.z i) := by
  apply detector R U
  let C := context R U k
  exact Prediction.Prefix.mem_detectorSet_prefix C.frontier.convex C.frontier.map
    C.frontier.evaluate (C.historyParent (history R U k v)) (C.historyPoint (history R U k v))
    D.weak_compact C.terminal C.ultrafilter D.z C.depth ⟨i, by simpa only [C, depth_eq] using hi⟩

/-- The ledger is literally the ordered level, including the null paths. -/
def pointLedger (k : ℕ) : CandidateLedger (tower R U).toOrderedTree k D.carrier where
  count := (tower R U).toOrderedTree.size (k+1)
  parent := (tower R U).toOrderedTree.parent k
  parent_monotone := (tower R U).toOrderedTree.parent_monotone k
  point v := (tower R U).toEvaluation.map (k+1) v A.x
  retain := (OrderIso.refl _).toOrderEmbedding
  parent_retain _ := rfl

/-- The initial segment has exactly the same index positions. -/
def historyIndex (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    Fin (history R U k v).length ≃ (pointLedger R U k).Earlier v :=
  finCongr (history_length R U k v)

theorem history_get (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1))
    (i : Fin (history R U k v).length) :
    (history R U k v).get i =
      record R U k ((pointLedger R U k).earlierInclusion v (historyIndex R U k v i)) :=
  (context R U k).levelPrefix_get A (anchor_eq R U k) (context R U k).runTolerance_pos _ i

theorem history_parent (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1))
    (i : Fin (history R U k v).length) :
    (context R U k).historyParent (history R U k v) i =
      (pointLedger R U k).earlierParent v (historyIndex R U k v i) := by
  rw [CandidateContext.historyParent, history_get]
  exact record_parent R U k _

theorem history_point (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1))
    (i : Fin (history R U k v).length) :
    (context R U k).historyPoint (history R U k v) i =
      (pointLedger R U k).earlierPoint v (historyIndex R U k v i) := by
  rw [CandidateContext.historyPoint, history_get, anchor_eq]
  exact congrFun (record_map R U k _) A.x

/-- The current actual coefficients are admissible in the family fixed before
the candidate was selected. -/
def historyParameter (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    Prediction.coefficientSet ((context R U k).historyParent (history R U k v)) :=
  Prediction.Prefix.pullCoeff (historyIndex R U k v)
    (fun i => (history_parent R U k v i).symm)
    ((pointLedger R U k).actualParameter (tower R U).toWeightedTree v)

def predictionLimit (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) : D.carrier :=
  (pointLedger R U k).predictionLimit (tower R U).toEvaluation D.weak_compact
    (terminalSequence D.closed D.convex D.selfMap D.nonexpansive A.x) U v

/-- Compare the weak limit of the prefix prediction with the final evaluator.
The two changes are reindexing by the same prefix and evaluation on the tower. -/
theorem predictionLimit_mem_detectorSet (k : ℕ) (v : (tower R U).toOrderedTree.Node (k+1)) :
    (predictionLimit R U k v : X) ∈ (context R U k).detectorSet (history R U k v) := by
  let C := context R U k
  let L := pointLedger R U k
  let θ := L.actualParameter (tower R U).toWeightedTree v
  have hp : Prediction.Prefix.predictionWeakLimit C.frontier.convex C.frontier.map
      C.frontier.evaluate (C.historyParent (history R U k v)) (C.historyPoint (history R U k v))
      D.weak_compact C.terminal C.ultrafilter (historyParameter R U k v) =
        predictionLimit R U k v := by
    calc
      _ = Prediction.Prefix.predictionWeakLimit C.frontier.convex C.frontier.map
          C.frontier.evaluate (L.earlierParent v) (L.earlierPoint v)
          D.weak_compact C.terminal C.ultrafilter θ :=
        Prediction.Prefix.predictionWeakLimit_pullCoeff
          C.frontier.convex C.frontier.map C.frontier.evaluate (historyIndex R U k v)
          (fun i => (history_parent R U k v i).symm)
          (C.historyPoint (history R U k v)) (L.earlierPoint v)
          (fun i => (history_point R U k v i).symm) D.weak_compact C.terminal C.ultrafilter θ
      _ = Prediction.Prefix.predictionWeakLimit C.frontier.convex C.frontier.map
          ((tower R U).toEvaluation.evaluate k) (L.earlierParent v) (L.earlierPoint v)
          D.weak_compact C.terminal C.ultrafilter θ :=
        Prediction.Prefix.predictionWeakLimit_congr_evaluate C.frontier.convex
          C.frontier.map C.frontier.evaluate (L.earlierParent v) (L.earlierPoint v)
          (fun H => (tower R U).evaluate_agreement k H)
          D.weak_compact C.terminal C.ultrafilter θ
      _ = _ := by
        dsimp only [C]
        rw [terminal_eq, ultrafilter_eq]
        rfl
  rw [← hp]
  exact Prediction.Prefix.mem_detectorSet_predictionWeakLimit C.frontier.convex
    C.frontier.map C.frontier.evaluate (C.historyParent (history R U k v))
    (C.historyPoint (history R U k v)) D.weak_compact C.terminal C.ultrafilter
    D.z C.depth (historyParameter R U k v)

/-- Every admissible rule yields actual switching data in the weak setting.
No positivity is required, and no fixed-point or limit assertion is part of
the input rule. -/
def switchingTreeData (hU : (U : Filter ℕ) ≤ atTop) : SwitchingTreeData D where
  tree := (tower R U).toOrderedTree
  weights := (tower R U).toWeightedTree
  evaluation := (tower R U).toEvaluation
  anchor := A.x
  label := label R U
  label_injective := label_injective R U
  generated k := (context R U k).frontier_generated
  root_map := (tower R U).toEvaluation_map_zero _
  functional k v := (record R U k v).functional
  functional_norm k v := (history_legal R U k v).1
  child_average := child_average R U
  path_displacement := path_displacement R U
  ultrafilter := U
  ultrafilter_le_atTop := hU
  predictionLimit := predictionLimit R U
  prediction_tendsto k v :=
    (pointLedger R U k).tendsto_predictionLimit_idealCutoff
      (tower R U).toEvaluation D.weak_compact
      (terminalSequence D.closed D.convex D.selfMap D.nonexpansive A.x) U A.x (fun _ => rfl) v
  prediction_detector k v := detector R U k v (predictionLimit_mem_detectorSet R U k v)
  dense_detector := dense_detector R U

end FullWeightRule

/-- Concrete unperturbed construction: normalize the counterexample to weak
data, then use the original coefficients with the identity ledger. -/
def switchingTreeDataOfRawWeights (D : WeakNormalizedData (X := X)) : SwitchingTreeData D :=
  let A := resolventAnchorPoint D.nonempty D.closed D.convex D.selfMap
    D.nonexpansive D.weak_compact
  let U := Ultrafilter.of (atTop : Filter ℕ)
  FullWeightRule.switchingTreeData (FullWeightRule.raw D A) U (Ultrafilter.of_le _)

end MathlibAnnex.Nonexpansive

end
