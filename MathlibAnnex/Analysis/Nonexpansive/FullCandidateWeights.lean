/-
MathlibAnnex. Apache-2.0, see LICENSE.
New generalization for §5.2 of the Exact Mathematics fixed point article, v1.
Adapted from CandidateLevel.lean and CandidateStages.lean in openai/math,
1581d4cbdd69a0faf34b2089614fe2a814316a6a, lean/OAI/Analysis/Nonexpansive/.
See LICENSES/OPENAI_MATH_APACHE_2_0.txt and LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
-/
import MathlibAnnex.Analysis.Nonexpansive.CandidateLedgerJoin

/-!
# Nonnegative coefficients on the full chronological candidate level

The state and selected maps of the actual adaptive run are independent of the
positive perturbation. Use them directly with any admissible coefficients,
including the original ones. The entire list is installed in the new
frontier. The parent groups, records, functionals, budgets and earlier lists
are identical for all these choices at this stage. The next stage uses the
actual evaluator, which can depend on the choice of coefficients.
-/

noncomputable section

namespace MathlibAnnex.Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {D : WeakNormalizedData (X := X)}

namespace CandidateContext

variable (C : CandidateContext D)
variable (A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive))
variable (hanchor : C.anchor = A.x) {τ : ℝ} (hτ : 0 < τ)

/-- The local return with its original coefficients, before adding uniform mass. -/
def rawGroup (p : Fin C.frontier.size) :
    C.ParentReturn (C.parentAt p.val) (C.levelStates A hanchor hτ p.val) τ :=
  C.rawParentReturn A hanchor (C.parentAt p.val) (C.levelStates A hanchor hτ p.val) hτ

theorem rawGroup_record (p : Fin C.frontier.size) (i : Fin (C.groupN A hanchor hτ p)) :
    (C.rawGroup A hanchor hτ p).record i = (C.group A hanchor hτ p).record i := rfl

/-- At each position the state of the original adaptive choice is precisely
the initial segment of the final history at that position. -/
theorem rawGroup_state_eq_prefix (p : Fin C.frontier.size)
    (i : Fin (C.groupN A hanchor hτ p)) :
    ((C.rawGroup A hanchor hτ p).state i.castSucc).entries =
      C.levelPrefix A hanchor hτ (OrderedGroupConcat.group (C.groupN A hanchor hτ) p i) :=
  C.group_state_eq_final_take A hanchor hτ p i

/-- The admissible coefficient vectors on all records of this completed level.
This type involves no support embedding and allows zero entries. -/
structure FullWeights where
  β : ∀ p, Fin (C.groupN A hanchor hτ p) → ℝ
  β_nonneg : ∀ p i, 0 ≤ β p i
  β_sum : ∀ p, ∑ i, β p i = 1
  near : ∀ p, ‖(∑ i, β p i • ((C.group A hanchor hτ p).selected i C.anchor : X)) -
    (C.anchor : X)‖ < τ

/-- A choice without perturbing any coefficient of the actual run. -/
def rawWeights : C.FullWeights A hanchor hτ where
  β p := (C.rawGroup A hanchor hτ p).β
  β_nonneg p := (C.rawGroup A hanchor hτ p).β_nonneg
  β_sum p := (C.rawGroup A hanchor hτ p).β_sum
  near p := (C.rawGroup A hanchor hτ p).near

/-- The positive return on the same records is also admissible. -/
def positiveWeights : C.FullWeights A hanchor hτ where
  β p := (C.group A hanchor hτ p).β
  β_nonneg p := (C.group A hanchor hτ p).β_nonneg
  β_sum p := (C.group A hanchor hτ p).β_sum
  near p := (C.group A hanchor hτ p).near

/-- Install every position in the group, including positions of local weight zero. -/
def fullExtension (B : C.FullWeights A hanchor hτ) : FrontierExtension C.frontier :=
  FrontierExtension.ofGroups C.frontier (C.groupN A hanchor hτ)
    (fun p => (C.group A hanchor hτ p).candidateCount_pos)
    B.β B.β_nonneg B.β_sum
    (fun p => (C.group A hanchor hτ p).selected)
    (fun p i => tailFamily_nonexpansive D.closed D.convex D.selfMap D.nonexpansive
      ((C.group A hanchor hτ p).legal i).1)

/-- For the positive refinement this recovers the actual extension definitionally. -/
theorem fullExtension_positiveWeights :
    C.fullExtension A hanchor hτ (C.positiveWeights A hanchor hτ) =
      C.levelExtension A hanchor hτ := rfl

variable (B : C.FullWeights A hanchor hτ)

theorem fullExtension_length :
    (C.fullExtension A hanchor hτ B).size = (C.finalState A hanchor hτ).entries.length :=
  (C.finalState_length_eq_total A hanchor hτ).symm

theorem fullExtension_weight_group (p : Fin C.frontier.size)
    (i : Fin (C.groupN A hanchor hτ p)) :
    (C.fullExtension A hanchor hτ B).weight
      (OrderedGroupConcat.group (C.groupN A hanchor hτ) p i) = B.β p i :=
  FrontierExtension.groupValue_group _ B.β p i

theorem fullExtension_parent (v : Fin (C.fullExtension A hanchor hτ B).size) :
    (C.fullExtension A hanchor hτ B).parent v =
      (C.levelRecord A hanchor hτ v).parent :=
  (C.levelRecord_parent A hanchor hτ v).symm

theorem fullExtension_map (v : Fin (C.fullExtension A hanchor hτ B).size) :
    (C.fullExtension A hanchor hτ B).map v = (C.levelRecord A hanchor hτ v).map := by
  let s := (OrderedGroupConcat.equiv (C.groupN A hanchor hτ)).symm v
  exact ((C.group A hanchor hτ s.1).record_map s.2).symm

theorem fullExtension_generated (v : Fin (C.fullExtension A hanchor hτ B).size) :
    Generated D.closed D.convex D.selfMap D.nonexpansive
      ((C.fullExtension A hanchor hτ B).map v) := by
  rw [C.fullExtension_map]
  exact (C.levelRecord A hanchor hτ v).generated

theorem fullExtension_near (p : Fin C.frontier.size) :
    ‖((C.fullExtension A hanchor hτ B).childAverage
      (fun v => (C.fullExtension A hanchor hτ B).map v C.anchor) p : X) -
      (C.anchor : X)‖ < τ := by
  unfold fullExtension
  apply FrontierExtension.ofGroups_childAverage_near
  exact B.near

/-- Exactly the original maps are installed at the corresponding earlier
positions. This statement makes no reference to the support of the weights. -/
theorem fullExtension_historyPoint (v : Fin (C.fullExtension A hanchor hτ B).size)
    (i : Fin (C.levelPrefix A hanchor hτ v).length) :
    C.historyPoint (C.levelPrefix A hanchor hτ v) i =
      (C.fullExtension A hanchor hτ B).map (C.levelPrefixInclusion A hanchor hτ v i) C.anchor := by
  rw [historyPoint, C.levelPrefix_get A hanchor hτ v i, C.fullExtension_map A hanchor hτ B
    (C.levelPrefixInclusion A hanchor hτ v i)]

/-- Detection is against the original family of comparisons and uses the
actual label in the new extension. In particular it holds at null children. -/
theorem fullExtension_detector (v : Fin (C.fullExtension A hanchor hτ B).size)
    {z : X} (hz : z ∈ C.detectorSet (C.levelPrefix A hanchor hτ v)) :
    1 - candidateBudget (C.base + v.val) ≤ (C.levelRecord A hanchor hτ v).functional
      (((C.fullExtension A hanchor hτ B).map v C.anchor : X) - z) := by
  rw [C.fullExtension_map]
  exact (C.levelRecord_spec A hanchor hτ v).2.1 _ hz

/-- A zero coefficient leaves the position, label and full previous state intact. -/
theorem fullExtension_zero (p : Fin C.frontier.size) (i : Fin (C.groupN A hanchor hτ p))
    (hz : B.β p i = 0) :
    let v := OrderedGroupConcat.group (C.groupN A hanchor hτ) p i
    (C.fullExtension A hanchor hτ B).weight v = 0 ∧
    (C.fullExtension A hanchor hτ B).parent v = p ∧
    (C.fullExtension A hanchor hτ B).map v C.anchor =
      (C.rawGroup A hanchor hτ p).selected i C.anchor ∧
    C.levelPrefix A hanchor hτ v = ((C.rawGroup A hanchor hτ p).state i.castSucc).entries := by
  refine ⟨(C.fullExtension_weight_group A hanchor hτ B p i).trans hz,
    OrderedGroupConcat.parent_group _ p i, ?_, (C.rawGroup_state_eq_prefix A hanchor hτ p i).symm⟩
  rw [C.fullExtension_map A hanchor hτ B (OrderedGroupConcat.group (C.groupN A hanchor hτ) p i),
    C.levelRecord_group A hanchor hτ p i, (C.group A hanchor hτ p).record_map i]
  rfl

/-- The next frontier is evaluated with these very coefficients. -/
def advanceFull (B : C.FullWeights A hanchor C.runTolerance_pos) : CandidateContext D where
  frontier := (C.fullExtension A hanchor C.runTolerance_pos B).toFrontier
  frontier_generated := C.fullExtension_generated A hanchor C.runTolerance_pos B
  anchor := C.anchor
  terminal := C.terminal
  ultrafilter := C.ultrafilter
  depth := C.depth + 1
  base := C.base + C.candidateCount A hanchor
  ancestors := fun v =>
    let p := (C.fullExtension A hanchor C.runTolerance_pos B).parent v
    C.ancestors p ++ [⟨C.frontier.map p, C.frontier_generated p⟩]

theorem advanceFull_positiveWeights :
    C.advanceFull A hanchor (C.positiveWeights A hanchor C.runTolerance_pos) =
      C.advance A hanchor := rfl

end CandidateContext

end MathlibAnnex.Nonexpansive

end
