/-
MathlibAnnex. Apache-2.0, see LICENSE.
Specializations of the ported API from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
in lean/OAI/Analysis/Nonexpansive/{Anchor,Resolvents,GeneratedMaps,TailMaps,TerminalSequence}.lean.
The compactness assumption concerns the domain. The same anchor and terminal
sequence serve for every generated map.
Updated declaration names and their uses in MathlibAnnex.
-/
import MathlibAnnex.Analysis.Nonexpansive.WeakReduction
import MathlibAnnex.Analysis.Nonexpansive.WeakCompactDetector
import MathlibAnnex.Analysis.Nonexpansive.Anchor
import MathlibAnnex.Analysis.Nonexpansive.TerminalSequence

/-!
# Analytic inputs for the switching construction on a weakly compact domain

The detector `WeakNormalizedData.compact_detector` uses only the diameter lemma.
Completeness is used below for the contraction defining the resolvent.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace MathlibAnnex.Nonexpansive.WeakNormalizedData

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable (D : WeakNormalizedData (X := X))

/-- The resolvent at a positive integer index. -/
def resolventMap (n : ℕ) (hn : 1 ≤ n) : D.carrier → D.carrier :=
  resolvent D.closed D.convex D.selfMap D.nonexpansive n hn

theorem resolventMap_equation (n : ℕ) (hn : 1 ≤ n) (a : D.carrier) :
    (D.resolventMap n hn a : X) = (n : ℝ)⁻¹ • (a : X) +
      (1 - (n : ℝ)⁻¹) • (D.selfMap (D.resolventMap n hn a) : X) :=
  resolvent_equation D.closed D.convex D.selfMap D.nonexpansive n hn a

theorem resolventMap_unique (n : ℕ) (hn : 1 ≤ n) (a v : D.carrier)
    (hv : (v : X) = (n : ℝ)⁻¹ • (a : X) + (1 - (n : ℝ)⁻¹) • (D.selfMap v : X)) :
    v = D.resolventMap n hn a :=
  resolvent_unique D.closed D.convex D.selfMap D.nonexpansive n hn a v hv

theorem lipschitzWith_resolventMap (n : ℕ) (hn : 1 ≤ n) : LipschitzWith 1 (D.resolventMap n hn) :=
  resolvent_nonexpansive D.closed D.convex D.selfMap D.nonexpansive n hn

theorem resolventMap_defect_le (n : ℕ) (hn : 1 ≤ n) (a : D.carrier) :
    ‖(D.selfMap (D.resolventMap n hn a) : X) - (D.resolventMap n hn a : X)‖ ≤ 1 / (n : ℝ) :=
  resolvent_defect_le D.closed D.convex D.selfMap D.nonexpansive D.norm_sub_le_one n hn a

theorem resolventMap_displacement_le (n : ℕ) (hn : 1 ≤ n) (a : D.carrier) :
    ‖(D.resolventMap n hn a : X) - (a : X)‖ ≤ ((n : ℝ) - 1) * ‖(D.selfMap a : X) - (a : X)‖ :=
  resolvent_displacement_le D.closed D.convex D.selfMap D.nonexpansive n hn a

/-- The generated family retains the original finite constructors. -/
abbrev IsGenerated := Generated D.closed D.convex D.selfMap D.nonexpansive

theorem lipschitzWith_of_isGenerated {G : D.carrier → D.carrier} (hG : D.IsGenerated G) :
    LipschitzWith 1 G :=
  generated_nonexpansive hG

theorem exists_displacement_bound_of_isGenerated {G : D.carrier → D.carrier} (hG : D.IsGenerated G) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : D.carrier,
      ‖(G a : X) - (a : X)‖ ≤ c * ‖(D.selfMap a : X) - (a : X)‖ :=
  generated_displacement hG

/-- Tail index zero is allowed. Every outer resolvent still has positive index. -/
abbrev tail := tailFamily D.closed D.convex D.selfMap D.nonexpansive

theorem isGenerated_of_mem_tail {m : ℕ} {H : D.carrier → D.carrier} (hH : H ∈ D.tail m) :
    D.IsGenerated H :=
  tailFamily_generated D.closed D.convex D.selfMap D.nonexpansive hH

theorem tail_antitone : Antitone D.tail :=
  tailFamily_antitone D.closed D.convex D.selfMap D.nonexpansive

theorem tail_defect_le {m : ℕ} (hm : 1 ≤ m) {H : D.carrier → D.carrier}
    (hH : H ∈ D.tail m) (a : D.carrier) :
    ‖(D.selfMap (H a) : X) - (H a : X)‖ ≤ 1 / (m : ℝ) :=
  tailFamily_defect_le D.closed D.convex D.selfMap D.nonexpansive D.norm_sub_le_one hm hH a

theorem tail_comp_right {m : ℕ} {H G : D.carrier → D.carrier}
    (hH : H ∈ D.tail m) (hG : D.IsGenerated G) : H ∘ G ∈ D.tail m :=
  tailFamily_precomp D.closed D.convex D.selfMap D.nonexpansive hH hG

/-- Choose once, before selecting any terminal or generated map. -/
def anchor : AnchorPoint D.tail :=
  Classical.choice (exists_anchorPoint D.closed D.convex D.selfMap D.nonexpansive
    D.nonempty D.weak_compact)

theorem anchor_mem : (D.anchor.x : X) ∈ closure (convexHull ℝ D.anchor.tailSet) :=
  D.anchor.mem_closedConvexHull

/-- Realize every weak neighbourhood by an actual tail map at the chosen point. -/
theorem exists_tail_in_nhds (m : ℕ) (d : D.anchor.tailSet) {U : Set (WeakCarrier D.carrier)}
    (hU : U ∈ 𝓝 (normToWeak D.carrier ⟨d, D.anchor.tailSet_subset d.property⟩)) :
    ∃ H ∈ D.tail m, normToWeak D.carrier (H D.anchor.x) ∈ U := by
  have h := D.anchor.tail_closure (m + 1) (Nat.succ_pos m) d
  obtain ⟨_, hu, H, hH, rfl⟩ := mem_closure_iff_nhds.mp h U hU
  exact ⟨H, D.tail_antitone (Nat.le_succ m) hH, hu⟩

/-- The article indexes from one. Here the zeroth term uses the first resolvent. -/
def terminal : ℕ → D.carrier :=
  terminalSequence D.closed D.convex D.selfMap D.nonexpansive D.anchor.x

theorem terminal_eq (j : ℕ) : D.terminal j = D.resolventMap (j + 1) (Nat.succ_pos j) D.anchor.x :=
  rfl

theorem terminal_displacement_tendsto {G : D.carrier → D.carrier} (hG : D.IsGenerated G) :
    Tendsto (fun j => ‖(G (D.terminal j) : X) - (D.terminal j : X)‖) atTop (𝓝 0) :=
  terminalSequence_generated_displacement_tendsto D.closed D.convex D.selfMap D.nonexpansive
    D.norm_sub_le_one hG D.anchor.x

end MathlibAnnex.Nonexpansive.WeakNormalizedData
end
