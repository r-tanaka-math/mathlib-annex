/-
MathlibAnnex. Apache-2.0, see LICENSE.
Connections to the port of openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a,
lean/OAI/Analysis/Nonexpansive/{Basic,Model,Main,WeakCompactness}.lean.
Uses the existing continuous-bidual predicate and the ported theorems.
Updated declaration names and their uses in MathlibAnnex.
-/
import MathlibAnnex.Analysis.Nonexpansive.ReflexiveFixedPoint
import MathlibAnnex.Analysis.Nonexpansive.WeakReduction
import MathlibAnnex.Analysis.Normed.Operator.WeakCompact

/-! # The continuous-bidual interface to the reflexive argument -/

noncomputable section
namespace MathlibAnnex.Nonexpansive
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Both predicates use the actual canonical map into the continuous bidual. -/
theorem canonicallyReflexive_iff_isReflexive :
    CanonicallyReflexive X ↔ WeakCompact.IsReflexive (𝕜 := ℝ) X := Iff.rfl

/-- Reflexivity supplies the additional compactness used by the branch argument. -/
def WeakNormalizedData.ofReflexive (D : WeakNormalizedData (X := X))
    (hX : WeakCompact.IsReflexive (𝕜 := ℝ) X) : NormalizedMinimalData (X := X) :=
  D.withCompactBall (weaklyCompact_differenceBall hX D.carrier)

variable [CompleteSpace X]

/-- Recover the original conclusion through the new reduction and the separate
reflexive compactness argument. -/
theorem exists_fixedPoint_of_isReflexive
    (hX : WeakCompact.IsReflexive (𝕜 := ℝ) X) (C : Set X)
    (hne : C.Nonempty) (hclosed : IsClosed C) (hbounded : Bornology.IsBounded C)
    (hconvex : Convex ℝ C) (F : C → C) (hF : LipschitzWith 1 F) :
    ∃ a : C, F a = a := by
  by_contra h
  obtain ⟨D⟩ := exists_weakNormalizedData_of_counterexample hne
    (weaklyCompact_of_closed_bounded_convex hX hclosed hbounded hconvex)
    hconvex F hF (fun x hx => h ⟨x, hx⟩)
  exact normalizedMinimalData_false (D.ofReflexive hX)

end MathlibAnnex.Nonexpansive
end
