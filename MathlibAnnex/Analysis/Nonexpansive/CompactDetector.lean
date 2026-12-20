/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/CompactDetector.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references.
Updated declaration names and their uses in MathlibAnnex.
Public normalized statements now delegate to the weaker hypotheses.
-/
import MathlibAnnex.Analysis.Nonexpansive.Diametral
import MathlibAnnex.Analysis.Nonexpansive.WeakCompactDetector

/-! # Compatibility of the original statements with the weak reduction -/

open Set Filter Topology
namespace MathlibAnnex.Nonexpansive.NormalizedMinimalData
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem uniform_diametral (D : NormalizedMinimalData (X := X)) (a : D.carrier)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y : D.carrier,
      ‖(D.selfMap y : X) - (y : X)‖ ≤ δ →
      1 - η ≤ ‖(y : X) - (a : X)‖ :=
  D.toWeakNormalizedData.uniform_diametral a hη

theorem compact_detector (D : NormalizedMinimalData (X := X))
    {E : Set X} (hE : E.Nonempty) (hEK : E ⊆ D.carrier) (hEc : IsCompact E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : D.carrier,
      ‖(D.selfMap y : X) - (y : X)‖ ≤ δ →
      ∃ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
        ∀ z ∈ E, 1 - ε ≤ f ((y : X) - z) :=
  D.toWeakNormalizedData.compact_detector hE hEK hEc hε

end MathlibAnnex.Nonexpansive.NormalizedMinimalData
