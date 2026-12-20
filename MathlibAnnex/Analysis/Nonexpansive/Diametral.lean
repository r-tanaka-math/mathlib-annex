/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/Diametral.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references.
Updated declaration names and their uses in MathlibAnnex.
Public normalized statements now delegate to the weaker hypotheses.
-/
import MathlibAnnex.Analysis.Nonexpansive.WeakDiametral

/-! # Compatibility of the original statements with the weak reduction -/

open Set Filter Topology
namespace MathlibAnnex.Nonexpansive.NormalizedMinimalData
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem image_hull_eq (D : NormalizedMinimalData (X := X)) :
    closure (convexHull ℝ (Set.range (fun x : D.carrier => (D.selfMap x : X)))) = D.carrier :=
  D.toWeakNormalizedData.image_hull_eq

theorem diametral (D : NormalizedMinimalData (X := X)) (u : ℕ → D.carrier)
    (hu : Tendsto (fun n => ‖(D.selfMap (u n) : X) - (u n : X)‖) atTop (𝓝 0))
    (z : D.carrier) :
    Tendsto (fun n => ‖(u n : X) - (z : X)‖) atTop (𝓝 1) :=
  D.toWeakNormalizedData.diametral u hu z

end MathlibAnnex.Nonexpansive.NormalizedMinimalData
