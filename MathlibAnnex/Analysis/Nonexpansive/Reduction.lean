/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/Reduction.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references.
Updated declaration names and their uses in MathlibAnnex.
-/
import MathlibAnnex.Analysis.Nonexpansive.MinimalInvariant
import MathlibAnnex.Analysis.Nonexpansive.ScalarNormalization
import MathlibAnnex.Analysis.Nonexpansive.WeakMetric

namespace MathlibAnnex

/-!
# Full reduction of an original-norm counterexample

Starting from the given map, this producer constructs the separable minimal
invariant set, scales its points and conjugates its map in the same ambient
space, and proves the weak compactness and metrizability conclusions.
In particular the compact ball is the entire unit ball of the closed
linear span of the differences; compactness of the minimal set alone
would not supply that conclusion.
-/

noncomputable section

open Set TopologicalSpace

namespace Nonexpansive

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A genuine original-norm fixed-point-free map produces all normalized
minimal invariant data used by the anchor and switching constructions. -/
theorem exists_normalizedMinimalData_of_counterexample
    (hX : CanonicallyReflexive X) {C : Set X}
    (hne : C.Nonempty) (hclosed : IsClosed C)
    (hbounded : Bornology.IsBounded C) (hconvex : Convex ℝ C)
    (F : C → C) (hF : LipschitzWith 1 F) (hno : ∀ x : C, F x ≠ x) :
    Nonempty (NormalizedMinimalData (X := X)) := by
  classical
  obtain ⟨D, _hDC⟩ := exists_minimalInvariantData_of_counterexample
    hX hne hclosed hbounded hconvex F hF hno
  let E := D.scaled hX (Metric.diam D.carrier)⁻¹ (inv_pos.mpr D.diam_pos)
  let : Nonempty E.carrier := E.nonempty.to_subtype
  let : SeparableSpace E.carrier := E.separable.separableSpace
  obtain ⟨z, hz⟩ := exists_dense_seq E.carrier
  exact ⟨{
    toMinimalInvariantData := E
    diam_one := D.scaled_inv_diam hX
    z := z
    dense_z := hz
    weak_metrizable := weakCarrier_metrizable E.separable E.weak_compact
    weak_ball_compact := weaklyCompact_differenceBall hX E.carrier
  }⟩

end Nonexpansive

end

end MathlibAnnex
