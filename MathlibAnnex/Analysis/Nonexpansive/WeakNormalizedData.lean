/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/Basic.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Separate the final compactness hypothesis and
identify the original record with the corresponding subtype.
Updated declaration names and their uses in MathlibAnnex.
-/
import MathlibAnnex.Analysis.Nonexpansive.MinimalInvariantData

/-!
# Minimal data for the weak fixed-point problem

The compact set here is the domain of the normalized map. Compactness of
the entire difference ball is an extra condition in the reflexive argument.
-/

noncomputable section
open TopologicalSpace
namespace MathlibAnnex.Nonexpansive

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A minimal invariant set of diameter one with a fixed norm-dense sequence. -/
structure WeakNormalizedData extends MinimalInvariantData (X := X) where
  diam_one : Metric.diam carrier = 1
  z : ℕ → carrier
  dense_z : DenseRange z
  weak_metrizable : MetrizableSpace (WeakCarrier carrier)

namespace WeakNormalizedData

instance (D : WeakNormalizedData (X := X)) : Nonempty D.carrier := D.nonempty.to_subtype

instance (D : WeakNormalizedData (X := X)) [CompleteSpace X] : CompleteSpace D.carrier :=
  D.closed.completeSpace_coe

/-- The bound needed for the resolvent and detector estimates. -/
theorem norm_sub_le_one (D : WeakNormalizedData (X := X)) (x y : D.carrier) :
    ‖(x : X) - (y : X)‖ ≤ 1 := by
  rw [← dist_eq_norm, ← D.diam_one]
  exact Metric.dist_le_diam_of_mem D.bounded x.property y.property

/-- Supply the extra hypothesis only when entering the original argument. -/
def withCompactBall (D : WeakNormalizedData (X := X))
    (h : WeaklyCompact (differenceBall D.carrier)) : NormalizedMinimalData (X := X) :=
  ⟨D.toMinimalInvariantData, D.diam_one, D.z, D.dense_z, D.weak_metrizable, h⟩

end WeakNormalizedData

/-- Forget the compactness of the difference ball. -/
def NormalizedMinimalData.toWeakNormalizedData (D : NormalizedMinimalData (X := X)) :
    WeakNormalizedData (X := X) :=
  ⟨D.toMinimalInvariantData, D.diam_one, D.z, D.dense_z, D.weak_metrizable⟩

/-- Restoring precisely the omitted condition recovers the original data. -/
def normalizedMinimalDataEquiv :
    NormalizedMinimalData (X := X) ≃
      {D : WeakNormalizedData (X := X) // WeaklyCompact (differenceBall D.carrier)} where
  toFun D := ⟨D.toWeakNormalizedData, D.weak_ball_compact⟩
  invFun D := D.val.withCompactBall D.property
  left_inv D := by cases D; rfl
  right_inv D := by cases D; rfl

end MathlibAnnex.Nonexpansive
end
