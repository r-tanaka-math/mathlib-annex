/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/Basic.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references. Import the weak closure theorem explicitly.
Updated declaration names and their uses in MathlibAnnex.
-/
import MathlibAnnex.Analysis.Nonexpansive.Definitions
import Mathlib.Analysis.LocallyConvex.WeakSpace

namespace MathlibAnnex

/-!
# Actual norm and weak carriers for the fixed point argument

The public reflexivity predicate uses the continuous bidual.  All maps on
convex sets use their norm subtypes.  Weak convergence takes place on a
separate subtype of `WeakSpace`, so it cannot alter the given norm.
The data structures record conclusions of the reduction from actual
fixed-point-free counterexamples.
-/

noncomputable section

open Set TopologicalSpace
open scoped Pointwise

namespace Nonexpansive

universe u

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {X}

/-- The weak carrier is distinct from the norm subtype `K`. -/
abbrev WeakCarrier (K : Set X) :=
  {x : WeakSpace ℝ X // (toWeakSpace ℝ X).symm x ∈ K}

/-- Change only the carrier; both representatives denote the same point. -/
def normToWeak (K : Set X) : K ≃ WeakCarrier K where
  toFun x := ⟨toWeakSpace ℝ X x, by simp⟩
  invFun x := ⟨(toWeakSpace ℝ X).symm x, x.property⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

@[simp] theorem normToWeak_val (K : Set X) (x : K) :
    ((normToWeak K x : WeakCarrier K) : WeakSpace ℝ X) = toWeakSpace ℝ X x := rfl

@[simp] theorem normToWeak_symm_val (K : Set X) (x : WeakCarrier K) :
    ((normToWeak K).symm x : X) = (toWeakSpace ℝ X).symm x := rfl

/-- Actual weak compactness in the ambient weak topology. -/
def WeaklyCompact (K : Set X) : Prop :=
  IsCompact ((toWeakSpace ℝ X) '' K)

/-- Actual weak closedness in the ambient weak topology. -/
def WeaklyClosed (K : Set X) : Prop :=
  IsClosed ((toWeakSpace ℝ X) '' K)

/-- The norm-closed linear span of the actual differences. -/
def differenceSpan (K : Set X) : Submodule ℝ X :=
  (Submodule.span ℝ (K - K)).topologicalClosure

/-- The entire closed unit ball of the difference span, viewed in `X`. -/
def differenceBall (K : Set X) : Set X :=
  {x | x ∈ differenceSpan K ∧ ‖x‖ ≤ 1}

/-- Invariance for an ambient subset under a map of the norm subtype. -/
def InvariantSubset (K : Set X) (T : K → K) (s : Set X) : Prop :=
  ∀ x : K, (x : X) ∈ s → (T x : X) ∈ s

/-- Minimality concerns genuine norm-closed convex invariant subsets. -/
def MinimalInvariant (K : Set X) (T : K → K) : Prop :=
  ∀ s : Set X, s ⊆ K → s.Nonempty → IsClosed s → Convex ℝ s →
    InvariantSubset K T s → s = K

/-- Structural conclusions obtained from a genuine fixed-point-free map. -/
structure MinimalInvariantData where
  carrier : Set X
  nonempty : carrier.Nonempty
  closed : IsClosed carrier
  bounded : Bornology.IsBounded carrier
  convex : Convex ℝ carrier
  separable : IsSeparable carrier
  weak_compact : WeaklyCompact carrier
  selfMap : carrier → carrier
  nonexpansive : LipschitzWith 1 selfMap
  no_fixed : ∀ x : carrier, selfMap x ≠ x
  minimal : MinimalInvariant carrier selfMap

/-- The normalized reduction data, still in the original ambient norm.
The normalization producer uses an actual scalar homothety of the set. -/
structure NormalizedMinimalData extends MinimalInvariantData (X := X) where
  diam_one : Metric.diam carrier = 1
  z : ℕ → carrier
  dense_z : DenseRange z
  weak_metrizable : MetrizableSpace (WeakCarrier carrier)
  weak_ball_compact : WeaklyCompact (differenceBall carrier)

namespace MinimalInvariantData

instance (D : MinimalInvariantData (X := X)) : Nonempty D.carrier := D.nonempty.to_subtype

instance (D : MinimalInvariantData (X := X)) [CompleteSpace X] : CompleteSpace D.carrier :=
  D.closed.completeSpace_coe

end MinimalInvariantData

namespace NormalizedMinimalData

instance (D : NormalizedMinimalData (X := X)) : Nonempty D.carrier := D.nonempty.to_subtype

instance (D : NormalizedMinimalData (X := X)) [CompleteSpace X] : CompleteSpace D.carrier :=
  D.closed.completeSpace_coe

/-- Every pair of points is at distance at most the normalized diameter. -/
theorem norm_sub_le_one (D : NormalizedMinimalData (X := X)) (x y : D.carrier) :
    ‖(x : X) - (y : X)‖ ≤ 1 := by
  rw [← dist_eq_norm, ← D.diam_one]
  exact Metric.dist_le_diam_of_mem D.bounded x.property y.property

end NormalizedMinimalData

end Nonexpansive

end

end MathlibAnnex
