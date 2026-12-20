/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/Model.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references. Replaced the Mathlib umbrella with the normed
module imports for convexity and the continuous bidual.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual

namespace MathlibAnnex

noncomputable section

namespace Nonexpansive

universe u

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Surjectivity of the canonical map into the continuous bidual. -/
def CanonicallyReflexive : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)

variable {X}

/-- Nonexpansiveness is measured in the original ambient norm. -/
def NonexpansiveOn (C : Set X) (F : C → C) : Prop :=
  ∀ a b : C, ‖(F a : X) - (F b : X)‖ ≤ ‖(a : X) - (b : X)‖

/-- Every nonexpansive selfmap of every nonempty closed bounded convex set
has a fixed point, in the norm already carried by `X`. -/
def HasNonexpansiveFixedPointProperty (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (C : Set X), C.Nonempty → IsClosed C → Bornology.IsBounded C →
    Convex ℝ C → ∀ F : C → C, NonexpansiveOn C F → ∃ a : C, F a = a

end Nonexpansive

end

end MathlibAnnex
