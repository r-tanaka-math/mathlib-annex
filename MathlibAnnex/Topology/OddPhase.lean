/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# An odd nonvanishing phase cannot have a continuous real angle

On a preconnected space, a continuous real function has the same value at some
point and its image under a continuous involution. Apply the intermediate
value theorem to the difference. Consequently an odd, nowhere-zero complex
function has no continuous exponential angle. This avoids an auxiliary choice
of an integer winding function.

The theorem is not a no-section theorem for `PU(2)`: constructing an odd phase
from an actual section and proving an angle-lifting theorem on the actual
three-sphere remain distinct topology obligations.
-/

set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X] [PreconnectedSpace X]

namespace Continuous

theorem exists_apply_involution_eq (θ : X → ℝ) (hθ : Continuous θ)
    (ι : X → X) (hι : Continuous ι) (hinv : Function.Involutive ι) (x : X) :
    ∃ y : X, θ (ι y) = θ y := by
  let d : X → ℝ := fun y => θ (ι y) - θ y
  have hd : Continuous d := (hθ.comp hι).sub hθ
  have hsign (y : X) : d (ι y) = -d y := by
    dsimp [d]
    rw [hinv y, neg_sub]
  have hz : ∃ y : X, d y = 0 := by
    rcases le_total (d x) 0 with hx | hx
    · apply intermediate_value_univ x (ι x) hd
      exact ⟨hx, by rw [hsign]; linarith⟩
    · apply intermediate_value_univ (ι x) x hd
      exact ⟨by rw [hsign]; linarith, hx⟩
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, sub_eq_zero.mp hy⟩

end Continuous

namespace Complex

/-- The obstruction applies without assuming any regularity of the phase
itself; a proposed continuous angle already gives the needed regularity. -/
theorem not_exists_continuous_angle_of_odd
    (ι : X → X) (hι : Continuous ι) (hinv : Function.Involutive ι) (x : X)
    (f : X → ℂ) (hf : ∀ y, f y ≠ 0) (hodd : ∀ y, f (ι y) = -f y) :
    ¬ ∃ θ : X → ℝ, Continuous θ ∧
      ∀ y, Complex.exp ((θ y : ℂ) * Complex.I) = f y := by
  rintro ⟨θ, hθ, hphase⟩
  obtain ⟨y, hy⟩ := Continuous.exists_apply_involution_eq θ hθ ι hι hinv x
  have heq : f y = -f y := by
    calc
      f y = Complex.exp ((θ y : ℂ) * Complex.I) := (hphase y).symm
      _ = Complex.exp ((θ (ι y) : ℂ) * Complex.I) := by rw [hy]
      _ = f (ι y) := hphase (ι y)
      _ = -f y := hodd y
  apply hf y
  linear_combination (1 / 2 : ℂ) * heq

/-- Direct specialization to an exponential phase. -/
theorem not_odd_exp_continuous_angle
    (θ : X → ℝ) (hθ : Continuous θ)
    (ι : X → X) (hι : Continuous ι) (hinv : Function.Involutive ι) (x : X) :
    ¬ ∀ y, Complex.exp ((θ (ι y) : ℂ) * Complex.I) =
      -Complex.exp ((θ y : ℂ) * Complex.I) := by
  intro hodd
  exact not_exists_continuous_angle_of_odd ι hι hinv x
    (fun y => Complex.exp ((θ y : ℂ) * Complex.I))
    (fun _ => Complex.exp_ne_zero _) hodd ⟨θ, hθ, fun _ => rfl⟩

end Complex
