/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Squares in a Jordan-stable submodule

Over a characteristic-zero field, Jordan stability implies closure under
arbitrary left multiples of squares.  This uses only the additive module
and associative multiplication; no topology, star, unit, or C-star
hypothesis occurs in the statements.
-/

set_option autoImplicit false
noncomputable section

namespace Submodule

universe u v
variable {R : Type u} {B : Type v} [Field R] [CharZero R]
variable [NonUnitalRing B] [Module R B]

/-- Jordan stability puts every square back into the same actual submodule. -/
theorem mul_self_mem_of_jordanStable (I : Submodule R B)
    (hI : ∀ y : B, ∀ x ∈ I, y * x + x * y ∈ I)
    {x : B} (hx : x ∈ I) : x * x ∈ I := by
  have htwo : (2 : R) • (x * x) ∈ I := by
    simpa only [two_smul] using hI x x hx
  have h := I.smul_mem ((2 : R)⁻¹) htwo
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0),
    one_smul] using h

/-- The commutator identity and the Jordan product together recover a
left multiple of a square.  The multiplier is completely arbitrary. -/
theorem mul_mul_self_mem_of_jordanStable (I : Submodule R B)
    (hI : ∀ y : B, ∀ x ∈ I, y * x + x * y ∈ I)
    (y : B) {x : B} (hx : x ∈ I) : y * (x * x) ∈ I := by
  have hsquare := I.mul_self_mem_of_jordanStable hI hx
  have hcomm : y * (x * x) - (x * x) * y ∈ I := by
    convert hI (y * x - x * y) x hx using 1
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  have hanti : y * (x * x) + (x * x) * y ∈ I := hI y (x * x) hsquare
  have htwo : (2 : R) • (y * (x * x)) ∈ I := by
    convert I.add_mem hanti hcomm using 1
    rw [two_smul]
    abel
  have h := I.smul_mem ((2 : R)⁻¹) htwo
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0),
    one_smul] using h

end Submodule
