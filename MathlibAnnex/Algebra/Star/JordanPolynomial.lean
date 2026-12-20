/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Algebra.Star.JordanHom
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Polynomial calculus for the same Jordan star homomorphism -/

set_option autoImplicit false
noncomputable section

namespace JordanStarHom

universe uR uA uB
variable {R : Type uR} {A : Type uA} {B : Type uB}
variable [Field R] [CharZero R] [Ring A] [Ring B] [Star A] [Star B]
  [Algebra R A] [Algebra R B]

/-- Although a Jordan homomorphism need not preserve arbitrary products,
it preserves every polynomial in one specified element. -/
theorem map_aeval (f : JordanStarHom R A B) (x : A) (p : Polynomial R) :
    f (Polynomial.aeval x p) = Polynomial.aeval (f x) p := by
  induction p using Polynomial.induction_on with
  | C r => simpa only [Polynomial.aeval_C] using f.map_algebraMap r
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r _ =>
      simp only [map_mul, Polynomial.aeval_C, _root_.map_pow, Polynomial.aeval_X]
      rw [← Algebra.smul_def, map_smul, f.map_pow, Algebra.smul_def]

end JordanStarHom
