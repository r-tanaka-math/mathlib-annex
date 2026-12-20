/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibAnnex.Analysis.InnerProductSpace.ConjLinearIsometry

/-! # The literal coordinate conjugation of complex Euclidean space -/

set_option autoImplicit false
noncomputable section

universe u

namespace EuclideanSpace

variable (ι : Type u) [Fintype ι]

/-- The same coordinatewise conjugation in both directions. The Hilbert
norm is the L² norm, not the norm on the unwrapped function space. -/
def coordinateConjugation : EuclideanSpace ℂ ι ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i => star (x i))
  invFun x := WithLp.toLp 2 (fun i => star (x i))
  left_inv x := by ext i; exact star_star (x i)
  right_inv x := by ext i; exact star_star (x i)
  map_add' x y := by
    ext i
    exact map_add (starRingEnd ℂ) (x i) (y i)
  map_smul' c x := by
    ext i
    change star (c * x i) = star c * star (x i)
    exact map_mul (starRingEnd ℂ) c (x i)
  norm_map' x := by
    change ‖(WithLp.toLp 2 (fun i => star (x i)) : EuclideanSpace ℂ ι)‖ = ‖x‖
    simp only [EuclideanSpace.norm_eq, PiLp.toLp_apply, norm_star]

@[simp] theorem coordinateConjugation_apply (x : EuclideanSpace ℂ ι) (i : ι) :
    coordinateConjugation ι x i = star (x i) := rfl

@[simp] theorem coordinateConjugation_symm :
    (coordinateConjugation ι).symm = coordinateConjugation ι := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

theorem coordinateConjugation_involutive : Function.Involutive (coordinateConjugation ι) := by
  intro x
  ext i
  exact star_star (x i)

end EuclideanSpace
