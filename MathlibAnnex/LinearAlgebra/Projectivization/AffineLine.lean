/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! # An injective affine chart in a projective line -/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u v
variable {𝕜 : Type u} [Field 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]

theorem add_smul_ne_zero_of_linearIndependent (x y : E)
    (hxy : LinearIndependent 𝕜 ![x, y]) (t : 𝕜) : x + t • y ≠ 0 := by
  intro h
  have hc := (LinearIndependent.pair_iff.mp hxy) 1 t (by simpa only [one_smul] using h)
  exact one_ne_zero hc.1

def affineLine (x y : E) (hxy : LinearIndependent 𝕜 ![x, y]) (t : 𝕜) : ℙ 𝕜 E :=
  mk 𝕜 (x + t • y) (add_smul_ne_zero_of_linearIndependent x y hxy t)

theorem affineLine_injective (x y : E) (hxy : LinearIndependent 𝕜 ![x, y]) :
    Function.Injective (affineLine x y hxy) := by
  intro s t h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' 𝕜 _ _ _ _).mp h
  have hsum : c • x + (c * t) • y = x + s • y := by
    simpa only [smul_add, smul_smul] using hc
  have hzero : (c - 1) • x + (c * t - s) • y = 0 := by
    calc
      (c - 1) • x + (c * t - s) • y =
          (c • x + (c * t) • y) - (x + s • y) := by
        simp only [sub_smul, one_smul]
        abel
      _ = 0 := sub_eq_zero.mpr hsum
  have hcoeff := (LinearIndependent.pair_iff.mp hxy) (c - 1) (c * t - s) hzero
  have hc1 : c = 1 := sub_eq_zero.mp hcoeff.1
  have hct : c * t = s := sub_eq_zero.mp hcoeff.2
  simpa only [hc1, one_mul] using hct.symm

theorem infinite_range_affineLine [Infinite 𝕜] (x y : E)
    (hxy : LinearIndependent 𝕜 ![x, y]) :
    (Set.range (affineLine x y hxy)).Infinite :=
  Set.infinite_range_of_injective (affineLine_injective x y hxy)

end Projectivization
