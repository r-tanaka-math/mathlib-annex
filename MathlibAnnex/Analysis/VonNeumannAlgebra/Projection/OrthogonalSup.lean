/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.VonNeumannAlgebra.Projection.SpectralCutoff

/-!
# Orthogonality and actual projection suprema

These are formulas for the existing represented projection suprema and
supports in a concrete von Neumann algebra. Arbitrary index universes and
empty families are allowed. No atomic-faithfulness premise is used.
-/

set_option autoImplicit false
noncomputable section

namespace VonNeumannAlgebra

universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonality of two actual projections is complement order. -/
theorem projection_mul_eq_zero_iff_le_one_sub (M : VonNeumannAlgebra H)
    {p q : M.toStarSubalgebra} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p * q = 0 ↔ p ≤ 1 - q := by
  rw [hp.le_iff_mul_eq_left hq.one_sub, mul_sub, mul_one, sub_eq_self]

/-- Orthogonality of the actual projection supremum is tested on all
displayed members, including an empty family. -/
theorem iSupProjection_mul_eq_zero_iff (M : VonNeumannAlgebra H)
    {ι : Type v} (p : ι → M.toStarSubalgebra) (hp : ∀ i, IsStarProjection (p i))
    {q : M.toStarSubalgebra} (hq : IsStarProjection q) :
    M.iSupProjection p hp * q = 0 ↔ ∀ i, p i * q = 0 := by
  rw [projection_mul_eq_zero_iff_le_one_sub M (M.isStarProjection_iSupProjection p hp) hq]
  constructor
  · intro h i
    exact (projection_mul_eq_zero_iff_le_one_sub M (hp i) hq).mpr
      ((M.le_iSupProjection p hp i).trans h)
  · intro h
    apply M.iSupProjection_le p hp hq.one_sub
    intro i
    exact (projection_mul_eq_zero_iff_le_one_sub M (hp i) hq).mp (h i)

theorem mul_iSupProjection_eq_zero_iff (M : VonNeumannAlgebra H)
    {ι : Type v} {p : M.toStarSubalgebra} (hp : IsStarProjection p)
    (q : ι → M.toStarSubalgebra) (hq : ∀ i, IsStarProjection (q i)) :
    p * M.iSupProjection q hq = 0 ↔ ∀ i, p * q i = 0 := by
  have hsup := M.isStarProjection_iSupProjection q hq
  constructor
  · intro h i
    have hs : M.iSupProjection q hq * p = 0 := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq, hsup.isSelfAdjoint.star_eq,
        star_zero] using congrArg star h
    have hi := (iSupProjection_mul_eq_zero_iff M q hq hp).mp hs i
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, (hq i).isSelfAdjoint.star_eq,
      star_zero] using congrArg star hi
  · intro h
    have hs : M.iSupProjection q hq * p = 0 := by
      apply (iSupProjection_mul_eq_zero_iff M q hq hp).mpr
      intro i
      simpa only [star_mul, hp.isSelfAdjoint.star_eq, (hq i).isSelfAdjoint.star_eq,
        star_zero] using congrArg star (h i)
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hsup.isSelfAdjoint.star_eq,
      star_zero] using congrArg star hs

theorem iSupProjection_mul_iSupProjection_eq_zero_iff (M : VonNeumannAlgebra H)
    {ι : Type v} {κ : Type w}
    (p : ι → M.toStarSubalgebra) (hp : ∀ i, IsStarProjection (p i))
    (q : κ → M.toStarSubalgebra) (hq : ∀ j, IsStarProjection (q j)) :
    M.iSupProjection p hp * M.iSupProjection q hq = 0 ↔
      ∀ i j, p i * q j = 0 := by
  rw [iSupProjection_mul_eq_zero_iff M p hp (M.isStarProjection_iSupProjection q hq)]
  apply forall_congr'
  intro i
  exact mul_iSupProjection_eq_zero_iff M (hp i) q hq

/-- Left support orthogonality is precisely the actual Gram-product zero
condition; no closed-range hypothesis is inserted. -/
theorem leftSupport_mul_leftSupport_eq_zero_iff (M : VonNeumannAlgebra H)
    (x y : M.toStarSubalgebra) :
    M.leftSupport x * M.leftSupport y = 0 ↔ star x * y = 0 := by
  have hpx := M.isStarProjection_leftSupport x
  have hpy := M.isStarProjection_leftSupport y
  constructor
  · intro h
    have hx : star x * M.leftSupport x = star x := by
      simpa only [star_mul, hpx.isSelfAdjoint.star_eq] using congrArg star (M.leftSupport_mul x)
    calc
      star x * y = (star x * M.leftSupport x) * (M.leftSupport y * y) := by
        rw [hx, M.leftSupport_mul y]
      _ = star x * (M.leftSupport x * M.leftSupport y) * y := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · intro h
    have hxy : M.leftSupport x * y = 0 := by
      rw [← M.rightSupport_star x, M.rightSupport_mul_eq_zero_iff]
      exact h
    have hyx : star y * M.leftSupport x = 0 := by
      simpa only [star_mul, hpx.isSelfAdjoint.star_eq, star_zero] using congrArg star hxy
    have hpyx : M.leftSupport y * M.leftSupport x = 0 := by
      rw [← M.rightSupport_star y, M.rightSupport_mul_eq_zero_iff]
      exact hyx
    simpa only [star_mul, hpx.isSelfAdjoint.star_eq, hpy.isSelfAdjoint.star_eq,
      star_zero] using congrArg star hpyx

end VonNeumannAlgebra
