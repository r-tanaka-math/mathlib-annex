/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.SplitQuadratic
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A normalized hyperbolic action on the actual Bloch spheres

The six-coordinate linear boost preserves the split quadratic and bilinear
forms. Its positive normalization is an actual equivalence of the product of
Bloch spheres, with addition law and inverse at the negative parameter.
Preservation of a pairwise relation is recorded separately from preservation
of any closure operator; the latter requires the whole graph-family argument.
-/

set_option autoImplicit false
noncomputable section

namespace Projectivization.BlochSphere

abbrev AmbientSpace := EuclideanSpace ℝ (Fin 3)

theorem norm_sq_eq_coordinates (x : AmbientSpace) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Fin.sum_univ_succ, Real.inner_apply, pow_two, add_assoc]

/-- The coordinate sphere is the actual norm-one Euclidean sphere. -/
def unitSphereEquiv : BlochSphere ≃ {x : AmbientSpace // ‖x‖ = 1} where
  toFun p := ⟨p.toEuclidean, by
    have h := norm_toEuclidean_sq p
    nlinarith [norm_nonneg p.toEuclidean]⟩
  invFun x := ⟨x.val 0, x.val 1, x.val 2, by
    rw [← norm_sq_eq_coordinates, x.property]
    norm_num⟩
  left_inv p := by ext <;> rfl
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl

@[simp]
theorem unitSphereEquiv_val (p : BlochSphere) : (unitSphereEquiv p).val = p.toEuclidean := rfl

def pairSphereEquiv : (BlochSphere × BlochSphere) ≃ UnitSpherePair AmbientSpace :=
  unitSphereEquiv.prodCongr unitSphereEquiv

@[simp]
theorem pairSphereEquiv_toVector (p : BlochSphere × BlochSphere) :
    (pairSphereEquiv p).toVector = (p.1.toEuclidean, p.2.toEuclidean) := rfl

/-- The unnormalized six-coordinate boost. -/
def boostVector (t : ℝ) (p : AmbientSpace × AmbientSpace) : AmbientSpace × AmbientSpace :=
  (!₂[Real.cosh t * p.1 0 + Real.sinh t * p.2 0, p.1 1, p.1 2],
   !₂[Real.sinh t * p.1 0 + Real.cosh t * p.2 0, p.2 1, p.2 2])

@[simp]
theorem boostVector_zero (p : AmbientSpace × AmbientSpace) : boostVector 0 p = p := by
  ext i <;> fin_cases i <;> simp [boostVector]

theorem boostVector_add (t u : ℝ) (p : AmbientSpace × AmbientSpace) :
    boostVector t (boostVector u p) = boostVector (t + u) p := by
  ext i <;> fin_cases i <;>
    simp [boostVector, Real.cosh_add, Real.sinh_add] <;> ring

theorem boostVector_norm_sq_sub_norm_sq (t : ℝ) (p : AmbientSpace × AmbientSpace) :
    ‖(boostVector t p).1‖ ^ 2 - ‖(boostVector t p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by
  simp only [norm_sq_eq_coordinates]
  change
    ((Real.cosh t * p.1 0 + Real.sinh t * p.2 0) ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) -
      ((Real.sinh t * p.1 0 + Real.cosh t * p.2 0) ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) = _
  linear_combination (p.1 0 ^ 2 - p.2 0 ^ 2) * Real.cosh_sq_sub_sinh_sq t

/-- The explicit boost, with its exact inverse, in the split quadratic group. -/
def boost (t : ℝ) : SplitQuadraticIsometry AmbientSpace where
  toLinearEquiv :=
    { toFun := boostVector t
      invFun := boostVector (-t)
      left_inv p := by rw [boostVector_add, neg_add_cancel, boostVector_zero]
      right_inv p := by rw [boostVector_add, add_neg_cancel, boostVector_zero]
      map_add' p q := by
        ext i <;> fin_cases i <;> simp [boostVector] <;> ring
      map_smul' c p := by
        ext i <;> fin_cases i <;> simp [boostVector] <;> ring }
  norm_sq_sub_norm_sq' := boostVector_norm_sq_sub_norm_sq t

@[simp]
theorem boost_apply (t : ℝ) (p : AmbientSpace × AmbientSpace) :
    (boost t).toLinearEquiv p = boostVector t p := rfl

@[simp]
theorem boost_symm (t : ℝ) : (boost t).symm = boost (-t) := by
  apply SplitQuadraticIsometry.ext
  apply LinearEquiv.ext
  intro p
  rfl

@[simp]
theorem boost_zero : boost 0 = SplitQuadraticIsometry.refl AmbientSpace := by
  apply SplitQuadraticIsometry.ext
  apply LinearEquiv.ext
  intro p
  exact boostVector_zero p

theorem boost_trans (t u : ℝ) : (boost u).trans (boost t) = boost (t + u) := by
  apply SplitQuadraticIsometry.ext
  apply LinearEquiv.ext
  intro p
  exact boostVector_add t u p

/-- The denominator used for both sphere coordinates. -/
def boostDenominator (t : ℝ) (p : BlochSphere × BlochSphere) : ℝ :=
  ‖(boostVector t (p.1.toEuclidean, p.2.toEuclidean)).1‖

theorem boostDenominator_pos (t : ℝ) (p : BlochSphere × BlochSphere) :
    0 < boostDenominator t p :=
  (boost t).mapSphere_denominator_pos (pairSphereEquiv p)

/-- The same normalization on the actual Bloch-sphere product. -/
def boostEquiv (t : ℝ) : (BlochSphere × BlochSphere) ≃ (BlochSphere × BlochSphere) :=
  pairSphereEquiv.trans ((boost t).sphereEquiv.trans pairSphereEquiv.symm)

theorem boostEquiv_toVector (t : ℝ) (p : BlochSphere × BlochSphere) :
    (pairSphereEquiv (boostEquiv t p)).toVector =
      (boostDenominator t p)⁻¹ • boostVector t (p.1.toEuclidean, p.2.toEuclidean) := by
  simp only [boostEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] <;> rfl

@[simp]
theorem boostEquiv_zero (p : BlochSphere × BlochSphere) : boostEquiv 0 p = p := by
  apply pairSphereEquiv.injective
  simp only [boostEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk, boost_zero,
    SplitQuadraticIsometry.sphereEquiv, SplitQuadraticIsometry.mapSphere_refl]

theorem boostEquiv_add (t u : ℝ) (p : BlochSphere × BlochSphere) :
    boostEquiv t (boostEquiv u p) = boostEquiv (t + u) p := by
  apply pairSphereEquiv.injective
  simp only [boostEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
    SplitQuadraticIsometry.sphereEquiv]
  rw [← SplitQuadraticIsometry.mapSphere_trans, boost_trans]

@[simp]
theorem boostEquiv_symm_apply (t : ℝ) (p : BlochSphere × BlochSphere) :
    (boostEquiv t).symm p = boostEquiv (-t) p := by
  apply (boostEquiv t).injective
  rw [Equiv.apply_symm_apply, boostEquiv_add, add_neg_cancel, boostEquiv_zero]

def simultaneousAntipode (p : BlochSphere × BlochSphere) : BlochSphere × BlochSphere :=
  (p.1.antipode, p.2.antipode)

theorem pairSphereEquiv_antipode (p : BlochSphere × BlochSphere) :
    pairSphereEquiv (simultaneousAntipode p) = (pairSphereEquiv p).antipode := by
  apply UnitSpherePair.toVector_injective
  ext i <;> fin_cases i <;> rfl

theorem boostEquiv_antipode (t : ℝ) (p : BlochSphere × BlochSphere) :
    boostEquiv t (simultaneousAntipode p) = simultaneousAntipode (boostEquiv t p) := by
  apply pairSphereEquiv.injective
  simpa only [boostEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
    pairSphereEquiv_antipode, SplitQuadraticIsometry.sphereEquiv] using
    (boost t).mapSphere_antipode (pairSphereEquiv p)

def splitBilinear (p q : AmbientSpace × AmbientSpace) : ℝ :=
  inner ℝ p.1 q.1 - inner ℝ p.2 q.2

theorem splitBilinear_coordinates (p q : AmbientSpace × AmbientSpace) :
    splitBilinear p q =
      (p.1 0 * q.1 0 + p.1 1 * q.1 1 + p.1 2 * q.1 2) -
      (p.2 0 * q.2 0 + p.2 1 * q.2 1 + p.2 2 * q.2 2) := by
  simp [splitBilinear, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply, add_assoc, mul_comm]

theorem splitBilinear_boostVector (t : ℝ) (p q : AmbientSpace × AmbientSpace) :
    splitBilinear (boostVector t p) (boostVector t q) = splitBilinear p q := by
  simp only [splitBilinear_coordinates]
  change
    ((Real.cosh t * p.1 0 + Real.sinh t * p.2 0) *
        (Real.cosh t * q.1 0 + Real.sinh t * q.2 0) +
        p.1 1 * q.1 1 + p.1 2 * q.1 2) -
      ((Real.sinh t * p.1 0 + Real.cosh t * p.2 0) *
        (Real.sinh t * q.1 0 + Real.cosh t * q.2 0) +
        p.2 1 * q.2 1 + p.2 2 * q.2 2) = _
  linear_combination (p.1 0 * q.1 0 - p.2 0 * q.2 0) * Real.cosh_sq_sub_sinh_sq t

theorem splitBilinear_smul (a b : ℝ) (p q : AmbientSpace × AmbientSpace) :
    splitBilinear (a • p) (b • q) = a * b * splitBilinear p q := by
  simp only [splitBilinear_coordinates]
  change (a * p.1 0 * (b * q.1 0) + a * p.1 1 * (b * q.1 1) +
    a * p.1 2 * (b * q.1 2)) -
    (a * p.2 0 * (b * q.2 0) + a * p.2 1 * (b * q.2 1) +
    a * p.2 2 * (b * q.2 2)) = _
  ring

theorem splitBilinear_pairSphereEquiv (p q : BlochSphere × BlochSphere) :
    splitBilinear (pairSphereEquiv p).toVector (pairSphereEquiv q).toVector =
      dot p.1 q.1 - dot p.2 q.2 := by
  simp only [pairSphereEquiv_toVector, splitBilinear, inner_toEuclidean]

/-- Pairwise transition equality is preserved; no full closure assertion is
inferred from this theorem alone. -/
theorem boostEquiv_dot_eq_iff (t : ℝ) (p q : BlochSphere × BlochSphere) :
    dot (boostEquiv t p).1 (boostEquiv t q).1 =
        dot (boostEquiv t p).2 (boostEquiv t q).2 ↔ dot p.1 q.1 = dot p.2 q.2 := by
  have hz :
      splitBilinear (pairSphereEquiv (boostEquiv t p)).toVector
          (pairSphereEquiv (boostEquiv t q)).toVector = 0 ↔
        splitBilinear (pairSphereEquiv p).toVector (pairSphereEquiv q).toVector = 0 := by
    rw [boostEquiv_toVector, boostEquiv_toVector, splitBilinear_smul,
      splitBilinear_boostVector]
    have hp := (boostDenominator_pos t p).ne'
    have hq := (boostDenominator_pos t q).ne'
    simp only [mul_eq_zero, inv_eq_zero, hp, hq, false_or] <;> rfl
  simpa only [splitBilinear_pairSphereEquiv, sub_eq_zero] using hz

end Projectivization.BlochSphere
