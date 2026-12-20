/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoost
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterRulings

/-!
# Explicit witnesses for loss of a ruling under a nonzero boost

The three sphere points are those in the manuscript. The first two start on
one ruling; their images differ in both coordinates. The third point is fixed
and is distinct from both images. The concrete calculation does not assume a
classification of closure automorphisms.
-/

set_option autoImplicit false
noncomputable section

namespace Projectivization.BlochSphere

def boostLatitude (t : ℝ) : BlochSphere where
  x := Real.sinh t / Real.cosh t
  y := (Real.cosh t)⁻¹
  z := 0
  sq_norm := by
    have hc := (Real.cosh_pos t).ne'
    have h := Real.cosh_sq_sub_sinh_sq t
    field_simp [hc]
    nlinarith

def boostWitnessP : BlochSphere × BlochSphere := (axis 1, axis 0)
def boostWitnessQ : BlochSphere × BlochSphere := (axis 1, (axis 0).antipode)
def boostWitnessR : BlochSphere × BlochSphere := (axis 1, axis 1)

theorem boostDenominator_witnessP (t : ℝ) :
    boostDenominator t boostWitnessP = Real.cosh t := by
  have hn : 0 ≤ boostDenominator t boostWitnessP := (boostDenominator_pos t _).le
  have hs : boostDenominator t boostWitnessP ^ 2 = Real.sinh t ^ 2 + 1 := by
    simp [boostDenominator, boostWitnessP, boostVector, norm_sq_eq_coordinates,
      axis, toEuclidean]
  have h := Real.cosh_sq_sub_sinh_sq t
  nlinarith [Real.cosh_pos t]

theorem boostDenominator_witnessQ (t : ℝ) :
    boostDenominator t boostWitnessQ = Real.cosh t := by
  have hn : 0 ≤ boostDenominator t boostWitnessQ := (boostDenominator_pos t _).le
  have hs : boostDenominator t boostWitnessQ ^ 2 = Real.sinh t ^ 2 + 1 := by
    simp [boostDenominator, boostWitnessQ, boostVector, norm_sq_eq_coordinates,
      axis, antipode, toEuclidean]
  have h := Real.cosh_sq_sub_sinh_sq t
  nlinarith [Real.cosh_pos t]

theorem boostDenominator_witnessR (t : ℝ) :
    boostDenominator t boostWitnessR = 1 := by
  have hn : 0 ≤ boostDenominator t boostWitnessR := (boostDenominator_pos t _).le
  have hs : boostDenominator t boostWitnessR ^ 2 = 1 := by
    simp [boostDenominator, boostWitnessR, boostVector, norm_sq_eq_coordinates,
      axis, toEuclidean]
  nlinarith

theorem boostEquiv_witnessP (t : ℝ) :
    boostEquiv t boostWitnessP = (boostLatitude t, axis 0) := by
  apply pairSphereEquiv.injective
  apply UnitSpherePair.toVector_injective
  rw [boostEquiv_toVector, boostDenominator_witnessP, pairSphereEquiv_toVector]
  ext i <;> fin_cases i <;>
    simp [boostWitnessP, boostVector, boostLatitude, axis, toEuclidean,
      div_eq_mul_inv, (Real.cosh_pos t).ne', mul_comm]

theorem boostEquiv_witnessQ (t : ℝ) :
    boostEquiv t boostWitnessQ = (boostLatitude (-t), (axis 0).antipode) := by
  apply pairSphereEquiv.injective
  apply UnitSpherePair.toVector_injective
  rw [boostEquiv_toVector, boostDenominator_witnessQ, pairSphereEquiv_toVector]
  ext i <;> fin_cases i <;>
    simp [boostWitnessQ, boostVector, boostLatitude, axis, antipode, toEuclidean,
      Real.sinh_neg, Real.cosh_neg, div_eq_mul_inv, (Real.cosh_pos t).ne', mul_comm]

theorem boostEquiv_witnessR (t : ℝ) : boostEquiv t boostWitnessR = boostWitnessR := by
  apply pairSphereEquiv.injective
  apply UnitSpherePair.toVector_injective
  rw [boostEquiv_toVector, boostDenominator_witnessR, pairSphereEquiv_toVector]
  ext i <;> fin_cases i <;>
    simp [boostWitnessR, boostVector, axis, toEuclidean]

theorem boostLatitude_ne_neg_parameter {t : ℝ} (ht : t ≠ 0) :
    boostLatitude t ≠ boostLatitude (-t) := by
  intro heq
  have hx := congrArg BlochSphere.x heq
  change Real.sinh t / Real.cosh t = Real.sinh (-t) / Real.cosh (-t) at hx
  rw [Real.sinh_neg, Real.cosh_neg, neg_div] at hx
  have hz : Real.sinh t / Real.cosh t = 0 := by linarith
  exact (div_ne_zero (Real.sinh_ne_zero.mpr ht) (Real.cosh_pos t).ne') hz

theorem boostWitness_share_first : boostWitnessP.1 = boostWitnessQ.1 := rfl

theorem boostWitness_images_ne_both_coordinates {t : ℝ} (ht : t ≠ 0) :
    (boostEquiv t boostWitnessP).1 ≠ (boostEquiv t boostWitnessQ).1 ∧
      (boostEquiv t boostWitnessP).2 ≠ (boostEquiv t boostWitnessQ).2 := by
  rw [boostEquiv_witnessP, boostEquiv_witnessQ]
  refine ⟨boostLatitude_ne_neg_parameter ht, ?_⟩
  intro h
  have hx := congrArg BlochSphere.x h
  norm_num [axis, antipode] at hx

theorem boostWitness_image_not_mem_pair (t : ℝ) :
    boostEquiv t boostWitnessR ∉
      ({boostEquiv t boostWitnessP, boostEquiv t boostWitnessQ} :
        Set (BlochSphere × BlochSphere)) := by
  rw [boostEquiv_witnessP, boostEquiv_witnessQ, boostEquiv_witnessR]
  intro h
  rcases h with h | h
  · have hx := congrArg (fun p : BlochSphere × BlochSphere => p.2.x) h
    norm_num [boostWitnessR, axis] at hx
  · have hx := congrArg (fun p : BlochSphere × BlochSphere => p.2.x) h
    norm_num [boostWitnessR, axis, antipode] at hx

end Projectivization.BlochSphere
