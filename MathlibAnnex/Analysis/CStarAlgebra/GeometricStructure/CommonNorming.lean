/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/

import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MatrixCoefficient
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.TwoSidedInterpolation
import MathlibAnnex.Analysis.InnerProductSpace.Contraction
import MathlibAnnex.Analysis.InnerProductSpace.GramUnitary
import MathlibAnnex.Analysis.Normed.GeometricStructure.ConvexFilter

/-!
# Common norming elements for two coefficients of an irreducible representation

Equal absolute inner products allow a phase adjustment that makes the two
two-point Gram matrices equal. An ambient unitary transports the adjusted
families, and sharp nonunital interpolation realizes its action in the
original algebra with norm one. Conversely, a common norming element can be
normalized to a contraction preserving both input norms; the adjoint identity
then recovers equality of the absolute inner products. The final theorem states
this criterion using the existing absolute norm-attainment sets.
-/


set_option autoImplicit false

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two unit matrix coefficients whose source and target pairs have equal
absolute inner products attain their norms at one norm-one element of the
original, possibly nonunital algebra. -/
theorem exists_norm_eq_one_and_norm_matrixCoefficient_eq_one_pair
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1)
    (hinner : ‖inner ℂ xi zeta‖ = ‖inner ℂ eta theta‖) :
    ∃ a : A, ‖a‖ = 1 ∧
      ‖matrixCoefficient pi xi eta a‖ = 1 ∧
      ‖matrixCoefficient pi zeta theta a‖ = 1 := by
  classical
  have hphase : ∃ c : ℂ, ‖c‖ = 1 ∧ c * inner ℂ eta theta = inner ℂ xi zeta := by
    by_cases hd : inner ℂ eta theta = 0
    · have hc : inner ℂ xi zeta = 0 := norm_eq_zero.mp (by simpa [hd] using hinner)
      exact ⟨1, norm_one, by simp [hd, hc]⟩
    · refine ⟨inner ℂ xi zeta / inner ℂ eta theta, ?_, div_mul_cancel₀ _ hd⟩
      rw [norm_div, hinner]
      exact div_self (norm_ne_zero_iff.mpr hd)
  obtain ⟨c, hc, hphase⟩ := hphase
  have hctheta : ‖c • theta‖ = 1 := by rw [norm_smul, hc, htheta, one_mul]
  have hforward : inner ℂ xi zeta = inner ℂ eta (c • theta) := by
    rw [inner_smul_right]
    exact hphase.symm
  have hbackward : inner ℂ zeta xi = inner ℂ (c • theta) eta := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hforward
  let v : Fin 2 → H := ![xi, zeta]
  let w : Fin 2 → H := ![eta, c • theta]
  have hgram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change inner ℂ xi xi = inner ℂ eta eta
      rw [inner_self_eq_one_of_norm_eq_one hxi, inner_self_eq_one_of_norm_eq_one heta]
    · exact hforward
    · exact hbackward
    · change inner ℂ zeta zeta = inner ℂ (c • theta) (c • theta)
      rw [inner_self_eq_one_of_norm_eq_one hzeta, inner_self_eq_one_of_norm_eq_one hctheta]
  obtain ⟨U, hU⟩ := LinearMap.exists_ambient_unitary_of_gram_eq v w hgram
  let T : H →L[ℂ] H := U
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖U x‖ ≤ 1 * ‖x‖
    rw [U.norm_map, one_mul]
  obtain ⟨a, hanorm, ha, _⟩ := exists_norm_le_and_both_eq_family pi hpi v T
  have haxi : pi a xi = eta := by
    calc
      pi a xi = T xi := ha (0 : Fin 2)
      _ = eta := hU (0 : Fin 2)
  have hazeta : pi a zeta = c • theta := by
    calc
      pi a zeta = T zeta := ha (1 : Fin 2)
      _ = c • theta := hU (1 : Fin 2)
  have hcoeffxi : matrixCoefficient pi xi eta a = 1 := by
    rw [matrixCoefficient_apply, haxi]
    exact inner_self_eq_one_of_norm_eq_one heta
  have hcoeffzeta : matrixCoefficient pi zeta theta a = c := by
    rw [matrixCoefficient_apply, hazeta, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one htheta, mul_one]
  have hone_le : 1 ≤ ‖a‖ := by
    simpa only [hcoeffxi, norm_one, hxi, heta, one_mul] using
      norm_matrixCoefficient_apply_le pi xi eta a
  refine ⟨a, le_antisymm (hanorm.trans hT) hone_le, ?_, ?_⟩
  · rw [hcoeffxi, norm_one]
  · rw [hcoeffzeta, hc]

/-- Two unit-vector coefficients have a nonzero common norming element exactly when
the absolute values of the corresponding input and output inner products agree. -/
theorem exists_ne_zero_and_norm_matrixCoefficient_eq_norm_pair_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    (∃ a : A, a ≠ 0 ∧
      ‖matrixCoefficient pi xi eta a‖ = ‖a‖ ∧
      ‖matrixCoefficient pi zeta theta a‖ = ‖a‖) ↔
      ‖inner ℂ xi zeta‖ = ‖inner ℂ eta theta‖ := by
  constructor
  · intro hcommon
    classical
    obtain ⟨a, ha0, haxi, hazeta⟩ := hcommon
    have hanorm0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    let c : ℂ := (‖a‖ : ℂ)⁻¹
    let b : A := c • a
    have hcnorm : ‖c‖ = ‖a‖⁻¹ := by
      simp only [c, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    have hbnorm : ‖b‖ = 1 := by
      change ‖c • a‖ = 1
      rw [norm_smul, hcnorm, inv_mul_cancel₀ hanorm0]
    have hbcoeff (x y : H) (hxy : ‖matrixCoefficient pi x y a‖ = ‖a‖) :
        ‖matrixCoefficient pi x y b‖ = 1 := by
      change ‖matrixCoefficient pi x y (c • a)‖ = 1
      rw [map_smul, norm_smul, hcnorm, hxy, inv_mul_cancel₀ hanorm0]
    have hR : ‖pi b‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le pi b).trans hbnorm.le
    have hphase (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
        (hcoeff : ‖matrixCoefficient pi x y b‖ = 1) :
        ∃ alpha : ℂ, ‖alpha‖ = 1 ∧ pi b x = alpha • y := by
      have hnormRx : ‖pi b x‖ = 1 := by
        apply le_antisymm
        · calc
            ‖pi b x‖ ≤ ‖pi b‖ * ‖x‖ := (pi b).le_opNorm x
            _ ≤ 1 := by simpa only [hx, mul_one] using hR
        · calc
            1 = ‖inner ℂ y (pi b x)‖ := hcoeff.symm
            _ ≤ ‖y‖ * ‖pi b x‖ := norm_inner_le_norm _ _
            _ = ‖pi b x‖ := by rw [hy, one_mul]
      have hy0 : y ≠ 0 := by
        intro h
        simp [h] at hy
      have hRx0 : pi b x ≠ 0 := by
        intro h
        simp [h] at hnormRx
      have hcs : ‖inner ℂ y (pi b x)‖ = ‖y‖ * ‖pi b x‖ := by
        simpa only [matrixCoefficient_apply, hy, hnormRx, one_mul] using hcoeff
      obtain ⟨alpha, _, halpha⟩ :=
        (norm_inner_eq_norm_iff (𝕜 := ℂ) hy0 hRx0).mp hcs
      refine ⟨alpha, ?_, halpha⟩
      have hn := congrArg norm halpha
      rw [hnormRx, norm_smul, hy, mul_one] at hn
      exact hn.symm
    obtain ⟨alpha, halphanorm, halpha⟩ := hphase xi eta hxi heta (hbcoeff xi eta haxi)
    obtain ⟨beta, hbetanorm, hbeta⟩ := hphase zeta theta hzeta htheta (hbcoeff zeta theta hazeta)
    have hnormRzeta : ‖pi b zeta‖ = ‖zeta‖ := by
      rw [hbeta, norm_smul, hbetanorm, htheta, hzeta, one_mul]
    have hpres :=
      (pi b).inner_map_map_eq_of_norm_le_one_of_norm_map_eq hR xi zeta hnormRzeta
    calc
      ‖inner ℂ xi zeta‖ = ‖inner ℂ (pi b xi) (pi b zeta)‖ := congrArg norm hpres.symm
      _ = ‖inner ℂ eta theta‖ := by
        rw [halpha, hbeta, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
          RCLike.norm_conj, halphanorm, hbetanorm, one_mul, one_mul]

  · intro hinner
    obtain ⟨a, ha, haxi, hazeta⟩ :=
      exists_norm_eq_one_and_norm_matrixCoefficient_eq_one_pair
        pi hpi xi eta zeta theta hxi heta hzeta htheta hinner
    refine ⟨a, ?_, haxi.trans ha.symm, hazeta.trans ha.symm⟩
    exact norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)

/-- The common-normer criterion in terms of the existing absolute norm-attainment sets. -/
theorem absoluteNormAttainmentSet_matrixCoefficient_inter_ne_singleton_zero_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    (NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi xi eta) ∩
      NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi zeta theta)) ≠
        ({0} : Set A) ↔
      ‖inner ℂ xi zeta‖ = ‖inner ℂ eta theta‖ := by
  classical
  let S : Set A :=
    NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi xi eta) ∩
      NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi zeta theta)
  have hzero : (0 : A) ∈ S := by
    simp [S, NormedSpace.absoluteNormAttainmentSet]
  have hset : S ≠ ({0} : Set A) ↔
      ∃ a : A, a ≠ 0 ∧
        ‖matrixCoefficient pi xi eta a‖ = ‖a‖ ∧
        ‖matrixCoefficient pi zeta theta a‖ = ‖a‖ := by
    constructor
    · intro hne
      by_contra hnone
      apply hne
      ext a
      constructor
      · intro ha
        apply Set.mem_singleton_iff.mpr
        by_contra ha0
        exact hnone ⟨a, ha0, ha.1, ha.2⟩
      · intro ha
        have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
        simpa only [ha0] using hzero
    · rintro ⟨a, ha0, haxi, hazeta⟩ hEq
      have ha : a ∈ S := ⟨haxi, hazeta⟩
      rw [hEq] at ha
      exact ha0 (Set.mem_singleton_iff.mp ha)
  exact hset.trans
    (exists_ne_zero_and_norm_matrixCoefficient_eq_norm_pair_iff
      pi hpi xi eta zeta theta hxi heta hzeta htheta)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
