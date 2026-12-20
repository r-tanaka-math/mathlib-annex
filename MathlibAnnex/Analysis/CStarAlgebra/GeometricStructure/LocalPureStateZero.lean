/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientLocalImplementation
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PositiveCoefficientTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveKernelLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LeftIdealHull

/-!
# Positive zero transport in an actual coefficient component

The same retained local implementation supplies the two ray maps and the
operator transport. The reverse implication uses a witness nonzero in the
one specified representation; it does not require a witness nonzero in all
components. The zero-operator case is handled before choosing that witness.
-/

set_option autoImplicit false
noncomputable section

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter
open scoped ComplexOrder LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The positive coefficient criterion for the order supplied by the state
space API. Positivity of the actual represented operator is proved from its
star-square factorization, so no equality of order instance terms is needed. -/
theorem matrixCoefficient_self_eq_zero_iff_apply_eq_zero_of_nonneg
    (pi : NonUnitalCStarRepresentation A H) (a : A) (ha : 0 ≤ a) (xi : H) :
    matrixCoefficient pi xi xi a = 0 ↔ pi a xi = 0 := by
  have hpos : (pi a).IsPositive := by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self (pi b)
  exact hpos.inner_apply_eq_zero_iff_apply_eq_zero xi

theorem rayPureState_eq_zero_iff_apply_eq_zero_of_nonneg
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (a : A) (ha : 0 ≤ a) (p : ℙ ℂ H) :
    (rayPureState pi hpi p).val a = 0 ↔ pi a p.unitRepresentative = 0 :=
  matrixCoefficient_self_eq_zero_iff_apply_eq_zero_of_nonneg pi a ha p.unitRepresentative

theorem rayPureState_star_mul_self_eq_zero_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (p : ℙ ℂ H) (a : A) :
    (rayPureState pi hpi p).val (star a * a) = 0 ↔ pi a p.unitRepresentative = 0 :=
  matrixCoefficient_self_star_mul_self_eq_zero_iff pi a p.unitRepresentative

theorem rayPureState_mul_star_self_eq_zero_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (p : ℙ ℂ H) (a : A) :
    (rayPureState pi hpi p).val (a * star a) = 0 ↔
      pi (star a) p.unitRepresentative = 0 := by
  simpa only [star_star] using rayPureState_star_mul_self_eq_zero_iff pi hpi p (star a)

private theorem nontrivial_domain_of_isIrreducible
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) : Nontrivial A := by
  obtain ⟨a, ha⟩ := hpi.1
  refine ⟨⟨a, 0, ?_⟩⟩
  intro hz
  apply ha
  rw [hz, map_zero]

namespace CoefficientLocalImplementation

variable {pi : NonUnitalCStarRepresentation A H} {hpi : pi.IsIrreducible}
variable {rho : NonUnitalCStarRepresentation B K} {hrho : rho.IsIrreducible}
variable {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}

/-- The nonzero-scalar left-ray zero test, in all four retained local forms. -/
theorem leftRay_star_mul_self_eq_zero_iff
    (d : CoefficientLocalImplementation pi hpi rho hrho h)
    (a : A) (ha : IsSelfAdjoint a) (b : B) (c : ℂ) (hc : c ≠ 0)
    (hb : rho b = c • d.toCoefficientKernelTransport.operatorEquiv (pi a))
    (p : ℙ ℂ H) :
    (rayPureState rho hrho (d.leftRayEquiv p)).val (star b * b) = 0 ↔
      pi a p.unitRepresentative = 0 := by
  have hX : (pi a).adjoint = pi a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ha.star_eq]
  cases d with
  | unitary U V hUV =>
      change rho b = c • U.operatorCongr V (pi a) at hb
      rw [leftRayEquiv_unitary_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (U p.unitRepresentative)
          ((U.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongr
        pi rho U V a b c hc hb p.unitRepresentative
  | unitarySwapped U V hUV =>
      change rho b = c • U.operatorCongr V ((pi a).adjoint) at hb
      rw [hX] at hb
      rw [leftRayEquiv_unitarySwapped_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (U p.unitRepresentative)
          ((U.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongr
        pi rho U V a b c hc hb p.unitRepresentative
  | antiunitary U V hUV =>
      change rho b = c • U.operatorCongrConj V (pi a) at hb
      rw [leftRayEquiv_antiunitary_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (U p.unitRepresentative)
          ((U.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongrConj
        pi rho U V a b c hc hb p.unitRepresentative
  | antiunitarySwapped U V hUV =>
      change rho b = c • U.operatorCongrConj V ((pi a).adjoint) at hb
      rw [hX] at hb
      rw [leftRayEquiv_antiunitarySwapped_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (U p.unitRepresentative)
          ((U.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongrConj
        pi rho U V a b c hc hb p.unitRepresentative

/-- The nonzero-scalar right-ray zero test uses the second of the same
realizations. Self-adjointness identifies the source adjoint kernel. -/
theorem rightRay_mul_star_self_eq_zero_iff
    (d : CoefficientLocalImplementation pi hpi rho hrho h)
    (a : A) (ha : IsSelfAdjoint a) (b : B) (c : ℂ) (hc : c ≠ 0)
    (hb : rho b = c • d.toCoefficientKernelTransport.operatorEquiv (pi a))
    (p : ℙ ℂ H) :
    (rayPureState rho hrho (d.rightRayEquiv p)).val (b * star b) = 0 ↔
      pi a p.unitRepresentative = 0 := by
  have hX : (pi a).adjoint = pi a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ha.star_eq]
  cases d with
  | unitary U V hUV =>
      change rho b = c • U.operatorCongr V (pi a) at hb
      rw [rightRayEquiv_unitary_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (V p.unitRepresentative)
          ((V.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_mul_star_self_eq_zero_iff_of_apply_eq_smul_operatorCongr
        pi rho U V a ha b c hc hb p.unitRepresentative
  | unitarySwapped U V hUV =>
      change rho b = c • U.operatorCongr V ((pi a).adjoint) at hb
      rw [hX] at hb
      rw [rightRayEquiv_unitarySwapped_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (V p.unitRepresentative)
          ((V.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_mul_star_self_eq_zero_iff_of_apply_eq_smul_operatorCongr
        pi rho U V a ha b c hc hb p.unitRepresentative
  | antiunitary U V hUV =>
      change rho b = c • U.operatorCongrConj V (pi a) at hb
      rw [rightRayEquiv_antiunitary_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (V p.unitRepresentative)
          ((V.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_mul_star_self_eq_zero_iff_of_apply_eq_smul_operatorCongrConj
        pi rho U V a ha b c hc hb p.unitRepresentative
  | antiunitarySwapped U V hUV =>
      change rho b = c • U.operatorCongrConj V ((pi a).adjoint) at hb
      rw [hX] at hb
      rw [rightRayEquiv_antiunitarySwapped_apply,
        rayPureState_mk_of_norm_eq_one rho hrho (V p.unitRepresentative)
          ((V.norm_map p.unitRepresentative).trans p.norm_unitRepresentative)]
      exact matrixCoefficient_mul_star_self_eq_zero_iff_of_apply_eq_smul_operatorCongrConj
        pi rho U V a ha b c hc hb p.unitRepresentative

/-- The positive left-ray zero criterion for the actual profile-kernel
intersection. Only raw join preservation is needed, with the original `h`. -/
theorem rayPureState_eq_zero_iff_forall_leftRay_star_mul_self
    (d : CoefficientLocalImplementation pi hpi rho hrho h)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) (ha : 0 ≤ a) (p : ℙ ℂ H) :
    (rayPureState pi hpi p).val a = 0 ↔
      ∀ b : B, b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a,
        birkhoffJamesKernel ℂ (V : Set B)) →
        (rayPureState rho hrho (d.leftRayEquiv p)).val (star b * b) = 0 := by
  letI : Nontrivial A := nontrivial_domain_of_isIrreducible pi hpi
  letI : Nontrivial B := nontrivial_domain_of_isIrreducible rho hrho
  rw [rayPureState_eq_zero_iff_apply_eq_zero_of_nonneg pi hpi a ha p]
  constructor
  · intro hz b hb
    obtain ⟨c, hc⟩ :=
      d.toCoefficientKernelTransport.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
    by_cases hcz : c = 0
    · have hb0 : rho b = 0 := by simpa only [hcz, zero_smul] using hc
      rw [rayPureState_star_mul_self_eq_zero_iff, hb0, ContinuousLinearMap.zero_apply]
    · exact (d.leftRay_star_mul_self_eq_zero_iff a ha.isSelfAdjoint b c hcz hc p).mpr hz
  · intro hz
    by_cases haz : pi a = 0
    · rw [haz, ContinuousLinearMap.zero_apply]
    · obtain ⟨b, hb, hbnz⟩ :=
        d.toCoefficientKernelTransport.exists_mem_iInter_image_kernelZeroProfile_apply_ne_zero hj haz
      obtain ⟨c, hc⟩ :=
        d.toCoefficientKernelTransport.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
      have hcnz : c ≠ 0 := by
        intro hcz
        apply hbnz
        simpa only [hcz, zero_smul] using hc
      exact (d.leftRay_star_mul_self_eq_zero_iff a ha.isSelfAdjoint b c hcnz hc p).mp (hz b hb)

/-- The right-ray version uses `b b*`, the same component witness, and the
same raw join equivalence. No simultaneous nonzero witness is assumed. -/
theorem rayPureState_eq_zero_iff_forall_rightRay_mul_star_self
    (d : CoefficientLocalImplementation pi hpi rho hrho h)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) (ha : 0 ≤ a) (p : ℙ ℂ H) :
    (rayPureState pi hpi p).val a = 0 ↔
      ∀ b : B, b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a,
        birkhoffJamesKernel ℂ (V : Set B)) →
        (rayPureState rho hrho (d.rightRayEquiv p)).val (b * star b) = 0 := by
  letI : Nontrivial A := nontrivial_domain_of_isIrreducible pi hpi
  letI : Nontrivial B := nontrivial_domain_of_isIrreducible rho hrho
  rw [rayPureState_eq_zero_iff_apply_eq_zero_of_nonneg pi hpi a ha p]
  constructor
  · intro hz b hb
    obtain ⟨c, hc⟩ :=
      d.toCoefficientKernelTransport.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
    by_cases hcz : c = 0
    · have hb0 : rho b = 0 := by simpa only [hcz, zero_smul] using hc
      rw [rayPureState_mul_star_self_eq_zero_iff, map_star, hb0, star_zero,
        ContinuousLinearMap.zero_apply]
    · exact (d.rightRay_mul_star_self_eq_zero_iff a ha.isSelfAdjoint b c hcz hc p).mpr hz
  · intro hz
    by_cases haz : pi a = 0
    · rw [haz, ContinuousLinearMap.zero_apply]
    · obtain ⟨b, hb, hbnz⟩ :=
        d.toCoefficientKernelTransport.exists_mem_iInter_image_kernelZeroProfile_apply_ne_zero hj haz
      obtain ⟨c, hc⟩ :=
        d.toCoefficientKernelTransport.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
      have hcnz : c ≠ 0 := by
        intro hcz
        apply hbnz
        simpa only [hcz, zero_smul] using hc
      exact (d.rightRay_mul_star_self_eq_zero_iff a ha.isSelfAdjoint b c hcnz hc p).mp (hz b hb)

end CoefficientLocalImplementation

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
