/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientKernelTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterComponents
import MathlibAnnex.Analysis.Normed.GeometricStructure.KernelProfile
import MathlibAnnex.Analysis.InnerProductSpace.MatrixCoefficient.Proportionality
import MathlibAnnex.Analysis.InnerProductSpace.MatrixCoefficient.Zero

/-!
# Actual coefficient kernel profiles and their specified inverse transport

The profile is a set of the existing maximal Birkhoff--James filters. Its
membership test therefore has to be independent of the two unit vectors used
to present a filter. The two coefficient rays supply exactly this independence.
After normalizing arbitrary nonzero vectors, the existing bounded-operator
proportionality theorem applies without dimensional or separability conditions.

The second part constructs the inverse of a supplied transport from the same
operator equivalence. Neither this file nor the shared data structure asserts
that transport data exists under geometric hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual coefficient-filter membership tests the displayed bounded operator
at any displayed pair of unit representatives of that filter. -/
theorem coefficientMaximalBirkhoffJamesFilter_mem_coefficientKernelProfile_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X : H →L[ℂ] H) (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    pi.coefficientMaximalBirkhoffJamesFilter hpi xi eta hxi heta ∈
        coefficientKernelProfile pi hpi X ↔
      inner ℂ eta (X xi) = 0 := by
  constructor
  · rintro ⟨zeta, theta, hzeta, htheta, heq, hzero⟩
    obtain ⟨hline₁, hline₂⟩ :=
      (coefficientMaximalBirkhoffJamesFilter_eq_iff_span_eq_and_span_eq
        pi hpi zeta theta xi eta hzeta htheta hxi heta).mp heq
    exact (ContinuousLinearMap.inner_eq_zero_iff_of_span_eq_and_span_eq X hline₁ hline₂).mp hzero
  · intro hzero
    exact ⟨xi, eta, hxi, heta, rfl, hzero⟩

/-- An operator profile is a subset of the actual coefficient-filter family. -/
theorem coefficientKernelProfile_subset_coefficientMaximalBirkhoffJamesFilterFamily
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X : H →L[ℂ] H) :
    coefficientKernelProfile pi hpi X ⊆
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
  rintro U ⟨xi, eta, hxi, heta, heq, _⟩
  exact ⟨xi, eta, hxi, heta, heq⟩

/-- At zero the profile is the actual representation component, not an
unrestricted family of formal pairs. -/
@[simp]
theorem coefficientKernelProfile_zero
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    coefficientKernelProfile pi hpi (0 : H →L[ℂ] H) =
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
  apply Set.Subset.antisymm
  · exact coefficientKernelProfile_subset_coefficientMaximalBirkhoffJamesFilterFamily
      pi hpi 0
  · rintro U ⟨xi, eta, hxi, heta, heq⟩
    exact ⟨xi, eta, hxi, heta, heq, by simp⟩

/-- For an element of the algebra, the coefficient profile is its actual
right-kernel zero profile restricted to the actual representation component. -/
theorem coefficientKernelProfile_apply
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) (a : A) :
    coefficientKernelProfile pi hpi (pi a) =
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi ∩
        NormedSpace.MaximalBirkhoffJamesFilter.kernelZeroProfile ℂ A a := by
  apply Set.ext
  intro U
  constructor
  · rintro ⟨xi, eta, hxi, heta, heq, hzero⟩
    refine ⟨⟨xi, eta, hxi, heta, heq⟩, ?_⟩
    apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_kernelZeroProfile ℂ A).2
    rw [← heq, birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter
      pi hpi xi eta hxi heta]
    change matrixCoefficient pi xi eta a = 0
    exact hzero
  · rintro ⟨⟨xi, eta, hxi, heta, heq⟩, hU⟩
    refine ⟨xi, eta, hxi, heta, heq, ?_⟩
    have ha := (NormedSpace.MaximalBirkhoffJamesFilter.mem_kernelZeroProfile ℂ A).1 hU
    rw [← heq, birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter
      pi hpi xi eta hxi heta] at ha
    exact ha

/-- Inclusion of actual profiles implies the coefficient implication for
all vectors, including zero vectors and non-unit vectors. -/
theorem forall_inner_eq_zero_imp_of_coefficientKernelProfile_subset
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X Y : H →L[ℂ] H)
    (hXY : coefficientKernelProfile pi hpi X ⊆ coefficientKernelProfile pi hpi Y) :
    ∀ xi eta : H, inner ℂ eta (X xi) = 0 → inner ℂ eta (Y xi) = 0 := by
  intro xi eta hzero
  by_cases hxi : xi = 0
  · simp [hxi]
  by_cases heta : eta = 0
  · simp [heta]
  let xi' : H := (‖xi‖⁻¹ : ℂ) • xi
  let eta' : H := (‖eta‖⁻¹ : ℂ) • eta
  have hxi' : ‖xi'‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hxi
  have heta' : ‖eta'‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) heta
  have hzero' : inner ℂ eta' (X xi') = 0 :=
    (ContinuousLinearMap.inner_smul_inv_norm_eq_zero_iff X hxi heta).2 hzero
  have hmem := (coefficientMaximalBirkhoffJamesFilter_mem_coefficientKernelProfile_iff
    pi hpi X xi' eta' hxi' heta').2 hzero'
  have hzeroY' :=
    (coefficientMaximalBirkhoffJamesFilter_mem_coefficientKernelProfile_iff
      pi hpi Y xi' eta' hxi' heta').1 (hXY hmem)
  exact (ContinuousLinearMap.inner_smul_inv_norm_eq_zero_iff Y hxi heta).1 hzeroY'

/-- The existing bounded-operator theorem applies to actual profile inclusion;
the conclusion refers to the same two specified operators. -/
theorem exists_eq_smul_of_coefficientKernelProfile_subset
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X Y : H →L[ℂ] H)
    (hXY : coefficientKernelProfile pi hpi X ⊆ coefficientKernelProfile pi hpi Y) :
    ∃ c : ℂ, Y = c • X := by
  exact ContinuousLinearMap.exists_eq_smul_of_forall_inner_eq_zero_imp X Y
    (forall_inner_eq_zero_imp_of_coefficientKernelProfile_subset pi hpi X Y hXY)

/-- A specified nonzero second operator forces the proportional scalar to be
nonzero. This does not assert a nonzero scalar when the second operator is zero. -/
theorem exists_ne_zero_eq_smul_of_coefficientKernelProfile_subset
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X Y : H →L[ℂ] H) (hY : Y ≠ 0)
    (hXY : coefficientKernelProfile pi hpi X ⊆ coefficientKernelProfile pi hpi Y) :
    ∃ c : ℂ, c ≠ 0 ∧ Y = c • X := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_coefficientKernelProfile_subset pi hpi X Y hXY
  refine ⟨c, ?_, hc⟩
  intro hc0
  apply hY
  simpa [hc0] using hc

/-- A coefficient profile is the entire actual component exactly at the zero
operator. In particular the zero case is preserved at the level of operators. -/
theorem coefficientKernelProfile_eq_family_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X : H →L[ℂ] H) :
    coefficientKernelProfile pi hpi X =
        coefficientMaximalBirkhoffJamesFilterFamily pi hpi ↔ X = 0 := by
  constructor
  · intro heq
    have hsubset : coefficientKernelProfile pi hpi 0 ⊆
        coefficientKernelProfile pi hpi X := by
      intro U hU
      have hUfamily : U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
        simpa only [coefficientKernelProfile_zero] using hU
      simpa only [heq] using hUfamily
    obtain ⟨c, hc⟩ := exists_eq_smul_of_coefficientKernelProfile_subset pi hpi 0 X hsubset
    simpa using hc
  · intro hX
    subst X
    exact coefficientKernelProfile_zero pi hpi

/-- Scalar multiplication by a specified nonzero scalar does not change the
actual coefficient profile. -/
theorem coefficientKernelProfile_smul
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    coefficientKernelProfile pi hpi (c • X) = coefficientKernelProfile pi hpi X := by
  apply Set.ext
  intro U
  constructor
  · rintro ⟨xi, eta, hxi, heta, heq, hzero⟩
    refine ⟨xi, eta, hxi, heta, heq, ?_⟩
    simpa only [ContinuousLinearMap.smul_apply, inner_smul_right,
      mul_eq_zero, hc, false_or] using hzero
  · rintro ⟨xi, eta, hxi, heta, heq, hzero⟩
    refine ⟨xi, eta, hxi, heta, heq, ?_⟩
    simp only [ContinuousLinearMap.smul_apply, inner_smul_right, hzero, mul_zero]

namespace CoefficientKernelTransport

variable {B : Type v} [NonUnitalCStarAlgebra B]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {pi : NonUnitalCStarRepresentation A H} {hpi : pi.IsIrreducible}
variable {rho : NonUnitalCStarRepresentation B K} {hrho : rho.IsIrreducible}
variable {h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B}

/-- The scalar law forces the same supplied operator map to send zero to
zero, without a separate nontriviality hypothesis. -/
@[simp]
theorem map_zero (d : CoefficientKernelTransport pi hpi rho hrho h) :
    d.operatorEquiv 0 = 0 := by
  simpa using d.map_smul (0 : ℂ) (0 : H →L[ℂ] H)

/-- The inverse below is the actual inverse of the supplied operator map. -/
@[simp]
theorem symm_map_zero (d : CoefficientKernelTransport pi hpi rho hrho h) :
    d.operatorEquiv.symm 0 = 0 := by
  apply d.operatorEquiv.injective
  simpa only [Equiv.apply_symm_apply, d.map_zero]

/-- Additivity of the actual inverse operator equivalence. -/
theorem symm_map_add (d : CoefficientKernelTransport pi hpi rho hrho h)
    (X Y : K →L[ℂ] K) :
    d.operatorEquiv.symm (X + Y) =
      d.operatorEquiv.symm X + d.operatorEquiv.symm Y := by
  apply d.operatorEquiv.injective
  simp only [Equiv.apply_symm_apply, d.map_add]

/-- The actual inverse has the same scalar-conjugation Boolean. -/
theorem symm_map_smul (d : CoefficientKernelTransport pi hpi rho hrho h)
    (c : ℂ) (X : K →L[ℂ] K) :
    d.operatorEquiv.symm (c • X) =
      (if d.conjugatesScalars then star c else c) • d.operatorEquiv.symm X := by
  apply d.operatorEquiv.injective
  rw [Equiv.apply_symm_apply, d.map_smul, Equiv.apply_symm_apply]
  cases hp : d.conjugatesScalars <;> simp [hp]

/-- Norm preservation for the actual inverse, with no replacement map. -/
theorem symm_norm_map (d : CoefficientKernelTransport pi hpi rho hrho h)
    (X : K →L[ℂ] K) :
    ‖d.operatorEquiv.symm X‖ = ‖X‖ := by
  have heq := d.norm_map (d.operatorEquiv.symm X)
  rw [Equiv.apply_symm_apply] at heq
  exact heq.symm

/-- The same inverse `h.symm` carries the target profile to the profile of the
same actual operator inverse. -/
theorem symm_image_coefficientKernelProfile
    (d : CoefficientKernelTransport pi hpi rho hrho h) (X : K →L[ℂ] K) :
    h.symm '' coefficientKernelProfile rho hrho X =
      coefficientKernelProfile pi hpi (d.operatorEquiv.symm X) := by
  have himage := d.image_coefficientKernelProfile (d.operatorEquiv.symm X)
  rw [Equiv.apply_symm_apply] at himage
  rw [← himage]
  apply Set.ext
  intro U
  constructor
  · rintro ⟨V, ⟨W, hW, rfl⟩, hVU⟩
    have hWU : W = U := by simpa only [Equiv.symm_apply_apply] using hVU
    simpa only [hWU] using hW
  · intro hU
    exact ⟨h U, ⟨U, hU, rfl⟩, h.symm_apply_apply U⟩

/-- Transport data for the actual inverse equivalences, retaining exactly the
same scalar type and the same specified geometric equivalence. -/
def symm (d : CoefficientKernelTransport pi hpi rho hrho h) :
    CoefficientKernelTransport rho hrho pi hpi h.symm where
  operatorEquiv := d.operatorEquiv.symm
  conjugatesScalars := d.conjugatesScalars
  map_add := d.symm_map_add
  map_smul := d.symm_map_smul
  norm_map := d.symm_norm_map
  image_coefficientKernelProfile := d.symm_image_coefficientKernelProfile

@[simp]
theorem symm_operatorEquiv (d : CoefficientKernelTransport pi hpi rho hrho h) :
    d.symm.operatorEquiv = d.operatorEquiv.symm := rfl

@[simp]
theorem symm_conjugatesScalars (d : CoefficientKernelTransport pi hpi rho hrho h) :
    d.symm.conjugatesScalars = d.conjugatesScalars := rfl

/-- Evaluation of the inverse datum uses the actual inverse operator map. -/
@[simp]
theorem symm_apply (d : CoefficientKernelTransport pi hpi rho hrho h)
    (X : K →L[ℂ] K) :
    d.symm.operatorEquiv X = d.operatorEquiv.symm X := rfl

@[simp]
theorem symm_apply_apply (d : CoefficientKernelTransport pi hpi rho hrho h)
    (X : H →L[ℂ] H) :
    d.symm.operatorEquiv (d.operatorEquiv X) = X :=
  d.operatorEquiv.symm_apply_apply X

@[simp]
theorem apply_symm_apply (d : CoefficientKernelTransport pi hpi rho hrho h)
    (X : K →L[ℂ] K) :
    d.operatorEquiv (d.symm.operatorEquiv X) = X :=
  d.operatorEquiv.apply_symm_apply X

/-- Taking the inverse datum twice retains the specified operator value. -/
@[simp]
theorem symm_symm_apply (d : CoefficientKernelTransport pi hpi rho hrho h)
    (X : H →L[ℂ] H) :
    d.symm.symm.operatorEquiv X = d.operatorEquiv X := rfl

/-- The image of the actual component follows by evaluating the profile
transport at zero; it is not an additional supplier assumption. -/
theorem image_coefficientMaximalBirkhoffJamesFilterFamily
    (d : CoefficientKernelTransport pi hpi rho hrho h) :
    h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho := by
  have heq := d.image_coefficientKernelProfile 0
  simpa only [d.map_zero, coefficientKernelProfile_zero] using heq

/-- The component-image assertion for the same inverse. -/
theorem symm_image_coefficientMaximalBirkhoffJamesFilterFamily
    (d : CoefficientKernelTransport pi hpi rho hrho h) :
    h.symm '' coefficientMaximalBirkhoffJamesFilterFamily rho hrho =
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi :=
  d.symm.image_coefficientMaximalBirkhoffJamesFilterFamily

end CoefficientKernelTransport

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
