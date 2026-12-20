/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientKernelProfile
import MathlibAnnex.Analysis.CStarAlgebra.DimensionOne
import MathlibAnnex.Analysis.Normed.GeometricStructure.KernelProfile

/-!
# Classification and uniqueness of prescribed kernel liftings

The same maximal-filter equivalence `h` is retained throughout. Classification
concerns arbitrary bijections; uniqueness concerns full additive complex-linear
or conjugate-linear norm-preserving equivalences. The latter are surjective
isometries, not arbitrary norm-preserving phase permutations.

The primitive existence theorem supplies the reference lifting and the faithful
irreducible target representation. This file does not assume the classification
conclusion as data, and does not put an inner product on a C⋆-algebra.
-/

set_option autoImplicit false

noncomputable section

universe u v w z

namespace NormedSpace

/-- The actual right kernel is invariant under a nonzero scalar in its vector
argument. This holds already in a general seminormed space. -/
theorem smul_mem_birkhoffJamesKernel_iff
    {𝕜 : Type w} [RCLike 𝕜] {E : Type u}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) {a : E} {U : Set E} :
    c • a ∈ birkhoffJamesKernel 𝕜 U ↔ a ∈ birkhoffJamesKernel 𝕜 U := by
  constructor
  · intro ha x hx
    exact (birkhoffJamesOrthogonal_smul_iff (a := (1 : 𝕜)) (b := c)
      one_ne_zero hc).mp (by simpa only [one_smul] using ha x hx)
  · intro ha x hx
    simpa only [one_smul] using (ha x hx).smul (1 : 𝕜) c

namespace MaximalBirkhoffJamesFilter

section Normed

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
variable {S T : A ≃ B}

/-- A kernel lifting gives the membership equivalence for the same prescribed
filter, without a choice of a different induced equivalence. -/
theorem IsKernelLifting.mem_kernel_iff (hT : IsKernelLifting h T)
    (a : A) (U : MaximalBirkhoffJamesFilter ℂ A) :
    T a ∈ birkhoffJamesKernel ℂ (h U : Set B) ↔
      a ∈ birkhoffJamesKernel ℂ (U : Set A) := by
  rw [← hT U]
  constructor
  · rintro ⟨b, hb, hba⟩
    exact T.injective hba ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- Two liftings of the same `h` have the same actual target zero profile at
every common argument. -/
theorem IsKernelLifting.kernelZeroProfile_apply_eq
    (hT : IsKernelLifting h T) (hS : IsKernelLifting h S) (a : A) :
    kernelZeroProfile ℂ B (T a) = kernelZeroProfile ℂ B (S a) := by
  ext V
  change T a ∈ birkhoffJamesKernel ℂ (V : Set B) ↔
    S a ∈ birkhoffJamesKernel ℂ (V : Set B)
  simpa only [Equiv.apply_symm_apply] using
    (hT.mem_kernel_iff a (h.symm V)).trans (hS.mem_kernel_iff a (h.symm V)).symm

/-- Any bijection with the prescribed zero value and nonzero pointwise scalar
multiples of a reference kernel lifting is again a kernel lifting of the same
`h`. Bijectivity is retained by the input `T : A ≃ B`. -/
theorem isKernelLifting_of_pointwise_smul
    (hS : IsKernelLifting h S) (hzero : T 0 = 0)
    (hscalar : ∀ a : A, a ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ T a = c • S a) :
    IsKernelLifting h T := by
  have hm (a : A) (U : MaximalBirkhoffJamesFilter ℂ A) :
      T a ∈ birkhoffJamesKernel ℂ (h U : Set B) ↔
        a ∈ birkhoffJamesKernel ℂ (U : Set A) := by
    by_cases ha : a = 0
    · simp only [ha, hzero, zero_mem_birkhoffJamesKernel, iff_true]
    · obtain ⟨c, hc, hca⟩ := hscalar a ha
      rw [hca, smul_mem_birkhoffJamesKernel_iff hc]
      exact hS.mem_kernel_iff a U
  intro U
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hm a U).mpr ha
  · intro hb
    refine ⟨T.symm b, (hm (T.symm b) U).mp ?_, T.apply_symm_apply b⟩
    simpa only [Equiv.apply_symm_apply] using hb

/-- Two-variable Birkhoff--James homogeneity, including the separate zero
cases, proves the BJ property for every pointwise nonzero scalar perturbation
which is a bijection. -/
theorem isBirkhoffJamesLifting_of_pointwise_smul
    (hS : IsBirkhoffJamesLifting h S) (hzero : T 0 = 0)
    (hscalar : ∀ a : A, a ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ T a = c • S a) :
    IsBirkhoffJamesLifting h T := by
  refine ⟨isKernelLifting_of_pointwise_smul hS.1 hzero hscalar, fun a b => ?_⟩
  by_cases ha : a = 0
  · simp [ha, hzero]
  by_cases hb : b = 0
  · simp [hb, hzero]
  obtain ⟨c, hc, hca⟩ := hscalar a ha
  obtain ⟨d, hd, hdb⟩ := hscalar b hb
  rw [hca, hdb, birkhoffJamesOrthogonal_smul_iff hc hd]
  exact hS.2 a b

end Normed

section CStar

open MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
variable {S T : A ≃ B}

/-- On every irreducible target component, two kernel liftings of the
same `h` have the same vanishing matrix coefficients. -/
theorem IsKernelLifting.coefficientKernelProfile_apply_eq
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible)
    (hT : IsKernelLifting h T) (hS : IsKernelLifting h S) (a : A) :
    coefficientKernelProfile rho hrho (rho (T a)) =
      coefficientKernelProfile rho hrho (rho (S a)) := by
  rw [coefficientKernelProfile_apply, coefficientKernelProfile_apply,
    hT.kernelZeroProfile_apply_eq hS a]

/-- Faithfulness descends the proportionality of actual represented operators
to the original target algebra. The scalar is nonzero at every nonzero input. -/
theorem IsKernelLifting.exists_ne_zero_smul_apply_eq
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible) (hrho_injective : Function.Injective rho)
    (hT : IsKernelLifting h T) (hS : IsKernelLifting h S)
    {a : A} (ha : a ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ T a = c • S a := by
  have hTa : T a ≠ 0 := by
    intro hzero
    apply ha
    apply T.injective
    rw [hzero, hT.map_zero]
  have hrhoTa : rho (T a) ≠ 0 := by
    intro hzero
    exact hTa (hrho_injective (hzero.trans (_root_.map_zero rho).symm))
  have hprof := hT.coefficientKernelProfile_apply_eq rho hrho hS a
  obtain ⟨c, hc, hceq⟩ :=
    exists_ne_zero_eq_smul_of_coefficientKernelProfile_subset rho hrho
      (rho (S a)) (rho (T a)) hrhoTa hprof.symm.subset
  refine ⟨c, hc, hrho_injective ?_⟩
  simpa only [map_smul] using hceq

/-- Exact classification of all bijective kernel liftings of the prescribed
`h`, relative to the actual reference lifting `S`. The scalar function lives
on the nonzero subtype, so no arbitrary scalar value at zero is part of the
statement. -/
theorem isKernelLifting_iff_exists_ne_zero_scalar
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible) (hrho_injective : Function.Injective rho)
    (hS : IsKernelLifting h S) (T : A ≃ B) :
    IsKernelLifting h T ↔ T 0 = 0 ∧
      ∃ scalar : {a : A // a ≠ 0} → ℂ,
        ∀ a : {a : A // a ≠ 0}, scalar a ≠ 0 ∧ T a = scalar a • S a := by
  classical
  constructor
  · intro hT
    refine ⟨hT.map_zero, ?_⟩
    have hpoint (a : {a : A // a ≠ 0}) :=
      hT.exists_ne_zero_smul_apply_eq rho hrho hrho_injective hS a.property
    choose scalar hscalar using hpoint
    exact ⟨scalar, hscalar⟩
  · rintro ⟨hzero, scalar, hscalar⟩
    apply isKernelLifting_of_pointwise_smul hS hzero
    intro a ha
    exact ⟨scalar ⟨a, ha⟩, hscalar ⟨a, ha⟩⟩

/-- Every bijective kernel lifting is a BJ lifting once the actual primitive
reference BJ lifting and faithful target component have been obtained. -/
theorem IsKernelLifting.isBirkhoffJamesLifting_of_faithful_reference
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible) (hrho_injective : Function.Injective rho)
    (hT : IsKernelLifting h T) (hS : IsBirkhoffJamesLifting h S) :
    IsBirkhoffJamesLifting h T := by
  apply isBirkhoffJamesLifting_of_pointwise_smul hS hT.map_zero
  intro a ha
  exact hT.exists_ne_zero_smul_apply_eq rho hrho hrho_injective hS.1 ha

/-- All classified kernel liftings also induce the very same maximal-filter
map. This uses the existing BJ-to-filter theorem, not a new definition. -/
theorem IsKernelLifting.isFilterLifting_of_faithful_reference
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible) (hrho_injective : Function.Injective rho)
    (hT : IsKernelLifting h T) (hS : IsBirkhoffJamesLifting h S) :
    IsFilterLifting h T :=
  (hT.isBirkhoffJamesLifting_of_faithful_reference rho hrho hrho_injective hS).isFilterLifting

/-- The actual ratio `S.symm ∘ T` preserves each complex line. The inverse is
exactly the inverse of the supplied reference equivalence. -/
theorem IsKernelLifting.exists_smul_symm_apply_apply
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible) (hrho_injective : Function.Injective rho)
    (hT : IsKernelLifting h T) (hS : IsKernelLifting h S)
    (p : Bool)
    (hS_smul : ∀ (c : ℂ) (a : A), S (c • a) =
      (if p then star c else c) • S a) (a : A) :
    ∃ c : ℂ, S.symm (T a) = c • a := by
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    apply S.injective
    simp only [ha, smul_zero, Equiv.apply_symm_apply, hT.map_zero, hS.map_zero]
  obtain ⟨c, _, hc⟩ :=
    hT.exists_ne_zero_smul_apply_eq rho hrho hrho_injective hS ha
  refine ⟨if p then star c else c, ?_⟩
  apply S.injective
  rw [Equiv.apply_symm_apply, hc, hS_smul]
  cases p <;> simp

/-- Full surjective complex-linear/conjugate-linear isometries inducing the
same `h` have the same scalar type and differ by one fixed unimodular scalar.
This statement explicitly requires additivity, the full scalar rule, and
norm preservation for both equivalences. -/
theorem IsKernelLifting.exists_unimodular_smul_of_semilinear_isometries
    [Nontrivial A]
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible) (hrho_injective : Function.Injective rho)
    (hT : IsKernelLifting h T) (hS : IsKernelLifting h S)
    (hdim : 1 < Module.rank ℂ A) (p q : Bool)
    (hS_add : ∀ a b : A, S (a + b) = S a + S b)
    (hS_smul : ∀ (c : ℂ) (a : A), S (c • a) =
      (if p then star c else c) • S a)
    (hS_norm : ∀ a : A, ‖S a‖ = ‖a‖)
    (hT_add : ∀ a b : A, T (a + b) = T a + T b)
    (hT_smul : ∀ (c : ℂ) (a : A), T (c • a) =
      (if q then star c else c) • T a)
    (hT_norm : ∀ a : A, ‖T a‖ = ‖a‖) :
    p = q ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ a : A, T a = c • S a := by
  let Q : A →+ A :=
    { toFun := fun a => S.symm (T a)
      map_zero' := by
        apply S.injective
        simp only [Equiv.apply_symm_apply, hT.map_zero, hS.map_zero]
      map_add' := by
        intro a b
        apply S.injective
        rw [Equiv.apply_symm_apply, hT_add, hS_add,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hQ (a : A) : ∃ c : ℂ, Q a = c • a :=
    hT.exists_smul_symm_apply_apply rho hrho hrho_injective hS p hS_smul a
  obtain ⟨r, hr⟩ := AddMonoidHom.exists_eq_smul_of_forall_exists_smul Q hdim hQ
  let c : ℂ := if p then star r else r
  have hc (a : A) : T a = c • S a := by
    calc
      T a = S (Q a) := (S.apply_symm_apply (T a)).symm
      _ = S (r • a) := congrArg S (hr a)
      _ = c • S a := hS_smul r a
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hcnorm : ‖c‖ = 1 := by
    have heq : ‖c‖ * ‖a‖ = ‖a‖ := by
      calc
        ‖c‖ * ‖a‖ = ‖c‖ * ‖S a‖ :=
          congrArg (fun t : ℝ => ‖c‖ * t) (hS_norm a).symm
        _ = ‖c • S a‖ := (norm_smul c (S a)).symm
        _ = ‖T a‖ := congrArg norm (hc a).symm
        _ = ‖a‖ := hT_norm a
    nlinarith
  have hc0 : c ≠ 0 := by
    intro hz
    simpa [hz] using hcnorm
  have hSa : S a ≠ 0 := by
    intro hz
    exact ha (S.injective (hz.trans hS.map_zero.symm))
  have htype : (if q then star Complex.I else Complex.I) =
      (if p then star Complex.I else Complex.I) := by
    have heq : ((if q then star Complex.I else Complex.I) * c) • S a =
        (c * (if p then star Complex.I else Complex.I)) • S a := by
      calc
        ((if q then star Complex.I else Complex.I) * c) • S a =
            (if q then star Complex.I else Complex.I) • T a := by
          rw [hc a, smul_smul]
        _ = T (Complex.I • a) := (hT_smul Complex.I a).symm
        _ = c • S (Complex.I • a) := hc _
        _ = (c * (if p then star Complex.I else Complex.I)) • S a := by
          rw [hS_smul, smul_smul]
    have hcoeff := smul_left_injective ℂ hSa heq
    apply mul_right_cancel₀ hc0
    exact hcoeff.trans (mul_comm c _)
  have hpq : p = q := by
    cases p <;> cases q
    · rfl
    · have him := congrArg Complex.im htype
      norm_num at him
    · have him := congrArg Complex.im htype
      norm_num at him
    · rfl
  exact ⟨hpq, c, hcnorm, hc⟩

/-- The manuscript hypothesis is an actual nonexistence of star-algebra
isomorphisms with `ℂ`. The dimension premise is proved from it by the nonunital
C⋆-algebra theorem, rather than being substituted as an extra hypothesis. -/
theorem IsKernelLifting.exists_unimodular_smul_of_not_starAlgEquiv_complex
    [Nontrivial A]
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible) (hrho_injective : Function.Injective rho)
    (hT : IsKernelLifting h T) (hS : IsKernelLifting h S)
    (hA : ¬ Nonempty (A ≃⋆ₐ[ℂ] ℂ)) (p q : Bool)
    (hS_add : ∀ a b : A, S (a + b) = S a + S b)
    (hS_smul : ∀ (c : ℂ) (a : A), S (c • a) =
      (if p then star c else c) • S a)
    (hS_norm : ∀ a : A, ‖S a‖ = ‖a‖)
    (hT_add : ∀ a b : A, T (a + b) = T a + T b)
    (hT_smul : ∀ (c : ℂ) (a : A), T (c • a) =
      (if q then star c else c) • T a)
    (hT_norm : ∀ a : A, ‖T a‖ = ‖a‖) :
    p = q ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ a : A, T a = c • S a :=
  hT.exists_unimodular_smul_of_semilinear_isometries rho hrho hrho_injective hS
    (CStarAlgebra.one_lt_rank_of_not_nonempty_starAlgEquiv_complex hA)
    p q hS_add hS_smul hS_norm hT_add hT_smul hT_norm

end CStar

end MaximalBirkhoffJamesFilter
end NormedSpace
