/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/

import Mathlib.Analysis.CStarAlgebra.Hom
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientKernelProfile
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MaximalFilterKernel

/-!
# Descent of a specified coefficient-kernel transport

The raw join closure supplies a witness in the actual intersection of right
kernels. Operator proportionality then puts the specified operator in the
range of the target representation. The inverse is obtained from the same
argument for the actual inverse operator equivalence and the same `h.symm`.

This is a conditional descent theorem. The datum is the fixed, proof-carrying
`CoefficientKernelTransport`; no existence of such a datum is asserted here.
No unitality, separability, finite dimension, or positivity of the algebra
vector is used.
-/

section

set_option autoImplicit false

noncomputable section

open Set
open NormedSpace
open NormedSpace.MaximalBirkhoffJamesFilter

universe u v w z

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonzero represented element has an actual unit coefficient anchor outside
its zero profile, in the specified irreducible coefficient family. -/
theorem exists_unit_coefficient_notMem_kernelZeroProfile
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    {a : A} (ha : pi a ≠ 0) :
    ∃ (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1),
      inner ℂ eta (pi a xi) ≠ 0 ∧
        pi.coefficientMaximalBirkhoffJamesFilter hpi xi eta hxi heta ∉
          kernelZeroProfile ℂ A a := by
  classical
  have hex : ∃ U : MaximalBirkhoffJamesFilter ℂ A,
      U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi ∧
        U ∉ kernelZeroProfile ℂ A a := by
    by_contra! hall
    apply ha
    have hinter : a ∈ (⋂ U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
        birkhoffJamesKernel ℂ (U : Set A)) := by
      exact Set.mem_iInter.mpr fun U => Set.mem_iInter.mpr fun hU => hall U hU
    rw [iInter_birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilterFamily pi hpi]
      at hinter
    exact hinter
  obtain ⟨U, hU, hout⟩ := hex
  obtain ⟨xi, eta, hxi, heta, rfl⟩ := hU
  refine ⟨xi, eta, hxi, heta, ?_, hout⟩
  intro hzero
  have hprofile :=
    (coefficientMaximalBirkhoffJamesFilter_mem_coefficientKernelProfile_iff
      pi hpi (pi a) xi eta hxi heta).mpr hzero
  rw [coefficientKernelProfile_apply] at hprofile
  exact hout hprofile.2

namespace CoefficientKernelTransport

variable {B : Type v} [NonUnitalCStarAlgebra B]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {pi : NonUnitalCStarRepresentation A H} {hpi : pi.IsIrreducible}
variable {rho : NonUnitalCStarRepresentation B K} {hrho : rho.IsIrreducible}
variable {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}

/-- The image representation is faithful because the same raw join
 equivalence sends the actual faithful coefficient family onto its family. -/
theorem injective_target (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    Function.Injective rho := by
  apply (joinClosure_coefficientMaximalBirkhoffJamesFilterFamily_eq_univ_iff_injective
    rho hrho).mp
  calc
    joinClosure ℂ B (coefficientMaximalBirkhoffJamesFilterFamily rho hrho) =
        joinClosure ℂ B (h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi) := by
      rw [d.image_coefficientMaximalBirkhoffJamesFilterFamily]
    _ = h '' joinClosure ℂ A (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :=
      (hh _).symm
    _ = h '' Set.univ := by
      rw [(joinClosure_coefficientMaximalBirkhoffJamesFilterFamily_eq_univ_iff_injective
        pi hpi).mpr hpi_injective]
    _ = Set.univ := by simp

/-- Every element of the actual image-profile kernel intersection represents
an operator on the line through the specified transported operator. This
statement is for arbitrary elements, not only positive ones. -/
theorem exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (a : A) {b : B}
    (hb : b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a,
      birkhoffJamesKernel ℂ (V : Set B))) :
    ∃ c : ℂ, rho b = c • d.operatorEquiv (pi a) := by
  apply exists_eq_smul_of_coefficientKernelProfile_subset rho hrho
    (d.operatorEquiv (pi a)) (rho b)
  rw [← d.image_coefficientKernelProfile (pi a)]
  rintro V ⟨U, hU, rfl⟩
  rw [coefficientKernelProfile_apply] at hU ⊢
  refine ⟨?_, ?_⟩
  · rw [← d.image_coefficientMaximalBirkhoffJamesFilterFamily]
    exact ⟨U, hU.1, rfl⟩
  · exact Set.mem_iInter.mp (Set.mem_iInter.mp hb (h U)) ⟨U, hU.2, rfl⟩

variable [Nontrivial A] [Nontrivial B]

/-- The raw closure witness is nonzero in the same target representation.
The anchor is obtained in the source family, transported by the same `h`,
and the witness is the actual A1d kernel-intersection witness. -/
theorem exists_mem_iInter_image_kernelZeroProfile_apply_ne_zero
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    {a : A} (ha : pi a ≠ 0) :
    ∃ b : B,
      b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a,
        birkhoffJamesKernel ℂ (V : Set B)) ∧ rho b ≠ 0 := by
  obtain ⟨xi, eta, hxi, heta, _, hout⟩ :=
    exists_unit_coefficient_notMem_kernelZeroProfile pi hpi ha
  let U : MaximalBirkhoffJamesFilter ℂ A :=
    pi.coefficientMaximalBirkhoffJamesFilter hpi xi eta hxi heta
  obtain ⟨b, hb, hbU⟩ :=
    exists_mem_iInter_image_kernelZeroProfile_notMem_kernel ℂ hh hout
  refine ⟨b, hb, ?_⟩
  intro hzero
  have hfamily : h U ∈ coefficientMaximalBirkhoffJamesFilterFamily rho hrho := by
    rw [← d.image_coefficientMaximalBirkhoffJamesFilterFamily]
    exact ⟨U, ⟨xi, eta, hxi, heta, rfl⟩, rfl⟩
  have hprofile : h U ∈ coefficientKernelProfile rho hrho (rho b) := by
    rw [hzero, coefficientKernelProfile_zero]
    exact hfamily
  rw [coefficientKernelProfile_apply] at hprofile
  exact hbU hprofile.2

/-- Raw join descent places the same operator in the actual range of `rho`.
The inverse scalar is applied in the algebra; target faithfulness is not
needed for this range inclusion. -/
theorem exists_apply_eq (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : ∃ b : B, rho b = d.operatorEquiv (pi a) := by
  by_cases ha : pi a = 0
  · refine ⟨0, ?_⟩
    rw [_root_.map_zero, ha, d.map_zero]
  · obtain ⟨b, hb, hb0⟩ :=
      d.exists_mem_iInter_image_kernelZeroProfile_apply_ne_zero hh ha
    obtain ⟨c, hc⟩ :=
      d.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
    have hc0 : c ≠ 0 := by
      intro hc0
      apply hb0
      rw [hc, hc0, zero_smul]
    refine ⟨c⁻¹ • b, ?_⟩
    rw [_root_.map_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The range inclusion as membership in the actual set-theoretic range. -/
theorem operatorEquiv_apply_mem_range
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : d.operatorEquiv (pi a) ∈ Set.range rho :=
  d.exists_apply_eq hh a

/-- Choice of the inverse of `rho` only on the proved actual range. -/
def descent (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : B :=
  Classical.choose (d.exists_apply_eq hh a)

/-- Evaluation at the actual range inverse. -/
theorem apply_descent (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : rho (d.descent hh a) = d.operatorEquiv (pi a) :=
  Classical.choose_spec (d.exists_apply_eq hh a)

/-- The actual inverse argument, with `operatorEquiv.symm` and `h.symm`,
provides a two-sided inverse; it is not inferred from isometry. -/
def equiv (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    A ≃ B where
  toFun := d.descent hh
  invFun := d.symm.descent hh.symm
  left_inv a := by
    apply hpi_injective
    calc
      pi (d.symm.descent hh.symm (d.descent hh a)) =
          d.operatorEquiv.symm (rho (d.descent hh a)) :=
        d.symm.apply_descent hh.symm _
      _ = d.operatorEquiv.symm (d.operatorEquiv (pi a)) := by rw [d.apply_descent]
      _ = pi a := d.operatorEquiv.symm_apply_apply _
  right_inv b := by
    apply d.injective_target hpi_injective hh
    calc
      rho (d.descent hh (d.symm.descent hh.symm b)) =
          d.operatorEquiv (pi (d.symm.descent hh.symm b)) := d.apply_descent hh _
      _ = d.operatorEquiv (d.operatorEquiv.symm (rho b)) := by
        rw [d.symm.apply_descent]
        rfl
      _ = rho b := d.operatorEquiv.apply_symm_apply _

/-- The forward algebra equivalence has the prescribed represented value. -/
theorem apply_equiv (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : rho (d.equiv hpi_injective hh a) = d.operatorEquiv (pi a) :=
  d.apply_descent hh a

/-- The inverse algebra equivalence has the actual inverse operator value. -/
theorem apply_equiv_symm (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (b : B) : pi ((d.equiv hpi_injective hh).symm b) =
      d.operatorEquiv.symm (rho b) :=
  d.symm.apply_descent hh.symm b

/-- The actual forward map is injective. -/
theorem injective_equiv (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    Function.Injective (d.equiv hpi_injective hh) :=
  (d.equiv hpi_injective hh).injective

/-- The actual forward map is surjective with the displayed inverse preimage. -/
theorem surjective_equiv (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    Function.Surjective (d.equiv hpi_injective hh) := by
  intro b
  exact ⟨(d.equiv hpi_injective hh).symm b,
    (d.equiv hpi_injective hh).apply_symm_apply b⟩

/-- Zero follows from evaluation and target faithfulness. -/
@[simp] theorem equiv_zero (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    d.equiv hpi_injective hh 0 = 0 := by
  apply d.injective_target hpi_injective hh
  rw [d.apply_equiv, _root_.map_zero, d.map_zero, _root_.map_zero]

/-- Additivity is inherited from the same operator equivalence. -/
theorem map_add_equiv (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a b : A) : d.equiv hpi_injective hh (a + b) =
      d.equiv hpi_injective hh a + d.equiv hpi_injective hh b := by
  apply d.injective_target hpi_injective hh
  rw [d.apply_equiv, _root_.map_add, d.map_add, _root_.map_add, d.apply_equiv, d.apply_equiv]

/-- The parity is the same Bool as in the fixed operator datum. -/
theorem map_smul_equiv (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (c : ℂ) (a : A) : d.equiv hpi_injective hh (c • a) =
      (if d.conjugatesScalars then star c else c) • d.equiv hpi_injective hh a := by
  apply d.injective_target hpi_injective hh
  rw [d.apply_equiv, _root_.map_smul, d.map_smul, _root_.map_smul, d.apply_equiv]

/-- The descended element lies in the actual intersection of all kernels of
its transported zero profile. The zero case uses the A1d total-intersection
identity; the nonzero case uses the actual nonzero closure witness. -/
theorem equiv_mem_iInter_image_kernelZeroProfile
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : d.equiv hpi_injective hh a ∈
      (⋂ V ∈ h '' kernelZeroProfile ℂ A a,
        birkhoffJamesKernel ℂ (V : Set B)) := by
  by_cases ha : a = 0
  · subst a
    rw [d.equiv_zero, iInter_image_kernelZeroProfile_zero ℂ h]
    exact Set.mem_singleton 0
  · have hpa : pi a ≠ 0 := by
      intro hzero
      exact ha (hpi_injective (by simpa only [_root_.map_zero] using hzero))
    obtain ⟨b, hb, hb0⟩ :=
      d.exists_mem_iInter_image_kernelZeroProfile_apply_ne_zero hh hpa
    obtain ⟨c, hc⟩ :=
      d.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
    have hc0 : c ≠ 0 := by
      intro hc0
      apply hb0
      rw [hc, hc0, zero_smul]
    have hval : d.equiv hpi_injective hh a = c⁻¹ • b := by
      apply d.injective_target hpi_injective hh
      rw [d.apply_equiv, _root_.map_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hval]
    apply Set.mem_iInter.mpr
    intro V
    apply Set.mem_iInter.mpr
    intro hV
    exact (birkhoffJamesKernelSubmodule V).smul_mem c⁻¹
      (Set.mem_iInter.mp (Set.mem_iInter.mp hb V) hV)

/-- The actual intersection `L_a` is precisely the complex line through the
actual descended element, including `a = 0`. Its carrier is the original
intersection, not a newly substituted kernel predicate. -/
theorem iInter_image_kernelZeroProfile_eq_setOf_smul_equiv
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) :
    (⋂ V ∈ h '' kernelZeroProfile ℂ A a,
      birkhoffJamesKernel ℂ (V : Set B)) =
        {b : B | ∃ c : ℂ, b = c • d.equiv hpi_injective hh a} := by
  ext b
  constructor
  · intro hb
    obtain ⟨c, hc⟩ :=
      d.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
    refine ⟨c, d.injective_target hpi_injective hh ?_⟩
    rw [_root_.map_smul, d.apply_equiv]
    exact hc
  · rintro ⟨c, rfl⟩
    have ha := d.equiv_mem_iInter_image_kernelZeroProfile hpi_injective hh a
    exact Set.mem_iInter.mpr fun V => Set.mem_iInter.mpr fun hV =>
      (birkhoffJamesKernelSubmodule V).smul_mem c
        (Set.mem_iInter.mp (Set.mem_iInter.mp ha V) hV)

/-- Same-`h` transport of all actual kernel zero profiles follows from their
raw join closedness and the actual intersection computation. -/
theorem image_kernelZeroProfile_equiv
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : h '' kernelZeroProfile ℂ A a =
      kernelZeroProfile ℂ B (d.equiv hpi_injective hh a) := by
  ext V
  constructor
  · intro hV
    exact Set.mem_iInter.mp
      (Set.mem_iInter.mp (d.equiv_mem_iInter_image_kernelZeroProfile hpi_injective hh a) V) hV
  · intro hV
    rw [← (isClosed_image_kernelZeroProfile ℂ hh a).closure_eq]
    apply (mem_joinClosure_iff_iInter_kernel_subset ℂ B).mpr
    intro b hb
    rw [d.iInter_image_kernelZeroProfile_eq_setOf_smul_equiv hpi_injective hh a] at hb
    obtain ⟨c, rfl⟩ := hb
    exact (birkhoffJamesKernelSubmodule V).smul_mem c hV

/-- Membership in each source kernel agrees with membership in the same
specified target kernel under the actual descended equivalence. -/
theorem mem_birkhoffJamesKernel_equiv_iff
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) (U : MaximalBirkhoffJamesFilter ℂ A) :
    d.equiv hpi_injective hh a ∈ birkhoffJamesKernel ℂ (h U : Set B) ↔
      a ∈ birkhoffJamesKernel ℂ (U : Set A) := by
  change h U ∈ kernelZeroProfile ℂ B (d.equiv hpi_injective hh a) ↔
    U ∈ kernelZeroProfile ℂ A a
  rw [← d.image_kernelZeroProfile_equiv hpi_injective hh a]
  constructor
  · rintro ⟨V, hV, heq⟩
    exact h.injective heq ▸ hV
  · intro hU
    exact ⟨U, hU, rfl⟩

/-- The actual descended equivalence lifts all specified right kernels. -/
theorem isKernelLifting_equiv
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    IsKernelLifting h (d.equiv hpi_injective hh) := by
  intro U
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (d.mem_birkhoffJamesKernel_equiv_iff hpi_injective hh a U).mpr ha
  · intro hb
    refine ⟨(d.equiv hpi_injective hh).symm b, ?_,
      (d.equiv hpi_injective hh).apply_symm_apply b⟩
    apply (d.mem_birkhoffJamesKernel_equiv_iff hpi_injective hh
      ((d.equiv hpi_injective hh).symm b) U).mp
    simpa only [Equiv.apply_symm_apply] using hb

/-- Both faithful nonunital representations are isometric, and the specified
operator equivalence preserves norm. No surjectivity is inferred here. -/
theorem norm_equiv (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a : A) : ‖d.equiv hpi_injective hh a‖ = ‖a‖ := by
  calc
    ‖d.equiv hpi_injective hh a‖ = ‖rho (d.equiv hpi_injective hh a)‖ :=
      (NonUnitalStarAlgHom.norm_map rho (d.injective_target hpi_injective hh) _).symm
    _ = ‖d.operatorEquiv (pi a)‖ := by rw [d.apply_equiv]
    _ = ‖pi a‖ := d.norm_map _
    _ = ‖a‖ := NonUnitalStarAlgHom.norm_map pi hpi_injective a

/-- Both complex and conjugate-complex scalar laws give the same BJ
preservation and reflection, using the inverse scalar `star c` in the latter
case. -/
theorem birkhoffJamesOrthogonal_equiv_iff
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (a b : A) :
    BirkhoffJamesOrthogonal ℂ (d.equiv hpi_injective hh a) (d.equiv hpi_injective hh b) ↔
      BirkhoffJamesOrthogonal ℂ a b := by
  constructor
  · intro hab c
    calc
      ‖a‖ = ‖d.equiv hpi_injective hh a‖ := (d.norm_equiv hpi_injective hh a).symm
      _ ≤ ‖d.equiv hpi_injective hh a +
          (if d.conjugatesScalars then star c else c) • d.equiv hpi_injective hh b‖ :=
        hab (if d.conjugatesScalars then star c else c)
      _ = ‖d.equiv hpi_injective hh (a + c • b)‖ := by
        rw [d.map_add_equiv, d.map_smul_equiv]
      _ = ‖a + c • b‖ := d.norm_equiv hpi_injective hh _
  · intro hab c
    let q : ℂ := if d.conjugatesScalars then star c else c
    have hq : (if d.conjugatesScalars then star q else q) = c := by
      cases hbool : d.conjugatesScalars <;> simp [q, hbool]
    calc
      ‖d.equiv hpi_injective hh a‖ = ‖a‖ := d.norm_equiv hpi_injective hh a
      _ ≤ ‖a + q • b‖ := hab q
      _ = ‖d.equiv hpi_injective hh (a + q • b)‖ := (d.norm_equiv hpi_injective hh _).symm
      _ = ‖d.equiv hpi_injective hh a + c • d.equiv hpi_injective hh b‖ := by
        rw [d.map_add_equiv, d.map_smul_equiv, hq]

/-- The same constructed equivalence lifts the specified right kernels and
preserves and reflects Birkhoff-James orthogonality. -/
theorem isBirkhoffJamesLifting_equiv
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    IsBirkhoffJamesLifting h (d.equiv hpi_injective hh) :=
  ⟨d.isKernelLifting_equiv hpi_injective hh,
    d.birkhoffJamesOrthogonal_equiv_iff hpi_injective hh⟩

/-- Existing lifting APIs recover all actual maximal-filter carrier images,
for the very same prescribed `h`. -/
theorem isFilterLifting_equiv
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    IsFilterLifting h (d.equiv hpi_injective hh) :=
  (d.isBirkhoffJamesLifting_equiv hpi_injective hh).isFilterLifting

/-- Both raw closures are preserved by the same original `h`. This conclusion
makes no empty-preservation assertion for the second raw closure. -/
theorem preservesClosures_equiv
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    PreservesClosures h :=
  (d.isBirkhoffJamesLifting_equiv hpi_injective hh).preservesClosures

/-- All inverse lifting predicates use the actual inverse algebra map and
`h.symm`; there is no independently chosen inverse. -/
theorem liftings_equiv_symm
    (d : CoefficientKernelTransport pi hpi rho hrho h)
    (hpi_injective : Function.Injective pi)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    IsKernelLifting h.symm (d.equiv hpi_injective hh).symm ∧
      IsBirkhoffJamesLifting h.symm (d.equiv hpi_injective hh).symm ∧
      IsFilterLifting h.symm (d.equiv hpi_injective hh).symm :=
  ⟨(d.isKernelLifting_equiv hpi_injective hh).symm,
    (d.isBirkhoffJamesLifting_equiv hpi_injective hh).symm,
    (d.isFilterLifting_equiv hpi_injective hh).symm⟩

end CoefficientKernelTransport

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace NormedSpace.MaximalBirkhoffJamesFilter

/-- Conditional primitive descent, with target faithfulness as a conclusion,
the actual represented value, the datum's scalar parity, and all three
specified lifting predicates. -/
theorem exists_isBirkhoffJamesLifting_of_coefficientKernelTransport
    {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [Nontrivial A]
    [NonUnitalCStarAlgebra B] [Nontrivial B]
    {H : Type w} {K : Type z}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pi : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (d : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.CoefficientKernelTransport
      pi hpi rho hrho h) :
    Function.Injective rho ∧
      ∃ S : A ≃ B,
        (∀ a, rho (S a) = d.operatorEquiv (pi a)) ∧
        (∀ a b, S (a + b) = S a + S b) ∧
        (∀ (c : ℂ) a, S (c • a) =
          (if d.conjugatesScalars then star c else c) • S a) ∧
        (∀ a, ‖S a‖ = ‖a‖) ∧
        IsKernelLifting h S ∧ IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S := by
  exact ⟨d.injective_target hpi_injective hh, d.equiv hpi_injective hh,
    d.apply_equiv hpi_injective hh, d.map_add_equiv hpi_injective hh,
    d.map_smul_equiv hpi_injective hh, d.norm_equiv hpi_injective hh,
    d.isKernelLifting_equiv hpi_injective hh,
    d.isBirkhoffJamesLifting_equiv hpi_injective hh,
    d.isFilterLifting_equiv hpi_injective hh⟩

end NormedSpace.MaximalBirkhoffJamesFilter
