/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorExhaustion
import MathlibAnnex.Analysis.InnerProductSpace.NormPreservingSubmodule

/-!
# The actual top norming eigenspace

For a nonzero finite operator, a unit vector attains the norm precisely when
it is an eigenvector of `a†a` with eigenvalue `‖a‖²`. A coefficient norms `a`
precisely when its input lies in that eigenspace and its output is the ray of
the actual image vector. The zero operator is handled by the separate whole
profile theorem and is never normalized.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def topNormingSubmodule (n : ℕ) (a : Algebra n) : Submodule ℂ (Hilbert n) :=
  LinearMap.ker ((a.adjoint.comp a).toLinearMap -
    (‖a‖ : ℂ) ^ 2 • LinearMap.id)

@[simp]
theorem mem_topNormingSubmodule (n : ℕ) (a : Algebra n) (x : Hilbert n) :
    x ∈ topNormingSubmodule n a ↔ a.adjoint (a x) = (‖a‖ : ℂ) ^ 2 • x := by
  change a.adjoint (a x) - (‖a‖ : ℂ) ^ 2 • x = 0 ↔ _
  exact sub_eq_zero

theorem norm_apply_eq_norm_iff_mem_topNormingSubmodule (n : ℕ)
    (a : Algebra n) (ha : a ≠ 0) (x : Hilbert n) (hx : ‖x‖ = 1) :
    ‖a x‖ = ‖a‖ ↔ x ∈ topNormingSubmodule n a := by
  rw [mem_topNormingSubmodule]
  have han : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hanC : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast han
  constructor
  · intro hax
    let R : Algebra n := (‖a‖⁻¹ : ℂ) • a
    have hR : ‖R‖ = 1 := by
      simp [R, norm_smul, Complex.norm_real, Real.norm_eq_abs, han]
    have hRx : ‖R x‖ = ‖x‖ := by
      simp [R, ContinuousLinearMap.smul_apply, norm_smul, hax, hx,
        Complex.norm_real, Real.norm_eq_abs, han]
    have hRstar : R.adjoint = (‖a‖⁻¹ : ℂ) • a.adjoint := by
      change star ((‖a‖⁻¹ : ℂ) • a) = (‖a‖⁻¹ : ℂ) • star a
      simp
    have hfix := R.adjoint_apply_apply_eq_of_norm_le_one_of_norm_map_eq hR.le x hRx
    rw [hRstar] at hfix
    change (‖a‖⁻¹ : ℂ) • a.adjoint ((‖a‖⁻¹ : ℂ) • a x) = x at hfix
    simp only [map_smul, smul_smul] at hfix
    have hscalar : (‖a‖ : ℂ) ^ 2 * ((‖a‖⁻¹ : ℂ) * (‖a‖⁻¹ : ℂ)) = 1 := by
      push_cast
      field_simp [hanC] <;> ring
    have he := congrArg (fun y : Hilbert n => (‖a‖ : ℂ) ^ 2 • y) hfix
    simpa only [smul_smul, hscalar, one_smul] using he
  · intro heigen
    have hi := congrArg (inner ℂ x) heigen
    rw [a.adjoint_inner_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hx, mul_one, inner_self_eq_norm_sq_to_K] at hi
    change (‖a x‖ : ℂ) ^ 2 = (‖a‖ : ℂ) ^ 2 at hi
    have hre := congrArg Complex.re hi
    norm_cast at hre
    nlinarith [norm_nonneg (a x), norm_nonneg a]

theorem mem_normingProfile_iff_topNormingSubmodule_and_outputRay
    (n : ℕ) [NeZero n] (a : Algebra n) (ha : a ≠ 0) (p : RayPair n) :
    p ∈ normingProfile n a ↔
      p.1.unitRepresentative ∈ topNormingSubmodule n a ∧
      ∃ hax : a p.1.unitRepresentative ≠ 0,
        Projectivization.mk ℂ (a p.1.unitRepresentative) hax = p.2 := by
  constructor
  · intro hp
    have hn := norm_apply_eq_of_mem_normingProfile n a p hp
    have hax : a p.1.unitRepresentative ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hn]; exact norm_ne_zero_iff.mpr ha)
    have hcs : ‖inner ℂ p.2.unitRepresentative (a p.1.unitRepresentative)‖ =
        ‖p.2.unitRepresentative‖ * ‖a p.1.unitRepresentative‖ := by
      simpa only [p.2.norm_unitRepresentative, one_mul, hn, mem_normingProfile] using hp
    obtain ⟨c, hc, hphase⟩ :=
      (norm_inner_eq_norm_iff p.2.unitRepresentative_ne_zero hax).mp hcs
    refine ⟨(norm_apply_eq_norm_iff_mem_topNormingSubmodule n a ha _
      p.1.norm_unitRepresentative).mp hn, hax, ?_⟩
    rw [← p.2.mk_unitRepresentative]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, hphase.symm⟩
  · rintro ⟨hinput, hax, houtput⟩
    have hn := (norm_apply_eq_norm_iff_mem_topNormingSubmodule n a ha _
      p.1.norm_unitRepresentative).mpr hinput
    rw [← p.2.mk_unitRepresentative] at houtput
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp houtput
    rw [mem_normingProfile, ← hn, ← hc]
    simp [inner_smul_right, inner_self_eq_one_of_norm_eq_one p.2.norm_unitRepresentative,
      norm_smul]

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
