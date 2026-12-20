/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/

import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterRulings
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite projective spans in actual coefficient-filter rulings

All coefficient equalities occur on the original algebra. The original-algebra
finite span theorem is used directly; no normal-part or closed-image adapter is
assumed. The target slot is conjugate linear, including in the finite sum below.
-/


set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators LinearAlgebra.Projectivization

namespace Projectivization

universe v i
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The existing projective span agrees with the algebraic span of the chosen
unit representatives, without finite-dimensionality or closure in norm. -/
theorem mem_span_range_iff_unitRepresentative_mem {ι : Type i}
    (p : ι → ℙ ℂ H) (q : ℙ ℂ H) :
    q ∈ Projectivization.Subspace.span (Set.range p) ↔
      q.unitRepresentative ∈
        Submodule.span ℂ (Set.range fun j => (p j).unitRepresentative) := by
  let W := Projectivization.Subspace.span (Set.range p)
  let Y := Submodule.span ℂ (Set.range fun j => (p j).unitRepresentative)
  have hWY : W ≤ Y.projectivization := by
    apply Projectivization.Subspace.span_le_subspace_iff.mpr
    rintro _ ⟨j, rfl⟩
    rw [← (p j).mk_unitRepresentative]
    exact (Submodule.mk_mem_projectivization_iff Y (p j).unitRepresentative_ne_zero).2
      (Submodule.subset_span (Set.mem_range_self j))
  have hYW : Y ≤ Projectivization.Subspace.submodule W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply (Projectivization.Subspace.mem_submodule_iff W (p j).unitRepresentative_ne_zero).2
    rw [Projectivization.mk_unitRepresentative]
    exact Projectivization.Subspace.subset_span (Set.range p) (Set.mem_range_self j)
  constructor
  · intro hq
    exact (Submodule.mk_mem_projectivization_iff Y q.unitRepresentative_ne_zero).mp
      (by simpa only [Projectivization.mk_unitRepresentative] using hWY hq)
  · intro hq
    simpa only [Projectivization.mk_unitRepresentative] using
      (Projectivization.Subspace.mem_submodule_iff W q.unitRepresentative_ne_zero).mp (hYW hq)

end Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z i
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)

/-- Normalization preserves the actual coefficient kernel on the original algebra. -/
theorem ker_matrixCoefficient_normalized
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    (matrixCoefficient pi ((‖x‖⁻¹ : ℂ) • x) ((‖y‖⁻¹ : ℂ) • y)).ker =
      (matrixCoefficient pi x y).ker := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  ext a
  change matrixCoefficient pi ((‖x‖⁻¹ : ℂ) • x) ((‖y‖⁻¹ : ℂ) • y) a = 0 ↔
    matrixCoefficient pi x y a = 0
  simp [matrixCoefficient_smul_left, matrixCoefficient_smul_right,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hxn, hyn]

theorem birkhoffJamesKernel_coefficientFilterPoint
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    NormedSpace.birkhoffJamesKernel ℂ
        ((coefficientFilterPoint pi hpi x y hx hy).val : Set A) =
      ((matrixCoefficient pi x y).ker : Set A) := by
  change NormedSpace.birkhoffJamesKernel ℂ
      (coefficientMaximalBirkhoffJamesFilter pi hpi ((‖x‖⁻¹ : ℂ) • x) ((‖y‖⁻¹ : ℂ) • y)
        (norm_smul_inv_norm (𝕜 := ℂ) hx) (norm_smul_inv_norm (𝕜 := ℂ) hy) : Set A) = _
  rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  exact congrArg (fun L : Submodule ℂ A => (L : Set A))
    (ker_matrixCoefficient_normalized pi x y hx hy)

/-- Finite raw joins in arbitrary nonzero representatives. The right hand
side uses the unnormalized coefficients on the original algebra. -/
theorem mem_joinClosure_range_coefficientFilterPoint_iff_mem_span
    {ι : Type i} [Finite ι] (x y : ι → H) (z w : H)
    (hx : ∀ j, x j ≠ 0) (hy : ∀ j, y j ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    (coefficientFilterPoint pi hpi z w hz hw).val ∈
        NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
          (Set.range fun j => (coefficientFilterPoint pi hpi (x j) (y j) (hx j) (hy j)).val) ↔
      matrixCoefficient pi z w ∈
        Submodule.span ℂ (Set.range fun j => matrixCoefficient pi (x j) (y j)) := by
  letI : Nontrivial A := by
    obtain ⟨a, ha⟩ := hpi.1
    refine ⟨⟨a, 0, ?_⟩⟩
    intro hz
    apply ha
    rw [hz, map_zero]
  rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset,
    Set.biInter_range]
  simp_rw [birkhoffJamesKernel_coefficientFilterPoint]
  rw [← Submodule.coe_iInf]
  exact ContinuousLinearMap.iInf_ker_le_ker_iff_mem_span
    (fun j => matrixCoefficient pi (x j) (y j)) (matrixCoefficient pi z w)

/-- The general finite-join law in the actual projective coordinates. -/
theorem mem_joinClosure_range_coefficientFilterProjectivizationEquiv_iff_mem_span
    {ι : Type i} [Finite ι] (p : ι → (ℙ ℂ H) × (ℙ ℂ H))
    (q : (ℙ ℂ H) × (ℙ ℂ H)) :
    (coefficientFilterProjectivizationEquiv pi hpi q).val ∈
        NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
          (Set.range fun j => (coefficientFilterProjectivizationEquiv pi hpi (p j)).val) ↔
      matrixCoefficient pi q.1.unitRepresentative q.2.unitRepresentative ∈
        Submodule.span ℂ (Set.range fun j =>
          matrixCoefficient pi (p j).1.unitRepresentative (p j).2.unitRepresentative) :=
  mem_joinClosure_range_coefficientMaximalBirkhoffJamesFilter_iff_mem_span pi hpi
    (fun j => (p j).1.unitRepresentative) (fun j => (p j).2.unitRepresentative)
    q.1.unitRepresentative q.2.unitRepresentative
    (fun j => (p j).1.norm_unitRepresentative) (fun j => (p j).2.norm_unitRepresentative)
    q.1.norm_unitRepresentative q.2.norm_unitRepresentative

include hpi in
/-- With fixed source, finite coefficient span is target vector span.
The coefficients of the target sum are conjugated explicitly. -/
theorem matrixCoefficient_mem_span_fixed_source_iff
    {ι : Type i} [Finite ι] (x : H) (y : ι → H) (z w : H)
    (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    matrixCoefficient pi z w ∈
        Submodule.span ℂ (Set.range fun j => matrixCoefficient pi x (y j)) ↔
      Submodule.span ℂ {z} = Submodule.span ℂ {x} ∧
        w ∈ Submodule.span ℂ (Set.range y) := by
  classical
  letI := Fintype.ofFinite ι
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    let v : H := ∑ j, star (c j) • y j
    have hsum : (∑ j, c j • matrixCoefficient pi x (y j)) =
        matrixCoefficient pi x v := by
      ext a
      simp [v, matrixCoefficient_apply, sum_inner, inner_smul_left]
    have heq : matrixCoefficient pi z w = matrixCoefficient pi x v := hc.symm.trans hsum
    have hv : v ≠ 0 := by
      intro hv
      apply (matrixCoefficient_ne_zero_iff pi hpi z w).2 ⟨hz, hw⟩
      simpa only [hv, matrixCoefficient_zero_right] using heq
    have hlines := (ker_matrixCoefficient_eq_iff_span_eq_and_span_eq pi hpi
      (x₁ := x) (x₂ := z) (y₁ := v) (y₂ := w) hx hz hv hw).mp
      (congrArg (fun f : A →L[ℂ] ℂ => f.ker) heq.symm)
    have hvspan : v ∈ Submodule.span ℂ (Set.range y) :=
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self j)))
    have hvle : Submodule.span ℂ {v} ≤ Submodule.span ℂ (Set.range y) := by
      apply Submodule.span_le.mpr
      rintro _ rfl
      exact hvspan
    have hwv : w ∈ Submodule.span ℂ {v} := by
      rw [hlines.2]
      exact Submodule.subset_span (by simp)
    exact ⟨hlines.1.symm, hvle hwv⟩
  · rintro ⟨hzx, hwy⟩
    have hzx' : z ∈ Submodule.span ℂ {x} := by
      rw [← hzx]
      exact Submodule.subset_span (by simp)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hzx'
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hwy
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun j => t * star (c j), ?_⟩
    rw [← ht, ← hc]
    ext a
    simp [matrixCoefficient_apply, map_smul, sum_inner, inner_smul_left,
      inner_smul_right, Finset.mul_sum, Finset.sum_mul,
      mul_comm, mul_left_comm, mul_assoc]

include hpi in
/-- With fixed target, finite coefficient span is the ordinary source vector span. -/
theorem matrixCoefficient_mem_span_fixed_target_iff
    {ι : Type i} [Finite ι] (x : ι → H) (y z w : H)
    (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    matrixCoefficient pi z w ∈
        Submodule.span ℂ (Set.range fun j => matrixCoefficient pi (x j) y) ↔
      z ∈ Submodule.span ℂ (Set.range x) ∧
        Submodule.span ℂ {w} = Submodule.span ℂ {y} := by
  classical
  letI := Fintype.ofFinite ι
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    let v : H := ∑ j, c j • x j
    have hsum : (∑ j, c j • matrixCoefficient pi (x j) y) =
        matrixCoefficient pi v y := by
      ext a
      simp [v, matrixCoefficient_apply, inner_sum, inner_smul_right]
    have heq : matrixCoefficient pi z w = matrixCoefficient pi v y := hc.symm.trans hsum
    have hv : v ≠ 0 := by
      intro hv
      apply (matrixCoefficient_ne_zero_iff pi hpi z w).2 ⟨hz, hw⟩
      simpa only [hv, matrixCoefficient_zero_left] using heq
    have hlines := (ker_matrixCoefficient_eq_iff_span_eq_and_span_eq pi hpi
      (x₁ := v) (x₂ := z) (y₁ := y) (y₂ := w) hv hz hy hw).mp
      (congrArg (fun f : A →L[ℂ] ℂ => f.ker) heq.symm)
    have hvspan : v ∈ Submodule.span ℂ (Set.range x) :=
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self j)))
    have hvle : Submodule.span ℂ {v} ≤ Submodule.span ℂ (Set.range x) := by
      apply Submodule.span_le.mpr
      rintro _ rfl
      exact hvspan
    have hzv : z ∈ Submodule.span ℂ {v} := by
      rw [hlines.1]
      exact Submodule.subset_span (by simp)
    exact ⟨hvle hzv, hlines.2.symm⟩
  · rintro ⟨hzx, hwy⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hzx
    have hwy' : w ∈ Submodule.span ℂ {y} := by
      rw [← hwy]
      exact Submodule.subset_span (by simp)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hwy'
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun j => star t * c j, ?_⟩
    rw [← ht, ← hc]
    ext a
    simp [matrixCoefficient_apply, map_smul, map_sum, inner_sum,
      inner_smul_left, inner_smul_right, Finset.mul_sum, Finset.sum_mul,
      mul_comm, mul_left_comm, mul_assoc]

theorem mem_closure_range_coefficientFilterUnitPoint_fixed_source_iff
    {ι : Type i} [Finite ι] (x : H) (y : ι → H) (z w : H)
    (hx : ‖x‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    coefficientFilterUnitPoint pi hpi z w hz hw ∈
        (coefficientFilterClosureSpace pi hpi).closure
          (Set.range fun j => coefficientFilterUnitPoint pi hpi x (y j) hx (hy j)) ↔
      Submodule.span ℂ {z} = Submodule.span ℂ {x} ∧
        w ∈ Submodule.span ℂ (Set.range y) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  simpa only [coefficientFilterClosureSpace_closure, Set.mem_preimage,
    ← Set.range_comp', coefficientFilterUnitPoint_val] using
    (mem_joinClosure_range_coefficientMaximalBirkhoffJamesFilter_iff_mem_span
      pi hpi (fun _ => x) y z w (fun _ => hx) hy hz hw).trans
      (matrixCoefficient_mem_span_fixed_source_iff pi hpi x y z w hx0 hz0 hw0)

theorem mem_closure_range_coefficientFilterUnitPoint_fixed_target_iff
    {ι : Type i} [Finite ι] (x : ι → H) (y z w : H)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    coefficientFilterUnitPoint pi hpi z w hz hw ∈
        (coefficientFilterClosureSpace pi hpi).closure
          (Set.range fun j => coefficientFilterUnitPoint pi hpi (x j) y (hx j) hy) ↔
      z ∈ Submodule.span ℂ (Set.range x) ∧
        Submodule.span ℂ {w} = Submodule.span ℂ {y} := by
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  simpa only [coefficientFilterClosureSpace_closure, Set.mem_preimage,
    ← Set.range_comp', coefficientFilterUnitPoint_val] using
    (mem_joinClosure_range_coefficientMaximalBirkhoffJamesFilter_iff_mem_span
      pi hpi x (fun _ => y) z w hx (fun _ => hy) hz hw).trans
      (matrixCoefficient_mem_span_fixed_target_iff pi hpi x y z w hy0 hz0 hw0)

/-- Every point of the relative finite closure of a row has the same first ray. -/
theorem mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_source_iff
    {ι : Type i} [Finite ι] (p : ℙ ℂ H) (q : ι → ℙ ℂ H)
    (r : (ℙ ℂ H) × (ℙ ℂ H)) :
    coefficientFilterProjectivizationEquiv pi hpi r ∈
        (coefficientFilterClosureSpace pi hpi).closure
          (Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (p, q j)) ↔
      r.1 = p ∧ r.2 ∈ Projectivization.Subspace.span (Set.range q) := by
  change coefficientFilterUnitPoint pi hpi r.1.unitRepresentative r.2.unitRepresentative
      r.1.norm_unitRepresentative r.2.norm_unitRepresentative ∈
    (coefficientFilterClosureSpace pi hpi).closure
      (Set.range fun j => coefficientFilterUnitPoint pi hpi p.unitRepresentative
        (q j).unitRepresentative p.norm_unitRepresentative (q j).norm_unitRepresentative) ↔ _
  rw [mem_closure_range_coefficientFilterUnitPoint_fixed_source_iff,
    Projectivization.span_unitRepresentative_eq_iff,
    Projectivization.mem_span_range_iff_unitRepresentative_mem]

theorem mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_target_iff
    {ι : Type i} [Finite ι] (p : ι → ℙ ℂ H) (q : ℙ ℂ H)
    (r : (ℙ ℂ H) × (ℙ ℂ H)) :
    coefficientFilterProjectivizationEquiv pi hpi r ∈
        (coefficientFilterClosureSpace pi hpi).closure
          (Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (p j, q)) ↔
      r.1 ∈ Projectivization.Subspace.span (Set.range p) ∧ r.2 = q := by
  change coefficientFilterUnitPoint pi hpi r.1.unitRepresentative r.2.unitRepresentative
      r.1.norm_unitRepresentative r.2.norm_unitRepresentative ∈
    (coefficientFilterClosureSpace pi hpi).closure
      (Set.range fun j => coefficientFilterUnitPoint pi hpi (p j).unitRepresentative
        q.unitRepresentative (p j).norm_unitRepresentative q.norm_unitRepresentative) ↔ _
  rw [mem_closure_range_coefficientFilterUnitPoint_fixed_target_iff,
    Projectivization.span_unitRepresentative_eq_iff,
    Projectivization.mem_span_range_iff_unitRepresentative_mem]

/-- Equality of the whole relative row closure with the whole projective span image. -/
theorem closure_range_coefficientFilterProjectivizationEquiv_fixed_source
    {ι : Type i} [Finite ι] (p : ℙ ℂ H) (q : ι → ℙ ℂ H) :
    (coefficientFilterClosureSpace pi hpi).closure
        (Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (p, q j)) =
      (fun r => coefficientFilterProjectivizationEquiv pi hpi (p, r)) ''
        (Projectivization.Subspace.span (Set.range q) : Set (ℙ ℂ H)) := by
  ext U
  obtain ⟨r, rfl⟩ := (coefficientFilterProjectivizationEquiv pi hpi).surjective U
  rw [mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_source_iff]
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨r.2, hr, congrArg (coefficientFilterProjectivizationEquiv pi hpi)
      (Prod.ext h.symm rfl)⟩
  · rintro ⟨s, hs, heq⟩
    have heq' := (coefficientFilterProjectivizationEquiv pi hpi).injective heq
    exact ⟨(congrArg Prod.fst heq').symm, congrArg Prod.snd heq' ▸ hs⟩

theorem closure_range_coefficientFilterProjectivizationEquiv_fixed_target
    {ι : Type i} [Finite ι] (p : ι → ℙ ℂ H) (q : ℙ ℂ H) :
    (coefficientFilterClosureSpace pi hpi).closure
        (Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (p j, q)) =
      (fun r => coefficientFilterProjectivizationEquiv pi hpi (r, q)) ''
        (Projectivization.Subspace.span (Set.range p) : Set (ℙ ℂ H)) := by
  ext U
  obtain ⟨r, rfl⟩ := (coefficientFilterProjectivizationEquiv pi hpi).surjective U
  rw [mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_target_iff]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨r.1, hr, congrArg (coefficientFilterProjectivizationEquiv pi hpi)
      (Prod.ext rfl h.symm)⟩
  · rintro ⟨s, hs, heq⟩
    have heq' := (coefficientFilterProjectivizationEquiv pi hpi).injective heq
    exact ⟨congrArg Prod.fst heq' ▸ hs, (congrArg Prod.snd heq').symm⟩

theorem closure_image_coefficientFilterProjectivizationEquiv_fixed_source_of_finite
    (p : ℙ ℂ H) (s : Set (ℙ ℂ H)) (hs : s.Finite) :
    (coefficientFilterClosureSpace pi hpi).closure
        ((fun q => coefficientFilterProjectivizationEquiv pi hpi (p, q)) '' s) =
      (fun q => coefficientFilterProjectivizationEquiv pi hpi (p, q)) ''
        (Projectivization.Subspace.span s : Set (ℙ ℂ H)) := by
  letI : Fintype s := hs.fintype
  have hr : Set.range (fun q : s => q.val) = s := by ext q; simp
  have hi : Set.range (fun q : s => coefficientFilterProjectivizationEquiv pi hpi (p, q.val)) =
      (fun q => coefficientFilterProjectivizationEquiv pi hpi (p, q)) '' s := by
    ext U
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.val, q.property, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  simpa only [hr, hi] using
    closure_range_coefficientFilterProjectivizationEquiv_fixed_source pi hpi p (fun q : s => q.val)

theorem closure_image_coefficientFilterProjectivizationEquiv_fixed_target_of_finite
    (s : Set (ℙ ℂ H)) (hs : s.Finite) (q : ℙ ℂ H) :
    (coefficientFilterClosureSpace pi hpi).closure
        ((fun p => coefficientFilterProjectivizationEquiv pi hpi (p, q)) '' s) =
      (fun p => coefficientFilterProjectivizationEquiv pi hpi (p, q)) ''
        (Projectivization.Subspace.span s : Set (ℙ ℂ H)) := by
  letI : Fintype s := hs.fintype
  have hr : Set.range (fun p : s => p.val) = s := by ext p; simp
  have hi : Set.range (fun p : s => coefficientFilterProjectivizationEquiv pi hpi (p.val, q)) =
      (fun p => coefficientFilterProjectivizationEquiv pi hpi (p, q)) '' s := by
    ext U
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  simpa only [hr, hi] using
    closure_range_coefficientFilterProjectivizationEquiv_fixed_target pi hpi (fun p : s => p.val) q

variable {B : Type w} [NonUnitalCStarAlgebra B]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
variable (e : ClosureSpace.FiniteHomeomorph (coefficientFilterClosureSpace pi hpi)
  (coefficientFilterClosureSpace rho hrho))

/-- Finite continuity in both directions gives membership equivalence for the
image of every finite subset. Both maps are those of the same equivalence. -/
theorem coefficientFilterFiniteHomeomorph_mem_closure_image_iff
    (D : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi)) (hD : D.Finite)
    (U : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :
    e.toEquiv U ∈ (coefficientFilterClosureSpace rho hrho).closure (e.toEquiv '' D) ↔
      U ∈ (coefficientFilterClosureSpace pi hpi).closure D := by
  constructor
  · intro hU
    have h := e.finitelyContinuous_invFun (e.toEquiv '' D) (hD.image e.toEquiv)
      ⟨e.toEquiv U, hU, rfl⟩
    change e.toEquiv.symm (e.toEquiv U) ∈
      (coefficientFilterClosureSpace pi hpi).closure
        (e.toEquiv.symm '' (e.toEquiv '' D)) at h
    simpa only [Equiv.symm_apply_apply, Equiv.symm_image_image] using h
  · intro hU
    exact e.finitelyContinuous_toFun D hD ⟨U, hU, rfl⟩

/-- Finite-span incidence for the first coordinate in the direct orientation. -/
theorem mem_span_range_coefficientFilter_projective_first_factor_iff
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      e.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
        coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2))
    {ι : Type i} [Finite ι] (p : ι → ℙ ℂ H) (r : ℙ ℂ H) :
    f r ∈ Projectivization.Subspace.span (Set.range fun j => f (p j)) ↔
      r ∈ Projectivization.Subspace.span (Set.range p) := by
  classical
  let a : ℙ ℂ H := r
  let D : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (p j, a)
  let D' : Set (coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv rho hrho (f (p j), g a)
  have him : e.toEquiv '' D = D' := by
    ext V
    constructor
    · rintro ⟨U, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (he (p j, a)).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨coefficientFilterProjectivizationEquiv pi hpi (p j, a),
        ⟨j, rfl⟩, he (p j, a)⟩
  have hs : coefficientFilterProjectivizationEquiv pi hpi (r, a) ∈
      (coefficientFilterClosureSpace pi hpi).closure D ↔
        r ∈ Projectivization.Subspace.span (Set.range p) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_target_iff
      pi hpi p a (r, a)).trans ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have ht : coefficientFilterProjectivizationEquiv rho hrho (f r, g a) ∈
      (coefficientFilterClosureSpace rho hrho).closure D' ↔
        f r ∈ Projectivization.Subspace.span (Set.range fun j => f (p j)) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_target_iff
      rho hrho (fun j => f (p j)) (g a) (f r, g a)).trans
        ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have hm := coefficientFilterFiniteHomeomorph_mem_closure_image_iff
    pi hpi rho hrho e D (Set.finite_range _) (coefficientFilterProjectivizationEquiv pi hpi (r, a))
  rw [him, he] at hm
  exact ht.symm.trans (hm.trans hs)

/-- Finite-span incidence for the second coordinate in the direct orientation. -/
theorem mem_span_range_coefficientFilter_projective_second_factor_iff
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      e.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
        coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2))
    {ι : Type i} [Finite ι] (p : ι → ℙ ℂ H) (r : ℙ ℂ H) :
    g r ∈ Projectivization.Subspace.span (Set.range fun j => g (p j)) ↔
      r ∈ Projectivization.Subspace.span (Set.range p) := by
  classical
  let a : ℙ ℂ H := r
  let D : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (a, p j)
  let D' : Set (coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv rho hrho (f a, g (p j))
  have him : e.toEquiv '' D = D' := by
    ext V
    constructor
    · rintro ⟨U, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (he (a, p j)).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨coefficientFilterProjectivizationEquiv pi hpi (a, p j),
        ⟨j, rfl⟩, he (a, p j)⟩
  have hs : coefficientFilterProjectivizationEquiv pi hpi (a, r) ∈
      (coefficientFilterClosureSpace pi hpi).closure D ↔
        r ∈ Projectivization.Subspace.span (Set.range p) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_source_iff
      pi hpi a p (a, r)).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have ht : coefficientFilterProjectivizationEquiv rho hrho (f a, g r) ∈
      (coefficientFilterClosureSpace rho hrho).closure D' ↔
        g r ∈ Projectivization.Subspace.span (Set.range fun j => g (p j)) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_source_iff
      rho hrho (f a) (fun j => g (p j)) (f a, g r)).trans
        ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have hm := coefficientFilterFiniteHomeomorph_mem_closure_image_iff
    pi hpi rho hrho e D (Set.finite_range _) (coefficientFilterProjectivizationEquiv pi hpi (a, r))
  rw [him, he] at hm
  exact ht.symm.trans (hm.trans hs)

/-- Finite-span incidence for the first coordinate in the swapped orientation. -/
theorem mem_span_range_coefficientFilter_projective_swapped_first_factor_iff
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      e.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
        coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1))
    {ι : Type i} [Finite ι] (p : ι → ℙ ℂ H) (r : ℙ ℂ H) :
    f r ∈ Projectivization.Subspace.span (Set.range fun j => f (p j)) ↔
      r ∈ Projectivization.Subspace.span (Set.range p) := by
  classical
  let a : ℙ ℂ H := r
  let D : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (p j, a)
  let D' : Set (coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv rho hrho (g a, f (p j))
  have him : e.toEquiv '' D = D' := by
    ext V
    constructor
    · rintro ⟨U, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (he (p j, a)).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨coefficientFilterProjectivizationEquiv pi hpi (p j, a),
        ⟨j, rfl⟩, he (p j, a)⟩
  have hs : coefficientFilterProjectivizationEquiv pi hpi (r, a) ∈
      (coefficientFilterClosureSpace pi hpi).closure D ↔
        r ∈ Projectivization.Subspace.span (Set.range p) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_target_iff
      pi hpi p a (r, a)).trans ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have ht : coefficientFilterProjectivizationEquiv rho hrho (g a, f r) ∈
      (coefficientFilterClosureSpace rho hrho).closure D' ↔
        f r ∈ Projectivization.Subspace.span (Set.range fun j => f (p j)) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_source_iff
      rho hrho (g a) (fun j => f (p j)) (g a, f r)).trans
        ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have hm := coefficientFilterFiniteHomeomorph_mem_closure_image_iff
    pi hpi rho hrho e D (Set.finite_range _) (coefficientFilterProjectivizationEquiv pi hpi (r, a))
  rw [him, he] at hm
  exact ht.symm.trans (hm.trans hs)

/-- Finite-span incidence for the second coordinate in the swapped orientation. -/
theorem mem_span_range_coefficientFilter_projective_swapped_second_factor_iff
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      e.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
        coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1))
    {ι : Type i} [Finite ι] (p : ι → ℙ ℂ H) (r : ℙ ℂ H) :
    g r ∈ Projectivization.Subspace.span (Set.range fun j => g (p j)) ↔
      r ∈ Projectivization.Subspace.span (Set.range p) := by
  classical
  let a : ℙ ℂ H := r
  let D : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv pi hpi (a, p j)
  let D' : Set (coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :=
    Set.range fun j => coefficientFilterProjectivizationEquiv rho hrho (g (p j), f a)
  have him : e.toEquiv '' D = D' := by
    ext V
    constructor
    · rintro ⟨U, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (he (a, p j)).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨coefficientFilterProjectivizationEquiv pi hpi (a, p j),
        ⟨j, rfl⟩, he (a, p j)⟩
  have hs : coefficientFilterProjectivizationEquiv pi hpi (a, r) ∈
      (coefficientFilterClosureSpace pi hpi).closure D ↔
        r ∈ Projectivization.Subspace.span (Set.range p) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_source_iff
      pi hpi a p (a, r)).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have ht : coefficientFilterProjectivizationEquiv rho hrho (g r, f a) ∈
      (coefficientFilterClosureSpace rho hrho).closure D' ↔
        g r ∈ Projectivization.Subspace.span (Set.range fun j => g (p j)) := by
    exact (mem_closure_range_coefficientFilterProjectivizationEquiv_fixed_target_iff
      rho hrho (fun j => g (p j)) (f a) (g r, f a)).trans
        ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have hm := coefficientFilterFiniteHomeomorph_mem_closure_image_iff
    pi hpi rho hrho e D (Set.finite_range _) (coefficientFilterProjectivizationEquiv pi hpi (a, r))
  rw [him, he] at hm
  exact ht.symm.trans (hm.trans hs)

/-- Both actual factor equivalences preserve and reflect every finite projective span. -/
theorem coefficientFilter_projective_factors_preserve_finite_span
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      e.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
        coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)) :
    (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      f p ∈ Projectivization.Subspace.span (f '' s) ↔
        p ∈ Projectivization.Subspace.span s) ∧
    (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      g p ∈ Projectivization.Subspace.span (g '' s) ↔
        p ∈ Projectivization.Subspace.span s) := by
  classical
  have ranges (s : Set (ℙ ℂ H)) (f : (ℙ ℂ H) ≃ (ℙ ℂ K)) :
      Set.range (fun x : s => f x.val) = f '' s := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  constructor
  · intro s hs p
    letI : Fintype s := hs.fintype
    have hr : Set.range (fun x : s => x.val) = s := by ext x; simp
    simpa only [hr, ranges] using
      mem_span_range_coefficientFilter_projective_first_factor_iff
        pi hpi rho hrho e f g he (fun x : s => x.val) p
  · intro s hs p
    letI : Fintype s := hs.fintype
    have hr : Set.range (fun x : s => x.val) = s := by ext x; simp
    simpa only [hr, ranges] using
      mem_span_range_coefficientFilter_projective_second_factor_iff
        pi hpi rho hrho e f g he (fun x : s => x.val) p

/-- Both actual factor equivalences preserve and reflect every finite projective span. -/
theorem coefficientFilter_projective_swapped_factors_preserve_finite_span
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      e.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
        coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)) :
    (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      f p ∈ Projectivization.Subspace.span (f '' s) ↔
        p ∈ Projectivization.Subspace.span s) ∧
    (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      g p ∈ Projectivization.Subspace.span (g '' s) ↔
        p ∈ Projectivization.Subspace.span s) := by
  classical
  have ranges (s : Set (ℙ ℂ H)) (f : (ℙ ℂ H) ≃ (ℙ ℂ K)) :
      Set.range (fun x : s => f x.val) = f '' s := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  constructor
  · intro s hs p
    letI : Fintype s := hs.fintype
    have hr : Set.range (fun x : s => x.val) = s := by ext x; simp
    simpa only [hr, ranges] using
      mem_span_range_coefficientFilter_projective_swapped_first_factor_iff
        pi hpi rho hrho e f g he (fun x : s => x.val) p
  · intro s hs p
    letI : Fintype s := hs.fintype
    have hr : Set.range (fun x : s => x.val) = s := by ext x; simp
    simpa only [hr, ranges] using
      mem_span_range_coefficientFilter_projective_swapped_second_factor_iff
        pi hpi rho hrho e f g he (fun x : s => x.val) p

/-- The same ambient map supplies both factor equivalences and both finite-span
incidence laws. The disjunction records only this component's orientation. -/
theorem exists_projective_equivalences_preserving_finite_span
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    ∃ f g : (ℙ ℂ H) ≃ (ℙ ℂ K),
      (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
        f p ∈ Projectivization.Subspace.span (f '' s) ↔
          p ∈ Projectivization.Subspace.span s) ∧
      (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
        g p ∈ Projectivization.Subspace.span (g '' s) ↔
          p ∈ Projectivization.Subspace.span s) ∧
      ((∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
       (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) := by
  let e' := (coefficientFilterFamilyHomeomorph pi hpi rho hrho h hj hfamily).toFiniteHomeomorph
  rcases exists_projective_equivalences_or_swapped pi hpi rho hrho h hj hfamily with
    ⟨f, g, hfg⟩ | ⟨f, g, hfg⟩
  · have he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        e'.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
          coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2) :=
      fun p => Subtype.ext (hfg p)
    obtain ⟨hf, hg⟩ := coefficientFilter_projective_factors_preserve_finite_span
      pi hpi rho hrho e' f g he
    exact ⟨f, g, hf, hg, Or.inl hfg⟩
  · have he : ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        e'.toEquiv (coefficientFilterProjectivizationEquiv pi hpi p) =
          coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1) :=
      fun p => Subtype.ext (hfg p)
    obtain ⟨hf, hg⟩ := coefficientFilter_projective_swapped_factors_preserve_finite_span
      pi hpi rho hrho e' f g he
    exact ⟨f, g, hf, hg, Or.inr hfg⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace Projectivization

universe u v
variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Finite-span incidence yields an equality of the whole span image. -/
theorem image_span_eq_of_finite_span_iff
    (f : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (hf : ∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      f p ∈ Projectivization.Subspace.span (f '' s) ↔
        p ∈ Projectivization.Subspace.span s)
    (s : Set (ℙ ℂ H)) (hs : s.Finite) :
    f '' (Projectivization.Subspace.span s : Set (ℙ ℂ H)) =
      (Projectivization.Subspace.span (f '' s) : Set (ℙ ℂ K)) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hf s hs p).2 hp
  · intro hq
    refine ⟨f.symm q, (hf s hs (f.symm q)).1 ?_, f.apply_symm_apply q⟩
    rw [Equiv.apply_symm_apply]
    exact hq

/-- The inverse incidence law belongs to this same equivalence. -/
theorem finite_span_iff_symm
    (f : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (hf : ∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      f p ∈ Projectivization.Subspace.span (f '' s) ↔
        p ∈ Projectivization.Subspace.span s) :
    ∀ s : Set (ℙ ℂ K), s.Finite → ∀ p : ℙ ℂ K,
      f.symm p ∈ Projectivization.Subspace.span (f.symm '' s) ↔
        p ∈ Projectivization.Subspace.span s := by
  intro s hs p
  have h := hf (f.symm '' s) (hs.image f.symm) (f.symm p)
  simpa only [Equiv.image_symm_image, Equiv.apply_symm_apply] using h.symm

/-- Exact projective line images, including repeated endpoints. -/
theorem image_line_eq_of_finite_span_iff
    (f : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (hf : ∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      f p ∈ Projectivization.Subspace.span (f '' s) ↔
        p ∈ Projectivization.Subspace.span s)
    (p q : ℙ ℂ H) :
    f '' (Projectivization.Subspace.span {p, q} : Set (ℙ ℂ H)) =
      (Projectivization.Subspace.span {f p, f q} : Set (ℙ ℂ K)) := by
  simpa only [Set.image_pair] using
    image_span_eq_of_finite_span_iff f hf {p, q} ((Set.finite_singleton q).insert p)

/-- Exact inverse line images, with the inverse of the same factor map. -/
theorem symm_image_line_eq_of_finite_span_iff
    (f : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (hf : ∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
      f p ∈ Projectivization.Subspace.span (f '' s) ↔
        p ∈ Projectivization.Subspace.span s)
    (p q : ℙ ℂ K) :
    f.symm '' (Projectivization.Subspace.span {p, q} : Set (ℙ ℂ K)) =
      (Projectivization.Subspace.span {f.symm p, f.symm q} : Set (ℙ ℂ H)) :=
  image_line_eq_of_finite_span_iff f.symm (finite_span_iff_symm f hf) p q

end Projectivization
