/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochAffineCharts

/-!
# The two usual CP1 charts and analytic boost coordinate changes

Both affine charts are explicit charts on the existing native sphere. Their
inverse values are precisely the Bloch images of `[1:z]` and `[z:1]`.
The four product patches cover the whole carrier. For every choice of source
and target product patches the coordinate expression of the same boost is
real analytic on its actual chart domain, and likewise for its inverse.

This describes analyticity in the usual two affine projective charts without
introducing an unrelated manifold structure on the algebraic ray quotient.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace Projectivization.BlochSphere

def exchangeAxesEquiv : BlochSphere ≃ BlochSphere where
  toFun := exchangeAxes
  invFun := exchangeAxes
  left_inv := exchangeAxes_exchangeAxes
  right_inv := exchangeAxes_exchangeAxes

def exchangeLinear : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace where
  toLinearEquiv :=
    { toFun x := !₂[x 0, -x 1, -x 2]
      invFun x := !₂[x 0, -x 1, -x 2]
      left_inv x := by ext i; fin_cases i <;> simp
      right_inv x := by ext i; fin_cases i <;> simp
      map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
      map_smul' c x := by ext i; fin_cases i <;> simp }
  norm_map' x := by
    have h : ‖(!₂[x 0, -x 1, -x 2] : AmbientSpace)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [norm_sq_eq_coordinates]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def nativeExchangeEquiv : NativeSphere ≃ NativeSphere :=
  (nativeSphereEquiv.symm.trans exchangeAxesEquiv).trans nativeSphereEquiv

theorem nativeExchangeEquiv_val (p : NativeSphere) :
    (nativeExchangeEquiv p).val = exchangeLinear p.val := by
  obtain ⟨q, rfl⟩ := nativeSphereEquiv.surjective p
  simp only [nativeExchangeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    nativeSphereEquiv_val]
  ext i
  fin_cases i <;> rfl

theorem nativeExchangeEquiv_involutive : Function.Involutive nativeExchangeEquiv := by
  intro p
  simp only [nativeExchangeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    exchangeAxesEquiv, exchangeAxes_exchangeAxes, Equiv.apply_symm_apply]
  change nativeSphereEquiv (exchangeAxes (exchangeAxes (nativeSphereEquiv.symm p))) = p
  rw [exchangeAxes_exchangeAxes, Equiv.apply_symm_apply]

theorem contMDiff_nativeExchangeEquiv : ContMDiff (𝓡 2) (𝓡 2) ω nativeExchangeEquiv := by
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace) ω
      (fun p : NativeSphere => (nativeExchangeEquiv p).val) := by
    simpa only [Function.comp_def, nativeExchangeEquiv_val] using
      exchangeLinear.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := AmbientSpace) (n := 2))
  exact h.codRestrict_sphere (fun p => (nativeExchangeEquiv p).property)

def nativeExchangeDiffeomorph : NativeSphere ≃ₘ^ω⟮𝓡 2, 𝓡 2⟯ NativeSphere where
  toEquiv := nativeExchangeEquiv
  contMDiff_toFun := contMDiff_nativeExchangeEquiv
  contMDiff_invFun := by
    convert contMDiff_nativeExchangeEquiv using 1
    funext p
    rfl

/-- North and south affine charts on the actual native sphere. -/
def nativeProjectiveChart (south : Bool) : OpenPartialHomeomorph NativeSphere ℂ :=
  if south then nativeExchangeDiffeomorph.toHomeomorph.toOpenPartialHomeomorph.trans nativeAffineChart
  else nativeAffineChart

@[simp]
theorem nativeProjectiveChart_false_symm (z : ℂ) :
    (nativeProjectiveChart false).symm z = nativeSphereEquiv (bloch (affineRay z)) := rfl

@[simp]
theorem nativeProjectiveChart_true_symm (z : ℂ) :
    (nativeProjectiveChart true).symm z = nativeSphereEquiv (bloch (coaffineRay z)) := by
  change nativeExchangeEquiv (nativeSphereEquiv (bloch (affineRay z))) = _
  simp only [nativeExchangeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    exchangeAxesEquiv]
  rw [bloch_coaffineRay]
  rfl

@[simp]
theorem nativeProjectiveChart_target (south : Bool) :
    (nativeProjectiveChart south).target = Set.univ := by
  cases south <;> simp [nativeProjectiveChart, nativeAffineChart]

theorem nativeProjectiveChart_source (south : Bool) (p : NativeSphere) :
    p ∈ (nativeProjectiveChart south).source ↔
      if south then p.val 2 ≠ 1 else p.val 2 ≠ -1 := by
  cases south
  · rfl
  · change (p ∈ Set.univ ∧ (nativeExchangeEquiv p).val 2 ≠ -1) ↔ p.val 2 ≠ 1
    rw [nativeExchangeEquiv_val]
    simp only [Set.mem_univ, true_and, exchangeLinear]
    change -p.val 2 ≠ -1 ↔ p.val 2 ≠ 1
    constructor <;> intro h h' <;> apply h <;> linarith

/-- These are genuinely the two covering affine patches, including both poles. -/
theorem exists_mem_nativeProjectiveChart_source (p : NativeSphere) :
    ∃ south : Bool, p ∈ (nativeProjectiveChart south).source := by
  by_cases hp : p.val 2 = -1
  · exact ⟨true, (nativeProjectiveChart_source true p).mpr (by norm_num [hp])⟩
  · exact ⟨false, hp⟩

theorem contMDiff_nativeProjectiveChart_symm (south : Bool) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ω (nativeProjectiveChart south).symm := by
  cases south
  · exact contMDiff_nativeAffineSphere
  · exact nativeExchangeDiffeomorph.contMDiff_invFun.comp contMDiff_nativeAffineSphere

theorem contMDiffAt_nativeProjectiveChart (south : Bool) (p : NativeSphere)
    (hp : p ∈ (nativeProjectiveChart south).source) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ω (nativeProjectiveChart south) p := by
  cases south
  · exact contMDiffAt_nativeAffineCoordinate p hp
  · have hq : nativeExchangeEquiv p ∈ nativeAffineChart.source := hp.2
    exact (contMDiffAt_nativeAffineCoordinate (nativeExchangeEquiv p) hq).comp p
      (contMDiff_nativeExchangeEquiv p)

def nativeProductChartInverse (sourceCharts : Bool × Bool) (z : ℂ × ℂ) : NativeSpherePair :=
  ((nativeProjectiveChart sourceCharts.1).symm z.1,
   (nativeProjectiveChart sourceCharts.2).symm z.2)

theorem contMDiff_nativeProductChartInverse (sourceCharts : Bool × Bool) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ω (nativeProductChartInverse sourceCharts) :=
  ((contMDiff_nativeProjectiveChart_symm sourceCharts.1).comp
    contDiff_fst.contMDiff).prodMk
    ((contMDiff_nativeProjectiveChart_symm sourceCharts.2).comp contDiff_snd.contMDiff)

/-- The actual domain of a source-to-target chart expression. -/
def boostChartDomain (t : ℝ) (sourceCharts targetCharts : Bool × Bool) : Set (ℂ × ℂ) :=
  {z | (nativeBoostEquiv t (nativeProductChartInverse sourceCharts z)).1 ∈
      (nativeProjectiveChart targetCharts.1).source ∧
    (nativeBoostEquiv t (nativeProductChartInverse sourceCharts z)).2 ∈
      (nativeProjectiveChart targetCharts.2).source}

def boostChartExpression (t : ℝ) (sourceCharts targetCharts : Bool × Bool)
    (z : ℂ × ℂ) : ℂ × ℂ :=
  ((nativeProjectiveChart targetCharts.1)
      (nativeBoostEquiv t (nativeProductChartInverse sourceCharts z)).1,
   (nativeProjectiveChart targetCharts.2)
      (nativeBoostEquiv t (nativeProductChartInverse sourceCharts z)).2)

/-- Every expression in the four usual product charts is real analytic on
its entire actual chart domain. Both nonzero poles and chart overlaps remain. -/
theorem contDiffOn_boostChartExpression (t : ℝ) (sourceCharts targetCharts : Bool × Bool) :
    ContDiffOn ℝ ω (boostChartExpression t sourceCharts targetCharts)
      (boostChartDomain t sourceCharts targetCharts) := by
  have hmiddle := (contMDiff_nativeBoostEquiv_fixed t).comp
    (contMDiff_nativeProductChartInverse sourceCharts)
  intro z hz
  have hfirst := (contMDiffAt_nativeProjectiveChart targetCharts.1
    (nativeBoostEquiv t (nativeProductChartInverse sourceCharts z)).1 hz.1).comp z
      (hmiddle z).fst
  have hsecond := (contMDiffAt_nativeProjectiveChart targetCharts.2
    (nativeBoostEquiv t (nativeProductChartInverse sourceCharts z)).2 hz.2).comp z
      (hmiddle z).snd
  exact (hfirst.prodMk_space hsecond).contDiffAt.contDiffWithinAt

theorem isOpen_boostChartDomain (t : ℝ) (sourceCharts targetCharts : Bool × Bool) :
    IsOpen (boostChartDomain t sourceCharts targetCharts) := by
  have hm := ((contMDiff_nativeBoostEquiv_fixed t).comp
    (contMDiff_nativeProductChartInverse sourceCharts)).continuous
  exact ((nativeProjectiveChart targetCharts.1).open_source.preimage hm.fst).inter
    ((nativeProjectiveChart targetCharts.2).open_source.preimage hm.snd)

/-- The same calculation applies to the actual inverse, with the negative
parameter rather than an independently supplied analytic inverse. -/
theorem contDiffOn_inverseBoostChartExpression (t : ℝ)
    (sourceCharts targetCharts : Bool × Bool) :
    ContDiffOn ℝ ω (boostChartExpression (-t) sourceCharts targetCharts)
      (boostChartDomain (-t) sourceCharts targetCharts) :=
  contDiffOn_boostChartExpression (-t) sourceCharts targetCharts

end Projectivization.BlochSphere
