/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochOrientation
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoostManifold

/-!
# Affine projective coordinates and native analytic sphere charts

The actual ray `[1:z]` has its usual stereographic Bloch formula. Its inverse
is `(x + I y)/(1 + z)` away from the south pole. The opposite chart is obtained
by exchanging the two spinor coordinates. Their sources cover every ray.
The north chart is also bundled as an open partial homeomorphism on the native
metric sphere, with analytic forward and inverse maps. No missing topology on
Mathlib's algebraic projectivization is concealed by a new typeclass instance.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace Projectivization

/-- The usual affine ray `[1:z]`. -/
def affineRay (z : ℂ) : ℙ ℂ ComplexPlane2 :=
  mk ℂ !₂[1, z] (by
    intro h
    have h0 := congrArg (fun v : ComplexPlane2 => v 0) h
    norm_num at h0)

/-- The second affine chart uses the ray `[z:1]`. -/
def coaffineRay (z : ℂ) : ℙ ℂ ComplexPlane2 :=
  mk ℂ !₂[z, 1] (by
    intro h
    have h1 := congrArg (fun v : ComplexPlane2 => v 1) h
    norm_num at h1)

theorem affineRay_injective : Function.Injective affineRay := by
  intro z w h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h0 := congrArg (fun v : ComplexPlane2 => v 0) hc
  have hc1 : c = 1 := by simpa [PiLp.smul_apply, smul_eq_mul] using h0
  have h1 := congrArg (fun v : ComplexPlane2 => v 1) hc
  simpa only [hc1, one_smul] using! h1.symm

theorem bloch_affineRay_coordinates (z : ℂ) :
    (bloch (affineRay z)).x = 2 * z.re / (1 + z.re ^ 2 + z.im ^ 2) ∧
    (bloch (affineRay z)).y = 2 * z.im / (1 + z.re ^ 2 + z.im ^ 2) ∧
    (bloch (affineRay z)).z = (1 - z.re ^ 2 - z.im ^ 2) / (1 + z.re ^ 2 + z.im ^ 2) := by
  have hn : ‖(!₂[1, z] : ComplexPlane2)‖ ^ 2 = 1 + z.re ^ 2 + z.im ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have h := bloch_mk_coordinates (!₂[1, z] : ComplexPlane2) (by
    intro h
    have h0 := congrArg (fun v : ComplexPlane2 => v 0) h
    norm_num at h0)
  simpa [affineRay, hn] using h

theorem bloch_affineRay_ne_south (z : ℂ) : (bloch (affineRay z)).z ≠ -1 := by
  rw [(bloch_affineRay_coordinates z).2.2]
  have hd : 0 < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
  intro h
  have hh := (div_eq_iff hd.ne').mp h
  nlinarith

namespace BlochSphere

/-- The usual complex affine coordinate, with a total value at the omitted pole. -/
def affineCoordinate (p : BlochSphere) : ℂ := (1 + p.z)⁻¹ • (⟨p.x, p.y⟩ : ℂ)

theorem affineRay_affineCoordinate (p : BlochSphere) (hp : p.z ≠ -1) :
    affineRay (affineCoordinate p) = rayOfBloch p := by
  have hd : 1 + p.z ≠ 0 := by intro h; apply hp; linarith
  have hdC : ((1 + p.z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [rayOfBloch_eq_mk_of_z_ne_neg_one p hp]
  simp only [affineRay]
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨((1 + p.z)⁻¹ : ℂ), ?_⟩
  ext i
  fin_cases i
  · push_cast at hdC
    simp [PiLp.smul_apply, smul_eq_mul, hdC]
  · simp [PiLp.smul_apply, smul_eq_mul, affineCoordinate, Complex.real_smul]

@[simp]
theorem affineCoordinate_bloch_affineRay (z : ℂ) :
    affineCoordinate (bloch (affineRay z)) = z := by
  apply affineRay_injective
  rw [affineRay_affineCoordinate _ (bloch_affineRay_ne_south z), rayOfBloch_bloch]

theorem bloch_affineRay_affineCoordinate (p : BlochSphere) (hp : p.z ≠ -1) :
    bloch (affineRay (affineCoordinate p)) = p := by
  rw [affineRay_affineCoordinate p hp, bloch_rayOfBloch]

/-- Exchange of spinor coordinates, expressed on the actual Bloch sphere. -/
def exchangeAxes (p : BlochSphere) : BlochSphere :=
  ⟨p.x, -p.y, -p.z, by simpa only [neg_sq] using p.sq_norm⟩

@[simp]
theorem exchangeAxes_exchangeAxes (p : BlochSphere) : exchangeAxes (exchangeAxes p) = p := by
  ext <;> simp [exchangeAxes]

theorem bloch_coaffineRay (z : ℂ) : bloch (coaffineRay z) = exchangeAxes (bloch (affineRay z)) := by
  have hn : ‖(!₂[z, 1] : ComplexPlane2)‖ ^ 2 = 1 + z.re ^ 2 + z.im ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have h := bloch_mk_coordinates (!₂[z, 1] : ComplexPlane2) (by
    intro h
    have h1 := congrArg (fun v : ComplexPlane2 => v 1) h
    norm_num at h1)
  obtain ⟨hx, hy, hz⟩ := bloch_affineRay_coordinates z
  ext
  · simpa [coaffineRay, exchangeAxes, hn, hx] using h.1
  · simp only [exchangeAxes]
    rw [show (bloch (coaffineRay z)).y = _ from h.2.1, hy, hn]
    simp [neg_div]
  · simp only [exchangeAxes]
    rw [show (bloch (coaffineRay z)).z = _ from h.2.2, hz, hn]
    simp
    ring

def coaffineCoordinate (p : BlochSphere) : ℂ := affineCoordinate (exchangeAxes p)

@[simp]
theorem coaffineCoordinate_bloch_coaffineRay (z : ℂ) :
    coaffineCoordinate (bloch (coaffineRay z)) = z := by
  rw [coaffineCoordinate, bloch_coaffineRay, exchangeAxes_exchangeAxes,
    affineCoordinate_bloch_affineRay]

theorem bloch_coaffineRay_coaffineCoordinate (p : BlochSphere) (hp : p.z ≠ 1) :
    bloch (coaffineRay (coaffineCoordinate p)) = p := by
  rw [bloch_coaffineRay, coaffineCoordinate,
    bloch_affineRay_affineCoordinate (exchangeAxes p) (by
      intro h
      apply hp
      change -p.z = -1 at h
      linarith), exchangeAxes_exchangeAxes]

theorem affine_sources_cover (p : BlochSphere) : p.z ≠ -1 ∨ p.z ≠ 1 := by
  by_cases hp : p.z = -1
  · exact Or.inr (by rw [hp]; norm_num)
  · exact Or.inl hp

def affinePartialEquiv : PartialEquiv BlochSphere ℂ where
  toFun := affineCoordinate
  invFun z := bloch (affineRay z)
  source := {p | p.z ≠ -1}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := bloch_affineRay_ne_south z
  left_inv' p hp := bloch_affineRay_affineCoordinate p hp
  right_inv' z _ := affineCoordinate_bloch_affineRay z

/-- Ambient rational form of the inverse affine chart. -/
def affineBlochVector (z : ℂ) : AmbientSpace :=
  (2 * z.re / (1 + z.re ^ 2 + z.im ^ 2)) • (axis 0).toEuclidean +
  (2 * z.im / (1 + z.re ^ 2 + z.im ^ 2)) • (axis 1).toEuclidean +
  ((1 - z.re ^ 2 - z.im ^ 2) / (1 + z.re ^ 2 + z.im ^ 2)) • (axis 2).toEuclidean

theorem toEuclidean_bloch_affineRay (z : ℂ) :
    (bloch (affineRay z)).toEuclidean = affineBlochVector z := by
  obtain ⟨hx, hy, hz⟩ := bloch_affineRay_coordinates z
  ext i
  fin_cases i <;> simp [toEuclidean, affineBlochVector, axis, hx, hy, hz]

theorem contDiff_affineBlochVector : ContDiff ℝ ω affineBlochVector := by
  have hr : ContDiff ℝ ω Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ω Complex.im := Complex.imCLM.contDiff
  have hd : ContDiff ℝ ω (fun z : ℂ => 1 + z.re ^ 2 + z.im ^ 2) :=
    (contDiff_const.add (hr.pow 2)).add (hi.pow 2)
  have hdn (z : ℂ) : 1 + z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  have hx := (((contDiff_const (c := (2 : ℝ))).mul hr).div hd hdn).smul_const (axis 0).toEuclidean
  have hy := (((contDiff_const (c := (2 : ℝ))).mul hi).div hd hdn).smul_const (axis 1).toEuclidean
  have hz := ((((contDiff_const (c := (1 : ℝ))).sub (hr.pow 2)).sub (hi.pow 2)).div hd hdn).smul_const
    (axis 2).toEuclidean
  exact (hx.add hy).add hz

def nativeAffineSphere (z : ℂ) : NativeSphere := nativeSphereEquiv (bloch (affineRay z))

theorem contMDiff_nativeAffineSphere :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ω nativeAffineSphere := by
  have h : ContDiff ℝ ω (fun z : ℂ => (nativeAffineSphere z).val) := by
    simpa only [nativeAffineSphere, nativeSphereEquiv_val, toEuclidean_bloch_affineRay] using
      contDiff_affineBlochVector
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact h.contMDiff.codRestrict_sphere (fun z => (nativeAffineSphere z).property)

/-- Ambient forward affine coordinate, used only off its polar hyperplane. -/
def affineCoordinateVector (v : AmbientSpace) : ℂ := (1 + v 2)⁻¹ • (⟨v 0, v 1⟩ : ℂ)

theorem contDiffAt_affineCoordinateVector (v : AmbientSpace) (hv : 1 + v 2 ≠ 0) :
    ContDiffAt ℝ ω affineCoordinateVector v := by
  have hc (i : Fin 3) : ContDiff ℝ ω (fun x : AmbientSpace => x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
  have hxy : ContDiff ℝ ω (fun x : AmbientSpace => (⟨x 0, x 1⟩ : ℂ)) := by
    have h := (Complex.ofRealCLM.contDiff.comp (hc 0)).add
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp (hc 1)))
    convert h using 1
    funext x
    apply Complex.ext <;> simp
  exact ((contDiff_const.add (hc 2)).contDiffAt.inv hv).smul hxy.contDiffAt

def nativeAffineCoordinate (p : NativeSphere) : ℂ := affineCoordinateVector p.val

theorem nativeAffineCoordinate_nativeSphereEquiv (p : BlochSphere) :
    nativeAffineCoordinate (nativeSphereEquiv p) = affineCoordinate p := rfl

theorem contMDiffAt_nativeAffineCoordinate (p : NativeSphere) (hp : p.val 2 ≠ -1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ω nativeAffineCoordinate p := by
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contDiffAt_affineCoordinateVector p.val (by
    intro h
    apply hp
    linarith)).comp_contMDiffAt (contMDiff_coe_sphere (E := AmbientSpace) (n := 2) p)

/-- The usual complex affine chart, bundled on the existing native sphere. -/
def nativeAffineChart : OpenPartialHomeomorph NativeSphere ℂ where
  toFun := nativeAffineCoordinate
  invFun := nativeAffineSphere
  source := {p | p.val 2 ≠ -1}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := bloch_affineRay_ne_south z
  left_inv' p hp := by
    obtain ⟨q, rfl⟩ := nativeSphereEquiv.surjective p
    change nativeSphereEquiv (bloch (affineRay (affineCoordinate q))) = nativeSphereEquiv q
    rw [bloch_affineRay_affineCoordinate q hp]
  right_inv' z _ := affineCoordinate_bloch_affineRay z
  open_source := by
    have hc : Continuous (fun p : NativeSphere => p.val 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).continuous.comp continuous_subtype_val
    exact (isClosed_singleton.preimage hc).isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := fun p hp =>
    (contMDiffAt_nativeAffineCoordinate p hp).continuousAt.continuousWithinAt
  continuousOn_invFun := contMDiff_nativeAffineSphere.continuous.continuousOn

end BlochSphere

/-- Actual projective partial chart, rather than a chart on an abstract model. -/
def complexPlaneAffineChart : PartialEquiv (ℙ ℂ ComplexPlane2) ℂ :=
  blochEquiv.toPartialEquiv.trans BlochSphere.affinePartialEquiv

@[simp]
theorem complexPlaneAffineChart_affineRay (z : ℂ) : complexPlaneAffineChart (affineRay z) = z :=
  BlochSphere.affineCoordinate_bloch_affineRay z

/-- The two usual coordinate patches cover the actual algebraic CP1 carrier. -/
theorem complexPlane_affine_chart_cover (p : ℙ ℂ ComplexPlane2) :
    (∃ z : ℂ, affineRay z = p) ∨ (∃ z : ℂ, coaffineRay z = p) := by
  rcases BlochSphere.affine_sources_cover (bloch p) with hp | hp
  · refine Or.inl ⟨BlochSphere.affineCoordinate (bloch p), ?_⟩
    rw [BlochSphere.affineRay_affineCoordinate _ hp, rayOfBloch_bloch]
  · refine Or.inr ⟨BlochSphere.coaffineCoordinate (bloch p), ?_⟩
    apply bloch_injective
    exact BlochSphere.bloch_coaffineRay_coaffineCoordinate _ hp

end Projectivization
