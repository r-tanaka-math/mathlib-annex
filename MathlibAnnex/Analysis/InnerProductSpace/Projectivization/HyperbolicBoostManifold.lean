/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoostAnalytic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The boost as an intrinsic analytic diffeomorphism of two spheres

This file uses Mathlib's existing stereographic analytic manifold on the
actual metric sphere. The ambient analytic formula is composed with the
analytic sphere inclusion and then codomain-restricted using the native
`ContMDiff.codRestrict_sphere` theorem. Both inverse maps have the same
negative-parameter formula; analyticity is joint in the parameter and point.

No projective topology is installed by declaration in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Manifold ContDiff

namespace Projectivization.BlochSphere

abbrev NativeSphere := Metric.sphere (0 : AmbientSpace) 1
abbrev NativeSpherePair := NativeSphere × NativeSphere

/-- Coordinate Bloch points and the actual native metric sphere. -/
def nativeSphereEquiv : BlochSphere ≃ NativeSphere where
  toFun p := ⟨p.toEuclidean, mem_sphere_zero_iff_norm.mpr
    (unitSphereEquiv p).property⟩
  invFun p := unitSphereEquiv.symm ⟨p.val,
    mem_sphere_zero_iff_norm.mp p.property⟩
  left_inv p := unitSphereEquiv.symm_apply_apply p
  right_inv p := by
    apply Subtype.ext
    have he := congrArg Subtype.val (unitSphereEquiv.apply_symm_apply
      ⟨p.val, mem_sphere_zero_iff_norm.mp p.property⟩)
    exact he

@[simp]
theorem nativeSphereEquiv_val (p : BlochSphere) :
    (nativeSphereEquiv p).val = p.toEuclidean := rfl

@[simp]
theorem toEuclidean_nativeSphereEquiv_symm (p : NativeSphere) :
    (nativeSphereEquiv.symm p).toEuclidean = p.val := by
  exact congrArg Subtype.val (nativeSphereEquiv.apply_symm_apply p)

def nativePairEquiv : (BlochSphere × BlochSphere) ≃ NativeSpherePair :=
  nativeSphereEquiv.prodCongr nativeSphereEquiv

def nativePairEmbedding (p : NativeSpherePair) : AmbientSpace × AmbientSpace :=
  (p.1.val, p.2.val)

@[simp]
theorem nativePairEmbedding_nativePairEquiv (p : BlochSphere × BlochSphere) :
    nativePairEmbedding (nativePairEquiv p) = (pairSphereEquiv p).toVector := rfl

@[simp]
theorem pairSphereEquiv_nativePairEquiv_symm (p : NativeSpherePair) :
    (pairSphereEquiv (nativePairEquiv.symm p)).toVector = nativePairEmbedding p := by
  exact Prod.ext (toEuclidean_nativeSphereEquiv_symm p.1)
    (toEuclidean_nativeSphereEquiv_symm p.2)

/-- The previously constructed boost, on the native sphere manifold. -/
def nativeBoostEquiv (t : ℝ) : NativeSpherePair ≃ NativeSpherePair :=
  (nativePairEquiv.symm.trans (boostEquiv t)).trans nativePairEquiv

theorem nativeBoostEquiv_nativePairEquiv (t : ℝ) (p : BlochSphere × BlochSphere) :
    nativeBoostEquiv t (nativePairEquiv p) = nativePairEquiv (boostEquiv t p) := by
  simp only [nativeBoostEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

@[simp]
theorem nativeBoostEquiv_symm_apply (t : ℝ) (p : NativeSpherePair) :
    (nativeBoostEquiv t).symm p = nativeBoostEquiv (-t) p := by
  simp only [nativeBoostEquiv, Equiv.symm_trans, Equiv.trans_apply,
    Equiv.symm_symm, boostEquiv_symm_apply]

theorem nativeBoostEquiv_add (t u : ℝ) (p : NativeSpherePair) :
    nativeBoostEquiv t (nativeBoostEquiv u p) = nativeBoostEquiv (t + u) p := by
  simp only [nativeBoostEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, boostEquiv_add]

theorem nativePairEmbedding_nativeBoostEquiv (t : ℝ) (p : NativeSpherePair) :
    nativePairEmbedding (nativeBoostEquiv t p) =
      normalizedBoostVector (t, nativePairEmbedding p) := by
  change nativePairEmbedding (nativePairEquiv (boostEquiv t (nativePairEquiv.symm p))) = _
  rw [nativePairEmbedding_nativePairEquiv, boostEquiv_eq_analytic_extension,
    pairSphereEquiv_nativePairEquiv_symm]

theorem contMDiff_nativePairEmbedding :
    ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace × AmbientSpace) ω
      nativePairEmbedding := by
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((contMDiff_coe_sphere (E := AmbientSpace) (n := 2)).comp contMDiff_fst).prodMk_space
    ((contMDiff_coe_sphere (E := AmbientSpace) (n := 2)).comp contMDiff_snd)

/-- Joint analyticity into the ambient Euclidean product, with the actual
positive denominator on every sphere pair. -/
theorem contMDiff_nativeBoostEmbedding :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2)))
      𝓘(ℝ, AmbientSpace × AmbientSpace) ω
      (fun z : ℝ × NativeSpherePair => nativePairEmbedding (nativeBoostEquiv z.1 z.2)) := by
  have hinc : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2)))
      𝓘(ℝ, ℝ × (AmbientSpace × AmbientSpace)) ω
      (fun z : ℝ × NativeSpherePair => (z.1, nativePairEmbedding z.2)) :=
    contMDiff_fst.prodMk_space (contMDiff_nativePairEmbedding.comp contMDiff_snd)
  intro z
  have ha := analyticAt_normalizedBoostVector_sphere z.1 (nativePairEquiv.symm z.2)
  rw [pairSphereEquiv_nativePairEquiv_symm] at ha
  have hc := ha.contDiffAt.comp_contMDiffAt
    (f := fun z : ℝ × NativeSpherePair => (z.1, nativePairEmbedding z.2)) (x := z) (hinc z)
  simpa only [Function.comp_def, nativePairEmbedding_nativeBoostEquiv] using hc

/-- Joint intrinsic analyticity into the native analytic product manifold. -/
theorem contMDiff_nativeBoostEquiv :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod (𝓡 2)) ω
      (fun z : ℝ × NativeSpherePair => nativeBoostEquiv z.1 z.2) := by
  have hfirst : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ, AmbientSpace) ω
      (fun z : ℝ × NativeSpherePair => (nativeBoostEquiv z.1 z.2).1.val) :=
    contDiff_fst.contMDiff.comp contMDiff_nativeBoostEmbedding
  have hsecond : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ, AmbientSpace) ω
      (fun z : ℝ × NativeSpherePair => (nativeBoostEquiv z.1 z.2).2.val) :=
    contDiff_snd.contMDiff.comp contMDiff_nativeBoostEmbedding
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (hfirst.codRestrict_sphere (n := 2) (fun z => (nativeBoostEquiv z.1 z.2).1.property)).prodMk
    (hsecond.codRestrict_sphere (n := 2) (fun z => (nativeBoostEquiv z.1 z.2).2.property))

theorem contMDiff_nativeBoostEquiv_fixed (t : ℝ) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeBoostEquiv t) :=
  contMDiff_nativeBoostEquiv.comp (f := fun p : NativeSpherePair => (t, p))
    ((contMDiff_const (c := t)).prodMk contMDiff_id)

/-- An actual analytic diffeomorphism, with the exact existing Equiv. -/
def nativeBoostDiffeomorph (t : ℝ) :
    NativeSpherePair ≃ₘ^ω⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ NativeSpherePair where
  toEquiv := nativeBoostEquiv t
  contMDiff_toFun := contMDiff_nativeBoostEquiv_fixed t
  contMDiff_invFun := by
    change ContMDiff _ _ _ (fun p => (nativeBoostEquiv t).symm p)
    simpa only [nativeBoostEquiv_symm_apply] using! contMDiff_nativeBoostEquiv_fixed (-t)

@[simp]
theorem nativeBoostDiffeomorph_apply (t : ℝ) (p : NativeSpherePair) :
    nativeBoostDiffeomorph t p = nativeBoostEquiv t p := rfl

@[simp]
theorem nativeBoostDiffeomorph_symm_apply (t : ℝ) (p : NativeSpherePair) :
    (nativeBoostDiffeomorph t).symm p = nativeBoostDiffeomorph (-t) p :=
  nativeBoostEquiv_symm_apply t p

end Projectivization.BlochSphere
