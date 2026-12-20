/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2QuaternionPlanes
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2AnalyticBoost
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2ClosureLiftEndpoints
import MathlibAnnex.Topology.ContinuousChoicePair
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Continuous orientation choices on the actual maximal-filter coordinates

The ordinary topology is the native sphere-product topology, identified with
the entire maximal-filter carrier by the existing actual coordinate Equiv.
A continuous permutation fixing every underlying quaternion plane is either
the identity or the simultaneous orientation reversal. The same conclusion
holds when the permutation is specified to fix every projective incidence
star. No continuity of an arbitrary Boolean function is assumed.

This is the continuous-kernel part of the group classification. It does not
by itself supply an analytic action of every projective linear class.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Quaternion LinearAlgebra.Projectivization Manifold ContDiff

namespace Projectivization.BlochSphere

/-- The antipodal operation in the native metric-sphere coordinates. -/
theorem nativeSphereEquiv_antipode (p : BlochSphere) :
    nativeSphereEquiv p.antipode = -nativeSphereEquiv p := by
  apply Subtype.ext
  ext i
  fin_cases i <;> rfl

def nativeOrientationReverse : NativeSpherePair ≃ NativeSpherePair where
  toFun p := (-p.1, -p.2)
  invFun p := (-p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem nativeOrientationReverse_apply (p : NativeSpherePair) :
    nativeOrientationReverse p = (-p.1, -p.2) := rfl

@[simp] theorem nativeOrientationReverse_symm :
    nativeOrientationReverse.symm = nativeOrientationReverse := rfl

theorem nativeOrientationReverse_ne_self (p : NativeSpherePair) :
    nativeOrientationReverse p ≠ p := by
  intro h
  exact (ne_neg_of_mem_unit_sphere ℝ p.1) (congrArg Prod.fst h).symm

theorem contMDiff_nativeOrientationReverse :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω nativeOrientationReverse := by
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h₁ : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace) ω
      (fun p : NativeSpherePair => -p.1.val) :=
    ((contMDiff_coe_sphere (E := AmbientSpace) (n := 2) (m := ω)).comp contMDiff_fst).neg
  have h₂ : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace) ω
      (fun p : NativeSpherePair => -p.2.val) :=
    ((contMDiff_coe_sphere (E := AmbientSpace) (n := 2) (m := ω)).comp contMDiff_snd).neg
  exact (h₁.codRestrict_sphere (n := 2) (fun p => (-p.1).property)).prodMk
    (h₂.codRestrict_sphere (n := 2) (fun p => (-p.2).property))

def nativeOrientationReverseDiffeomorph :
    NativeSpherePair ≃ₘ^ω⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ NativeSpherePair where
  toEquiv := nativeOrientationReverse
  contMDiff_toFun := contMDiff_nativeOrientationReverse
  contMDiff_invFun := contMDiff_nativeOrientationReverse

theorem preconnectedSpace_nativeSpherePair : PreconnectedSpace NativeSpherePair := by
  have hdim : 1 < Module.rank ℝ AmbientSpace := by
    rw [← Module.finrank_eq_rank]
    norm_num [AmbientSpace]
  letI : ConnectedSpace NativeSphere := Subtype.connectedSpace
    (isPathConnected_sphere hdim (0 : AmbientSpace) (r := 1) (by norm_num)).isConnected
  infer_instance

/-- The constant-choice result is on the literal connected S² × S². -/
theorem eq_id_or_nativeOrientationReverse_of_continuous
    (h : NativeSpherePair → NativeSpherePair) (hc : Continuous h)
    (hchoice : ∀ p, h p = p ∨ h p = nativeOrientationReverse p) :
    h = id ∨ h = nativeOrientationReverse := by
  letI : PreconnectedSpace NativeSpherePair := preconnectedSpace_nativeSpherePair
  exact Continuous.eq_or_eq_of_forall_eq_or_eq id nativeOrientationReverse h
    continuous_id contMDiff_nativeOrientationReverse.continuous hc
    (fun p => (nativeOrientationReverse_ne_self p).symm) hchoice

end Projectivization.BlochSphere

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization.BlochSphere

/-- The ordinary sphere-coordinate action of the same whole-carrier map. -/
def nativeSphereFilterEquiv
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) :
    Equiv.Perm NativeSpherePair :=
  (filterNativeSphereEquiv.symm.trans h).trans filterNativeSphereEquiv

@[simp] theorem nativeSphereFilterEquiv_filterNativeSphereEquiv
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    nativeSphereFilterEquiv h (filterNativeSphereEquiv F) = filterNativeSphereEquiv (h F) := by
  simp only [nativeSphereFilterEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem nativeSphereFilterEquiv_injective : Function.Injective nativeSphereFilterEquiv := by
  intro h k he
  apply Equiv.ext
  intro F
  apply filterNativeSphereEquiv.injective
  have hv := congrArg (fun e : Equiv.Perm NativeSpherePair => e (filterNativeSphereEquiv F)) he
  simpa only [nativeSphereFilterEquiv_filterNativeSphereEquiv] using hv

@[simp] theorem nativeSphereFilterEquiv_refl :
    nativeSphereFilterEquiv (Equiv.refl _) = Equiv.refl _ := by
  apply Equiv.ext
  intro p
  exact filterNativeSphereEquiv.apply_symm_apply p

@[simp] theorem nativeSphereFilterEquiv_symm
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) :
    nativeSphereFilterEquiv h.symm = (nativeSphereFilterEquiv h).symm := by
  apply Equiv.ext
  intro p
  rfl

theorem filterNativeSphereEquiv_simultaneousOrthogonal
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterNativeSphereEquiv (coordinateFilterMap 2 simultaneousOrthogonal F) =
      nativeOrientationReverse (filterNativeSphereEquiv F) := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective F
  simp only [coordinateFilterMap_apply, filterNativeSphereEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, blochPairEquiv_simultaneousOrthogonal]
  exact Prod.ext (nativeSphereEquiv_antipode (blochPairEquiv p).1)
    (nativeSphereEquiv_antipode (blochPairEquiv p).2)

@[simp] theorem nativeSphereFilterEquiv_simultaneousOrthogonal :
    nativeSphereFilterEquiv (coordinateFilterMap 2 simultaneousOrthogonal) =
      nativeOrientationReverse := by
  apply Equiv.ext
  intro p
  obtain ⟨F, rfl⟩ := filterNativeSphereEquiv.surjective p
  rw [nativeSphereFilterEquiv_filterNativeSphereEquiv,
    filterNativeSphereEquiv_simultaneousOrthogonal]

/-- A continuous element of the actual plane-fixing kernel is a global sign. -/
theorem eq_refl_or_simultaneousOrthogonal_of_continuous_of_fixes_planes
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (hc : Continuous (nativeSphereFilterEquiv h))
    (hplanes : ∀ F, (filterQuaternionPlaneEquiv (h F)).toSubmodule =
      (filterQuaternionPlaneEquiv F).toSubmodule) :
    h = Equiv.refl _ ∨ h = coordinateFilterMap 2 simultaneousOrthogonal := by
  have hchoice (p : NativeSpherePair) :
      nativeSphereFilterEquiv h p = p ∨
        nativeSphereFilterEquiv h p = nativeOrientationReverse p := by
    obtain ⟨F, rfl⟩ := filterNativeSphereEquiv.surjective p
    have hmem : h F ∈ {G | (filterQuaternionPlaneEquiv G).toSubmodule =
        (filterQuaternionPlaneEquiv F).toSubmodule} := hplanes F
    rw [filterQuaternionPlane_fiber] at hmem
    rcases hmem with hF | hF
    · left
      rw [nativeSphereFilterEquiv_filterNativeSphereEquiv, hF]
    · right
      rw [nativeSphereFilterEquiv_filterNativeSphereEquiv, hF,
        filterNativeSphereEquiv_simultaneousOrthogonal]
  rcases eq_id_or_nativeOrientationReverse_of_continuous _ hc hchoice with he | he
  · left
    apply nativeSphereFilterEquiv_injective
    rw [nativeSphereFilterEquiv_refl]
    exact Equiv.ext (congrFun he)
  · right
    apply nativeSphereFilterEquiv_injective
    rw [nativeSphereFilterEquiv_simultaneousOrthogonal]
    exact Equiv.ext (congrFun he)

/-- Fixing all actual projective stars forces literal equality of each
underlying real plane, including the zero vector in its carrier. -/
theorem fixes_planes_of_fixes_realProjectiveQuaternionStar
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (hstars : ∀ p : ℙ ℝ ℍ, h '' realProjectiveQuaternionStar p =
      realProjectiveQuaternionStar p)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    (filterQuaternionPlaneEquiv (h F)).toSubmodule =
      (filterQuaternionPlaneEquiv F).toSubmodule := by
  ext q
  by_cases hq : q = 0
  · subst q
    simp only [Submodule.zero_mem, iff_self]
  · have hs := hstars (Projectivization.mk ℝ q hq)
    rw [realProjectiveQuaternionStar_mk] at hs
    change h F ∈ quaternionStar q ↔ F ∈ quaternionStar q
    constructor
    · intro hm
      have hm' : h F ∈ h '' quaternionStar q := hs.symm ▸ hm
      obtain ⟨G, hG, hGF⟩ := hm'
      exact h.injective hGF ▸ hG
    · intro hm
      rw [← hs]
      exact ⟨F, hm, rfl⟩

/-- The continuous kernel has only the two global choices. The kernel
condition is stated by actual star images, not by an unproved classification. -/
theorem eq_refl_or_simultaneousOrthogonal_of_continuous_of_fixes_stars
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (hc : Continuous (nativeSphereFilterEquiv h))
    (hstars : ∀ p : ℙ ℝ ℍ, h '' realProjectiveQuaternionStar p =
      realProjectiveQuaternionStar p) :
    h = Equiv.refl _ ∨ h = coordinateFilterMap 2 simultaneousOrthogonal :=
  eq_refl_or_simultaneousOrthogonal_of_continuous_of_fixes_planes h hc
    (fixes_planes_of_fixes_realProjectiveQuaternionStar h hstars)

/-- Every independent Boolean swap belongs to the actual plane-fixing kernel. -/
theorem booleanOrbitFilterSwap_fixes_planes (ε : OrthogonalPairOrbit → Bool)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    (filterQuaternionPlaneEquiv (booleanOrbitFilterSwap ε F)).toSubmodule =
      (filterQuaternionPlaneEquiv F).toSubmodule := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective F
  change (filterQuaternionPlaneEquiv
    (coordinateFilterMap 2 (booleanOrbitSwap ε) (coordinateEquiv 2 p))).toSubmodule = _
  rw [coordinateFilterMap_apply]
  by_cases hp : ε (orthogonalPairOrbit p) = true
  · have hs : booleanOrbitSwap ε p = simultaneousOrthogonal p := by
      simp [booleanOrbitSwap, independentOrbitSwap, hp]
    rw [hs, filterQuaternionPlaneEquiv_simultaneousOrthogonal]
    exact Quaternion.OrientedTwoPlane.toSubmodule_reverse _
  · have hs : booleanOrbitSwap ε p = p := by
      simp [booleanOrbitSwap, independentOrbitSwap, hp]
    rw [hs]

theorem booleanOrbitFilterSwap_eq_refl_or_simultaneousOrthogonal_of_continuous
    (ε : OrthogonalPairOrbit → Bool)
    (hc : Continuous (nativeSphereFilterEquiv (booleanOrbitFilterSwap ε))) :
    booleanOrbitFilterSwap ε = Equiv.refl _ ∨
      booleanOrbitFilterSwap ε = coordinateFilterMap 2 simultaneousOrthogonal :=
  eq_refl_or_simultaneousOrthogonal_of_continuous_of_fixes_planes _ hc
    (booleanOrbitFilterSwap_fixes_planes ε)

/-- The two actual choices are analytic in the ordinary native manifold. -/
theorem contMDiff_nativeSphereFilterEquiv_of_eq_refl_or_simultaneousOrthogonal
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (hh : h = Equiv.refl _ ∨ h = coordinateFilterMap 2 simultaneousOrthogonal) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv h) ∧
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv h.symm) := by
  rcases hh with rfl | rfl
  · simp only [Equiv.refl_symm, nativeSphereFilterEquiv_refl]
    exact ⟨contMDiff_id, contMDiff_id⟩
  · rw [nativeSphereFilterEquiv_symm, nativeSphereFilterEquiv_simultaneousOrthogonal,
      nativeOrientationReverse_symm]
    exact ⟨contMDiff_nativeOrientationReverse, contMDiff_nativeOrientationReverse⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
