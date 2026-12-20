/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NaturalSemidirect
import Mathlib.Algebra.Group.Prod

/-!
# The continuous actual M₂ raw-meet automorphism group

Continuity is on the literal native sphere product. It is assumed only for
the forward map. The natural projective section is analytic in both
directions, so removing the projective part leaves a continuous choice of
the two orientations. Connectedness makes this choice global. Consequently
the same original permutation and its actual inverse are analytic, and the
continuous subgroup is exactly the direct product of the global sign group
and the native PGL₄(ℝ). No regularity of arbitrary sign functions is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped Quaternion MatrixGroups Manifold ContDiff

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization.BlochSphere

@[simp] theorem nativeSphereFilterEquiv_mul
    (h k : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) :
    nativeSphereFilterEquiv (h * k) = nativeSphereFilterEquiv h * nativeSphereFilterEquiv k := by
  apply Equiv.ext
  intro p
  change filterNativeSphereEquiv (h (k (filterNativeSphereEquiv.symm p))) =
    filterNativeSphereEquiv (h (filterNativeSphereEquiv.symm
      (filterNativeSphereEquiv (k (filterNativeSphereEquiv.symm p)))))
  rw [filterNativeSphereEquiv.symm_apply_apply]

def constantQuaternionPlaneSignHom : ℤˣ →* (QuaternionTwoPlane → ℤˣ) where
  toFun s _ := s
  map_one' := rfl
  map_mul' _ _ := rfl

theorem constantQuaternionPlaneSignHom_injective :
    Function.Injective constantQuaternionPlaneSignHom := by
  intro s t hst
  let p : NativeSpherePair := (nativeSphereEquiv (axis 0), nativeSphereEquiv (axis 0))
  exact congrFun hst (filterUnderlyingPlane (filterNativeSphereEquiv.symm p))

def globalOrientationSignHom : ℤˣ →* MeetAutomorphism :=
  meetSignHom.comp constantQuaternionPlaneSignHom

theorem globalOrientationSignHom_injective : Function.Injective globalOrientationSignHom :=
  meetSignHom_injective.comp constantQuaternionPlaneSignHom_injective

@[simp] theorem globalOrientationSignHom_one : globalOrientationSignHom 1 = 1 := map_one _

theorem boolPermutationSignEquiv_symm_neg_one :
    boolPermutationSignEquiv.symm (-1) = Equiv.swap false true := by
  apply boolPermutationSignEquiv.injective
  rw [boolPermutationSignEquiv.apply_symm_apply]
  exact (Equiv.Perm.sign_swap (by decide : false ≠ true)).symm

/-- The nontrivial constant sign is the actual simultaneous orthogonal map,
independently of the auxiliary classical choice of an orientation per fiber. -/
@[simp] theorem globalOrientationSignHom_neg_one_val :
    (globalOrientationSignHom (-1)).val = coordinateFilterMap 2 simultaneousOrthogonal := by
  apply Equiv.ext
  intro F
  have hp : filterUnderlyingPlane ((globalOrientationSignHom (-1)).val F) =
      filterUnderlyingPlane F := by
    rw [meetProjectiveHom_underlyingPlane]
    change (meetProjectiveHom (meetSignHom (fun _ => (-1 : ℤˣ)))).val
      (filterUnderlyingPlane F) = _
    rw [meetProjectiveHom_meetSignHom]
    rfl
  rcases (filterUnderlyingPlane_eq_iff F _).mp hp.symm with he | he
  · have hv := meetSignHom_coordinate (fun _ => (-1 : ℤˣ)) F
    change filterPlaneBoolEquiv ((globalOrientationSignHom (-1)).val F) = _ at hv
    rw [he] at hv
    have hb := congrArg Prod.snd hv
    rw [boolPermutationSignEquiv_symm_neg_one] at hb
    cases hF : (filterPlaneBoolEquiv F).2 <;> simp [hF] at hb
  · exact he

theorem contMDiff_nativeSphereFilterEquiv_globalOrientationSignHom (s : ℤˣ) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω
        (nativeSphereFilterEquiv (globalOrientationSignHom s).val) ∧
      ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω
        (nativeSphereFilterEquiv (globalOrientationSignHom s).val.symm) := by
  apply contMDiff_nativeSphereFilterEquiv_of_eq_refl_or_simultaneousOrthogonal
  rcases Int.units_eq_one_or s with rfl | rfl
  · left
    rw [globalOrientationSignHom_one]
    rfl
  · exact Or.inr globalOrientationSignHom_neg_one_val

theorem naturalMeetProjectiveSection_commutes_globalOrientationSignHom
    (g : QuaternionPlaneProjectiveGroup) (s : ℤˣ) :
    naturalMeetProjectiveSection g * globalOrientationSignHom s =
      globalOrientationSignHom s * naturalMeetProjectiveSection g := by
  have h := naturalMeetProjectiveSection_conjugation g (fun _ => s)
  change globalOrientationSignHom s = naturalMeetProjectiveSection g *
    globalOrientationSignHom s * naturalMeetProjectiveSection g⁻¹ at h
  rw [map_inv] at h
  have hm := congrArg (fun k : MeetAutomorphism => k * naturalMeetProjectiveSection g) h
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm

/-- Remove the natural projective action of this same h. Connectedness
forces the remaining orientation choice to be one of the two global signs. -/
theorem exists_globalOrientationSign_natural_decomposition_of_continuous
    (h : MeetAutomorphism) (hc : Continuous (nativeSphereFilterEquiv h.val)) :
    ∃ s : ℤˣ, h = globalOrientationSignHom s *
      naturalMeetProjectiveSection (meetProjectiveHom h) := by
  let g := meetProjectiveHom h
  let k := h * (naturalMeetProjectiveSection g)⁻¹
  have hk : k ∈ meetProjectiveHom.ker := by
    rw [MonoidHom.mem_ker]
    change meetProjectiveHom (h * (naturalMeetProjectiveSection g)⁻¹) = 1
    rw [map_mul, map_inv, meetProjectiveHom_naturalMeetProjectiveSection]
    exact mul_inv_cancel g
  have hkc : Continuous (nativeSphereFilterEquiv k.val) := by
    change Continuous (nativeSphereFilterEquiv (h.val * (naturalMeetProjectiveSection g).val.symm))
    rw [nativeSphereFilterEquiv_mul]
    have comp := hc.comp (contMDiff_nativeSphereFilterEquiv_naturalMeetProjectiveSection g).2.continuous
    exact comp
  have hkp (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
      (filterQuaternionPlaneEquiv (k.val F)).toSubmodule =
        (filterQuaternionPlaneEquiv F).toSubmodule :=
    congrArg Subtype.val ((mem_meetProjectiveHom_ker_iff_fixes_planes k).mp hk F)
  have hrec : h = k * naturalMeetProjectiveSection g := by dsimp [k]; group
  rcases eq_refl_or_simultaneousOrthogonal_of_continuous_of_fixes_planes k.val hkc hkp
      with he | he
  · refine ⟨1, ?_⟩
    have hk1 : k = 1 := Subtype.ext he
    simpa only [hk1, globalOrientationSignHom_one] using hrec
  · refine ⟨-1, ?_⟩
    have hkm : k = globalOrientationSignHom (-1) :=
      Subtype.ext (he.trans globalOrientationSignHom_neg_one_val.symm)
    simpa only [hkm] using hrec

theorem contMDiff_nativeSphereFilterEquiv_mul
    (h k : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (hh : ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv h))
    (hk : ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv k)) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv (h * k)) := by
  rw [nativeSphereFilterEquiv_mul]
  exact hh.comp hk

/-- Forward continuity suffices: both this same h and its actual inverse
are real analytic in the native sphere-product manifold. -/
theorem contMDiff_nativeSphereFilterEquiv_and_inverse_of_continuous
    (h : MeetAutomorphism) (hc : Continuous (nativeSphereFilterEquiv h.val)) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv h.val) ∧
      ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω
        (nativeSphereFilterEquiv h.val.symm) := by
  obtain ⟨s, hs⟩ := exists_globalOrientationSign_natural_decomposition_of_continuous h hc
  have hσ := contMDiff_nativeSphereFilterEquiv_globalOrientationSignHom s
  have hg := contMDiff_nativeSphereFilterEquiv_naturalMeetProjectiveSection (meetProjectiveHom h)
  constructor
  · rw [hs]
    exact contMDiff_nativeSphereFilterEquiv_mul _ _ hσ.1 hg.1
  · have hv := congrArg (fun a : MeetAutomorphism => a.val.symm) hs
    rw [hv]
    exact contMDiff_nativeSphereFilterEquiv_mul _ _ hg.2 hσ.2

def continuousMeetAutomorphismDiffeomorph (h : MeetAutomorphism)
    (hc : Continuous (nativeSphereFilterEquiv h.val)) :
    NativeSpherePair ≃ₘ^ω⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ NativeSpherePair where
  toEquiv := nativeSphereFilterEquiv h.val
  contMDiff_toFun := (contMDiff_nativeSphereFilterEquiv_and_inverse_of_continuous h hc).1
  contMDiff_invFun := by
    rw [← nativeSphereFilterEquiv_symm]
    exact (contMDiff_nativeSphereFilterEquiv_and_inverse_of_continuous h hc).2

@[simp] theorem continuousMeetAutomorphismDiffeomorph_apply (h : MeetAutomorphism)
    (hc : Continuous (nativeSphereFilterEquiv h.val)) (p : NativeSpherePair) :
    continuousMeetAutomorphismDiffeomorph h hc p = nativeSphereFilterEquiv h.val p := rfl

@[simp] theorem continuousMeetAutomorphismDiffeomorph_symm_apply (h : MeetAutomorphism)
    (hc : Continuous (nativeSphereFilterEquiv h.val)) (p : NativeSpherePair) :
    (continuousMeetAutomorphismDiffeomorph h hc).symm p =
      nativeSphereFilterEquiv h.val.symm p := rfl

/-- The subgroup is defined on actual raw-meet automorphisms. The inverse
condition is proved above and is not added to its carrier as an assumption. -/
def continuousMeetAutomorphismSubgroup : Subgroup MeetAutomorphism where
  carrier := {h | Continuous (nativeSphereFilterEquiv h.val)}
  one_mem' := by
    change Continuous (nativeSphereFilterEquiv (Equiv.refl _))
    rw [nativeSphereFilterEquiv_refl]
    exact continuous_id
  mul_mem' := by
    intro h k hh hk
    change Continuous (nativeSphereFilterEquiv (h.val * k.val))
    rw [nativeSphereFilterEquiv_mul]
    change Continuous (nativeSphereFilterEquiv h.val) at hh
    change Continuous (nativeSphereFilterEquiv k.val) at hk
    have comp := hh.comp hk
    exact comp
  inv_mem' := by
    intro h hh
    exact (contMDiff_nativeSphereFilterEquiv_and_inverse_of_continuous h hh).2.continuous

abbrev ContinuousMeetAutomorphism := continuousMeetAutomorphismSubgroup

def continuousMeetDirectProductHom :
    ℤˣ × QuaternionPlaneProjectiveGroup →* ContinuousMeetAutomorphism where
  toFun x :=
    ⟨globalOrientationSignHom x.1 * naturalMeetProjectiveSection x.2,
      (contMDiff_nativeSphereFilterEquiv_mul _ _
        (contMDiff_nativeSphereFilterEquiv_globalOrientationSignHom x.1).1
        (contMDiff_nativeSphereFilterEquiv_naturalMeetProjectiveSection x.2).1).continuous⟩
  map_one' := by
    apply Subtype.ext
    change globalOrientationSignHom 1 * naturalMeetProjectiveSection 1 = 1
    simp only [map_one, one_mul]
  map_mul' x y := by
    apply Subtype.ext
    change globalOrientationSignHom (x.1 * y.1) * naturalMeetProjectiveSection (x.2 * y.2) =
      (globalOrientationSignHom x.1 * naturalMeetProjectiveSection x.2) *
        (globalOrientationSignHom y.1 * naturalMeetProjectiveSection y.2)
    rw [map_mul, map_mul]
    calc
      (globalOrientationSignHom x.1 * globalOrientationSignHom y.1) *
          (naturalMeetProjectiveSection x.2 * naturalMeetProjectiveSection y.2) =
        globalOrientationSignHom x.1 *
          (globalOrientationSignHom y.1 * naturalMeetProjectiveSection x.2) *
            naturalMeetProjectiveSection y.2 := by group
      _ = globalOrientationSignHom x.1 *
          (naturalMeetProjectiveSection x.2 * globalOrientationSignHom y.1) *
            naturalMeetProjectiveSection y.2 := by
        rw [naturalMeetProjectiveSection_commutes_globalOrientationSignHom]
      _ = _ := by group

theorem continuousMeetDirectProductHom_injective : Function.Injective continuousMeetDirectProductHom := by
  intro x y hxy
  have hv := congrArg (fun h : ContinuousMeetAutomorphism => h.val) hxy
  have hc := (meetAutomorphism_natural_decomposition_unique
    (constantQuaternionPlaneSignHom x.1) (constantQuaternionPlaneSignHom y.1) x.2 y.2).mp hv
  exact Prod.ext (constantQuaternionPlaneSignHom_injective hc.1) hc.2

theorem continuousMeetDirectProductHom_surjective : Function.Surjective continuousMeetDirectProductHom := by
  intro h
  obtain ⟨s, hs⟩ := exists_globalOrientationSign_natural_decomposition_of_continuous h.val h.property
  exact ⟨(s, meetProjectiveHom h.val), Subtype.ext hs.symm⟩

def continuousMeetAutomorphismEquiv :
    ContinuousMeetAutomorphism ≃* ℤˣ × QuaternionPlaneProjectiveGroup :=
  (MulEquiv.ofBijective continuousMeetDirectProductHom
    ⟨continuousMeetDirectProductHom_injective, continuousMeetDirectProductHom_surjective⟩).symm

/-- The continuous group in §13.4, with the native Mathlib PGL₄ factor. -/
def continuousMeetAutomorphismNativeEquiv : ContinuousMeetAutomorphism ≃* ℤˣ × PGL(4, ℝ) :=
  continuousMeetAutomorphismEquiv.trans
    (MulEquiv.prodCongr (MulEquiv.refl _) quaternionPGLFourEquiv.symm)

@[simp] theorem continuousMeetAutomorphismNativeEquiv_symm_val
    (p : ℤˣ × PGL(4, ℝ)) :
    (continuousMeetAutomorphismNativeEquiv.symm p).val =
      globalOrientationSignHom p.1 * naturalNativePGLMeetSection p.2 := rfl

theorem continuousMeetAutomorphismNativeEquiv_reconstruct (h : ContinuousMeetAutomorphism) :
    h.val = globalOrientationSignHom (continuousMeetAutomorphismNativeEquiv h).1 *
      naturalNativePGLMeetSection (continuousMeetAutomorphismNativeEquiv h).2 := by
  have he := congrArg (fun k : ContinuousMeetAutomorphism => k.val)
    (continuousMeetAutomorphismNativeEquiv.symm_apply_apply h)
  rw [continuousMeetAutomorphismNativeEquiv_symm_val] at he
  exact he.symm

@[simp] theorem continuousMeetAutomorphismNativeEquiv_inv (h : ContinuousMeetAutomorphism) :
    continuousMeetAutomorphismNativeEquiv h⁻¹ = (continuousMeetAutomorphismNativeEquiv h)⁻¹ := map_inv _ _

/-- Original-h formulation: the sign and the native projective class are
unique, and reconstruction is equality on the entire existing MF carrier. -/
theorem existsUnique_globalSign_nativePGL_of_isClosureEquiv_of_continuous
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h)
    (hc : Continuous (nativeSphereFilterEquiv h)) :
    ∃! p : ℤˣ × PGL(4, ℝ),
      h = (globalOrientationSignHom p.1 * naturalNativePGLMeetSection p.2).val := by
  let H : ContinuousMeetAutomorphism := ⟨⟨h, hmeet⟩, hc⟩
  let p := continuousMeetAutomorphismNativeEquiv H
  have hp : h = (globalOrientationSignHom p.1 * naturalNativePGLMeetSection p.2).val :=
    congrArg Subtype.val (continuousMeetAutomorphismNativeEquiv_reconstruct H)
  refine ⟨p, hp, ?_⟩
  intro q hq
  have he : globalOrientationSignHom q.1 * naturalNativePGLMeetSection q.2 =
      globalOrientationSignHom p.1 * naturalNativePGLMeetSection p.2 :=
    Subtype.ext (hq.symm.trans hp)
  have he' := (meetAutomorphism_naturalNative_decomposition_unique
    (constantQuaternionPlaneSignHom q.1) (constantQuaternionPlaneSignHom p.1) q.2 p.2).mp he
  exact Prod.ext (constantQuaternionPlaneSignHom_injective he'.1) he'.2

theorem continuousMeetAutomorphismNativeEquiv_inverse_reconstruct (h : ContinuousMeetAutomorphism) :
    h.val⁻¹ = globalOrientationSignHom (continuousMeetAutomorphismNativeEquiv h).1⁻¹ *
      naturalNativePGLMeetSection (continuousMeetAutomorphismNativeEquiv h).2⁻¹ := by
  have hi := continuousMeetAutomorphismNativeEquiv_reconstruct h⁻¹
  rw [continuousMeetAutomorphismNativeEquiv_inv] at hi
  exact hi

/-- The original raw-meet and continuity hypotheses already give the
analyticity of the forward map and its actual inverse. -/
theorem contMDiff_and_inverse_of_isClosureEquiv_meetClosure_of_continuous
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h)
    (hc : Continuous (nativeSphereFilterEquiv h)) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv h) ∧
      ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativeSphereFilterEquiv h.symm) :=
  contMDiff_nativeSphereFilterEquiv_and_inverse_of_continuous ⟨h, hmeet⟩ hc

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
