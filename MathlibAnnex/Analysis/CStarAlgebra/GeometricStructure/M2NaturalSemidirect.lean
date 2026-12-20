/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NaturalProjectiveAction

/-!
# Natural-section classification of the full M₂ raw-meet group

The section is now the natural oriented-frame action. Every sign function is
allowed, on the actual ordinary two-plane Grassmannian. Conjugation is exactly
precomposition by the inverse projective action. Reconstruction and uniqueness
hold for the same original maximal-filter permutation and its actual inverse.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped Quaternion MatrixGroups

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

@[simp] theorem meetProjectiveHom_meetSignHom (ε : QuaternionTwoPlane → ℤˣ) :
    meetProjectiveHom (meetSignHom ε) = 1 := by
  apply MonoidHom.mem_ker.mp
  rw [← range_meetSignHom_eq_ker_meetProjectiveHom]
  exact ⟨ε, rfl⟩

/-- Replacing a section by another section with the same base does not
change its action on this abelian, full two-point-fiber kernel. -/
theorem naturalMeetProjectiveSection_conjugation
    (g : QuaternionPlaneProjectiveGroup) (ε : QuaternionTwoPlane → ℤˣ) :
    meetSignHom (quaternionPlaneSignAction g ε) =
      naturalMeetProjectiveSection g * meetSignHom ε * naturalMeetProjectiveSection g⁻¹ := by
  let δ := (meetAutomorphismSignSemidirectEquiv (naturalMeetProjectiveSection g)).left
  have hg : naturalMeetProjectiveSection g = meetSignHom δ * meetProjectiveSection g := by
    have h := meetAutomorphism_decomposition (naturalMeetProjectiveSection g)
    rw [meetProjectiveHom_naturalMeetProjectiveSection] at h
    exact h
  have hc : δ * quaternionPlaneSignAction g ε * δ⁻¹ = quaternionPlaneSignAction g ε := by
    rw [mul_comm δ, mul_assoc, mul_inv_cancel, mul_one]
  have hs := congrArg meetSignHom hc
  simp only [map_mul, map_inv] at hs
  rw [map_inv]
  calc
    meetSignHom (quaternionPlaneSignAction g ε) =
        meetSignHom δ * meetSignHom (quaternionPlaneSignAction g ε) * (meetSignHom δ)⁻¹ := hs.symm
    _ = meetSignHom δ *
        (meetProjectiveSection g * meetSignHom ε * (meetProjectiveSection g)⁻¹) *
          (meetSignHom δ)⁻¹ := by rw [meetProjectiveSection_conjugation, map_inv]
    _ = (meetSignHom δ * meetProjectiveSection g) * meetSignHom ε *
        (meetSignHom δ * meetProjectiveSection g)⁻¹ := by group
    _ = naturalMeetProjectiveSection g * meetSignHom ε * (naturalMeetProjectiveSection g)⁻¹ := by
      rw [← hg]

def naturalMeetSemidirectHom :
    (QuaternionTwoPlane → ℤˣ) ⋊[quaternionPlaneSignAction] QuaternionPlaneProjectiveGroup →*
      MeetAutomorphism :=
  SemidirectProduct.lift meetSignHom naturalMeetProjectiveSection (fun g => by
    apply MonoidHom.ext
    intro ε
    change meetSignHom (quaternionPlaneSignAction g ε) =
      naturalMeetProjectiveSection g * meetSignHom ε * (naturalMeetProjectiveSection g)⁻¹
    simpa only [map_inv] using naturalMeetProjectiveSection_conjugation g ε)

@[simp] theorem naturalMeetSemidirectHom_apply
    (x : (QuaternionTwoPlane → ℤˣ) ⋊[quaternionPlaneSignAction] QuaternionPlaneProjectiveGroup) :
    naturalMeetSemidirectHom x = meetSignHom x.left * naturalMeetProjectiveSection x.right := rfl

@[simp] theorem meetProjectiveHom_naturalMeetSemidirectHom
    (x : (QuaternionTwoPlane → ℤˣ) ⋊[quaternionPlaneSignAction] QuaternionPlaneProjectiveGroup) :
    meetProjectiveHom (naturalMeetSemidirectHom x) = x.right := by
  rw [naturalMeetSemidirectHom_apply, map_mul, meetProjectiveHom_meetSignHom,
    meetProjectiveHom_naturalMeetProjectiveSection, one_mul]

theorem naturalMeetSemidirectHom_injective : Function.Injective naturalMeetSemidirectHom := by
  intro x y hxy
  have hr : x.right = y.right := by
    have h := congrArg meetProjectiveHom hxy
    simpa only [meetProjectiveHom_naturalMeetSemidirectHom] using h
  have hl : x.left = y.left := by
    apply meetSignHom_injective
    change meetSignHom x.left * naturalMeetProjectiveSection x.right =
      meetSignHom y.left * naturalMeetProjectiveSection y.right at hxy
    rw [hr] at hxy
    exact mul_right_cancel hxy
  exact SemidirectProduct.ext hl hr

theorem naturalMeetSemidirectHom_surjective : Function.Surjective naturalMeetSemidirectHom := by
  intro h
  let g := meetProjectiveHom h
  let k := h * (naturalMeetProjectiveSection g)⁻¹
  have hk : k ∈ meetProjectiveHom.ker := by
    rw [MonoidHom.mem_ker]
    change meetProjectiveHom (h * (naturalMeetProjectiveSection g)⁻¹) = 1
    rw [map_mul, map_inv, meetProjectiveHom_naturalMeetProjectiveSection]
    exact mul_inv_cancel g
  have hkr : k ∈ meetSignHom.range := by
    rw [range_meetSignHom_eq_ker_meetProjectiveHom]
    exact hk
  obtain ⟨ε, hε⟩ := hkr
  refine ⟨⟨ε, g⟩, ?_⟩
  change meetSignHom ε * naturalMeetProjectiveSection g = h
  rw [hε]
  dsimp [k]
  group

/-- The full raw-meet group, with the paper's natural geometric section. -/
def meetAutomorphismNaturalSemidirectEquiv : MeetAutomorphism ≃*
    (QuaternionTwoPlane → ℤˣ) ⋊[quaternionPlaneSignAction] QuaternionPlaneProjectiveGroup :=
  (MulEquiv.ofBijective naturalMeetSemidirectHom
    ⟨naturalMeetSemidirectHom_injective, naturalMeetSemidirectHom_surjective⟩).symm

@[simp] theorem meetAutomorphismNaturalSemidirectEquiv_symm_apply
    (x : (QuaternionTwoPlane → ℤˣ) ⋊[quaternionPlaneSignAction] QuaternionPlaneProjectiveGroup) :
    meetAutomorphismNaturalSemidirectEquiv.symm x =
      meetSignHom x.left * naturalMeetProjectiveSection x.right := rfl

@[simp] theorem meetAutomorphismNaturalSemidirectEquiv_right (h : MeetAutomorphism) :
    (meetAutomorphismNaturalSemidirectEquiv h).right = meetProjectiveHom h := by
  have hx := meetProjectiveHom_naturalMeetSemidirectHom (meetAutomorphismNaturalSemidirectEquiv h)
  change meetProjectiveHom (meetAutomorphismNaturalSemidirectEquiv.symm
    (meetAutomorphismNaturalSemidirectEquiv h)) = _ at hx
  rw [meetAutomorphismNaturalSemidirectEquiv.symm_apply_apply] at hx
  exact hx.symm

theorem meetAutomorphism_natural_decomposition (h : MeetAutomorphism) :
    h = meetSignHom (meetAutomorphismNaturalSemidirectEquiv h).left *
      naturalMeetProjectiveSection (meetProjectiveHom h) := by
  have hx := (meetAutomorphismNaturalSemidirectEquiv.symm_apply_apply h).symm
  rw [meetAutomorphismNaturalSemidirectEquiv_symm_apply,
    meetAutomorphismNaturalSemidirectEquiv_right] at hx
  exact hx

theorem meetAutomorphism_natural_decomposition_unique
    (ε η : QuaternionTwoPlane → ℤˣ) (g k : QuaternionPlaneProjectiveGroup) :
    meetSignHom ε * naturalMeetProjectiveSection g =
        meetSignHom η * naturalMeetProjectiveSection k ↔ ε = η ∧ g = k := by
  constructor
  · intro h
    have he : (⟨ε, g⟩ : (QuaternionTwoPlane → ℤˣ) ⋊[quaternionPlaneSignAction]
        QuaternionPlaneProjectiveGroup) = ⟨η, k⟩ := naturalMeetSemidirectHom_injective h
    exact ⟨congrArg SemidirectProduct.left he, congrArg SemidirectProduct.right he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The natural-section version of the full group, with the native Mathlib
PGL₄ factor and the literal inverse-base action on all sign functions. -/
def meetAutomorphismNaturalNativePGLSemidirectEquiv : MeetAutomorphism ≃*
    (QuaternionTwoPlane → ℤˣ) ⋊[nativePGLPlaneSignAction] PGL(4, ℝ) :=
  meetAutomorphismNaturalSemidirectEquiv.trans
    (SemidirectProduct.congr (MulEquiv.refl _) quaternionPGLFourEquiv.symm (by
      intro g
      apply MulEquiv.ext
      intro ε
      funext L
      change ε (g.val.symm L) =
        ε ((quaternionPGLFourEquiv (quaternionPGLFourEquiv.symm g)).val.symm L)
      rw [quaternionPGLFourEquiv.apply_symm_apply]))

theorem meetAutomorphism_naturalNative_decomposition (h : MeetAutomorphism) :
    h = meetSignHom (meetAutomorphismNaturalNativePGLSemidirectEquiv h).left *
      naturalNativePGLMeetSection (meetAutomorphismNaturalNativePGLSemidirectEquiv h).right := by
  change h = meetSignHom (meetAutomorphismNaturalSemidirectEquiv h).left *
    naturalMeetProjectiveSection
      (quaternionPGLFourEquiv (quaternionPGLFourEquiv.symm
        (meetAutomorphismNaturalSemidirectEquiv h).right))
  rw [quaternionPGLFourEquiv.apply_symm_apply,
    meetAutomorphismNaturalSemidirectEquiv_right]
  exact meetAutomorphism_natural_decomposition h

theorem meetAutomorphism_naturalNative_decomposition_unique
    (ε η : QuaternionTwoPlane → ℤˣ) (g k : PGL(4, ℝ)) :
    meetSignHom ε * naturalNativePGLMeetSection g =
        meetSignHom η * naturalNativePGLMeetSection k ↔ ε = η ∧ g = k := by
  rw [show naturalNativePGLMeetSection g = naturalMeetProjectiveSection (quaternionPGLFourEquiv g)
      from rfl,
    show naturalNativePGLMeetSection k = naturalMeetProjectiveSection (quaternionPGLFourEquiv k)
      from rfl,
    meetAutomorphism_natural_decomposition_unique, quaternionPGLFourEquiv.injective.eq_iff]

theorem naturalNativePGLMeetSection_conjugation (g : PGL(4, ℝ)) (ε : QuaternionTwoPlane → ℤˣ) :
    meetSignHom (nativePGLPlaneSignAction g ε) =
      naturalNativePGLMeetSection g * meetSignHom ε * naturalNativePGLMeetSection g⁻¹ := by
  simpa only [naturalNativePGLMeetSection, MonoidHom.comp_apply,
    nativePGLPlaneSignAction, MulEquiv.coe_toMonoidHom, map_inv] using
      naturalMeetProjectiveSection_conjugation (quaternionPGLFourEquiv g) ε

/-- The inverse is the actual inverse of the original maximal-filter map;
the projective component is the inverse of the same native class. -/
theorem meetAutomorphismNaturalNativePGLSemidirectEquiv_inv (h : MeetAutomorphism) :
    meetAutomorphismNaturalNativePGLSemidirectEquiv h⁻¹ =
      (meetAutomorphismNaturalNativePGLSemidirectEquiv h)⁻¹ := map_inv _ _

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
