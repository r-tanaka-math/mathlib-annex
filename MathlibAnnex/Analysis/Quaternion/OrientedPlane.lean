/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.PlaneOrientation

/-!
# The actual oriented quaternion two-plane carrier

An oriented plane is represented by an actual orthonormal two-frame in ℍ,
modulo the ordinary SO(2) change-of-frame relation. The relation is defined
by its two real coefficients, not by the desired sphere coordinates.
Quaternion multiplication proves that the inverse formula descends and gives
an equivalence with the two unit imaginary spheres. Its underlying subspace
is exactly `{q | x*q=q*y}`, and every real two-dimensional subspace occurs.

This module is algebraic. It does not declare a Grassmannian topology or infer
analyticity from an abstract equivalence.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion

namespace Quaternion

abbrev OrthonormalTwoFrame := {v : Fin 2 → ℍ // Orthonormal ℝ v}

namespace OrthonormalTwoFrame

def coordinates (e : OrthonormalTwoFrame) : ImaginaryUnit × ImaginaryUnit :=
  (frameLeft (e.val 0) (e.val 1) (e.property.norm_eq_one 0) (e.property.norm_eq_one 1)
      (e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)),
   frameRight (e.val 0) (e.val 1) (e.property.norm_eq_one 0) (e.property.norm_eq_one 1)
      (e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)))

/-- The standard SO(2) change of an orthonormal two-frame. -/
def SameOrientation (e f : OrthonormalTwoFrame) : Prop :=
  ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
    f.val 0 = a • e.val 0 + b • e.val 1 ∧
    f.val 1 = (-b) • e.val 0 + a • e.val 1

theorem coordinates_eq_of_sameOrientation {e f : OrthonormalTwoFrame}
    (h : SameOrientation e f) : coordinates e = coordinates f := by
  obtain ⟨a, b, hab, hf0, hf1⟩ := h
  have hu := e.property.norm_eq_one 0
  have hv := e.property.norm_eq_one 1
  have huv := e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hl : e.val 0 * star (e.val 1) = -(e.val 1 * star (e.val 0)) := by
    have hs := (frameLeft (e.val 0) (e.val 1) hu hv huv).star_eq_neg
    simpa only [frameLeft_val, star_mul, star_star] using hs
  have hr : star (e.val 1) * e.val 0 = -(star (e.val 0) * e.val 1) := by
    have hs := (frameRight (e.val 0) (e.val 1) hu hv huv).star_eq_neg
    simpa only [frameRight_val, star_mul, star_star] using hs
  apply Prod.ext
  · apply Subtype.ext
    change e.val 1 * star (e.val 0) = f.val 1 * star (f.val 0)
    rw [hf0, hf1]
    symm
    calc
      ((-b) • e.val 0 + a • e.val 1) * star (a • e.val 0 + b • e.val 1) =
          (a ^ 2 + b ^ 2) • (e.val 1 * star (e.val 0)) := by
        simp only [star_add, Quaternion.star_smul, mul_add, add_mul,
          Algebra.mul_smul_comm, smul_mul_assoc,
          mul_star_eq_one_of_norm_eq_one hu, mul_star_eq_one_of_norm_eq_one hv, hl]
        module
      _ = e.val 1 * star (e.val 0) := by rw [hab, one_smul]
  · apply Subtype.ext
    change star (e.val 0) * e.val 1 = star (f.val 0) * f.val 1
    rw [hf0, hf1]
    symm
    calc
      star (a • e.val 0 + b • e.val 1) * ((-b) • e.val 0 + a • e.val 1) =
          (a ^ 2 + b ^ 2) • (star (e.val 0) * e.val 1) := by
        simp only [star_add, Quaternion.star_smul, mul_add, add_mul,
          Algebra.mul_smul_comm, smul_mul_assoc,
          star_mul_eq_one_of_norm_eq_one hu, star_mul_eq_one_of_norm_eq_one hv, hr]
        module
      _ = star (e.val 0) * e.val 1 := by rw [hab, one_smul]

theorem sameOrientation_of_coordinates_eq {e f : OrthonormalTwoFrame}
    (h : coordinates e = coordinates f) : SameOrientation e f := by
  let x := (coordinates e).1
  let y := (coordinates e).2
  have hx : x = (coordinates f).1 := congrArg Prod.fst h
  have hy : y = (coordinates f).2 := congrArg Prod.snd h
  have he0 : e.val 0 ∈ intertwiningPlane x y :=
    frame_first_mem (e.val 0) (e.val 1)
      (e.property.norm_eq_one 0) (e.property.norm_eq_one 1)
      (e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  have hf0 : f.val 0 ∈ intertwiningPlane x y := by
    rw [hx, hy]
    exact frame_first_mem (f.val 0) (f.val 1)
      (f.property.norm_eq_one 0) (f.property.norm_eq_one 1)
      (f.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  have he01 : (x : ℍ) * e.val 0 = e.val 1 :=
    frameLeft_mul_first (e.val 0) (e.val 1)
      (e.property.norm_eq_one 0) (e.property.norm_eq_one 1)
      (e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  have he10 : (x : ℍ) * e.val 1 = -e.val 0 := by
    rw [← he01, ← mul_assoc, x.mul_self, neg_one_mul]
  have hf01 : (x : ℍ) * f.val 0 = f.val 1 := by
    rw [hx]
    exact frameLeft_mul_first (f.val 0) (f.val 1)
      (f.property.norm_eq_one 0) (f.property.norm_eq_one 1)
      (f.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  obtain ⟨a, b, hf⟩ := exists_real_frame_coordinates x y he0 (e.property.ne_zero 0) hf0
  rw [he01] at hf
  have hnorm : inner ℝ (f.val 0) (f.val 0) = 1 := by
    rw [real_inner_self_eq_norm_sq, f.property.norm_eq_one 0, one_pow]
  rw [hf] at hnorm
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp e.property] at hnorm
  norm_num at hnorm
  refine ⟨a, b, by nlinarith [hnorm], hf, ?_⟩
  rw [← hf01, hf, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, he01, he10]
  module

theorem sameOrientation_iff_coordinates_eq (e f : OrthonormalTwoFrame) :
    SameOrientation e f ↔ coordinates e = coordinates f :=
  ⟨coordinates_eq_of_sameOrientation, sameOrientation_of_coordinates_eq⟩

def orientedSetoid : Setoid OrthonormalTwoFrame where
  r := SameOrientation
  iseqv :=
    { refl e := sameOrientation_of_coordinates_eq rfl
      symm h := sameOrientation_of_coordinates_eq (coordinates_eq_of_sameOrientation h).symm
      trans h₁ h₂ := sameOrientation_of_coordinates_eq
        ((coordinates_eq_of_sameOrientation h₁).trans (coordinates_eq_of_sameOrientation h₂)) }

def ofImaginaryPair (p : ImaginaryUnit × ImaginaryUnit) : OrthonormalTwoFrame := by
  let u := intertwiningPlaneUnitVector p.1 p.2
  let hu := intertwiningPlaneUnitVector_mem p.1 p.2
  let hun := norm_intertwiningPlaneUnitVector p.1 p.2
  refine ⟨fun i => (intertwiningPlaneFrame p.1 p.2 u hu i : ℍ), ?_⟩
  exact (orthonormal_intertwiningPlaneFrame p.1 p.2 u hu hun).comp_linearIsometry
    (intertwiningPlane p.1 p.2).subtypeₗᵢ

@[simp] theorem coordinates_ofImaginaryPair (p : ImaginaryUnit × ImaginaryUnit) :
    coordinates (ofImaginaryPair p) = p := by
  apply Prod.ext
  · exact frameLeft_intertwiningPlaneFrame p.1 p.2 (intertwiningPlaneUnitVector p.1 p.2)
      (intertwiningPlaneUnitVector_mem p.1 p.2) (norm_intertwiningPlaneUnitVector p.1 p.2)
  · exact frameRight_intertwiningPlaneFrame p.1 p.2 (intertwiningPlaneUnitVector p.1 p.2)
      (intertwiningPlaneUnitVector_mem p.1 p.2) (norm_intertwiningPlaneUnitVector p.1 p.2)

def reverse (e : OrthonormalTwoFrame) : OrthonormalTwoFrame :=
  ⟨![e.val 0, -e.val 1], by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [orthonormal_iff_ite.mp e.property, e.property.norm_eq_one]⟩

@[simp] theorem coordinates_reverse (e : OrthonormalTwoFrame) :
    coordinates (reverse e) = ((coordinates e).1.antipode, (coordinates e).2.antipode) := by
  apply Prod.ext <;> apply Subtype.ext
  · change (-e.val 1) * star (e.val 0) = -(e.val 1 * star (e.val 0))
    exact neg_mul _ _
  · change star (e.val 0) * (-e.val 1) = -(star (e.val 0) * e.val 1)
    exact mul_neg _ _

end OrthonormalTwoFrame

/-- The oriented Grassmannian of actual real two-planes in ℍ, represented
by actual orthonormal frames modulo the usual SO(2) relation. -/
def OrientedTwoPlane := Quotient OrthonormalTwoFrame.orientedSetoid

namespace OrientedTwoPlane

def mk (e : OrthonormalTwoFrame) : OrientedTwoPlane := Quotient.mk _ e

def coordinates : OrientedTwoPlane → ImaginaryUnit × ImaginaryUnit :=
  Quotient.lift OrthonormalTwoFrame.coordinates
    (fun _ _ h => OrthonormalTwoFrame.coordinates_eq_of_sameOrientation h)

@[simp] theorem coordinates_mk (e : OrthonormalTwoFrame) :
    coordinates (mk e) = e.coordinates := rfl

def ofImaginaryPair (p : ImaginaryUnit × ImaginaryUnit) : OrientedTwoPlane :=
  mk (OrthonormalTwoFrame.ofImaginaryPair p)

@[simp] theorem coordinates_ofImaginaryPair (p : ImaginaryUnit × ImaginaryUnit) :
    coordinates (ofImaginaryPair p) = p := OrthonormalTwoFrame.coordinates_ofImaginaryPair p

@[simp] theorem ofImaginaryPair_coordinates (P : OrientedTwoPlane) :
    ofImaginaryPair (coordinates P) = P := by
  induction P using Quotient.inductionOn with
  | h e =>
    apply Quotient.sound
    apply OrthonormalTwoFrame.sameOrientation_of_coordinates_eq
    exact OrthonormalTwoFrame.coordinates_ofImaginaryPair e.coordinates

def imaginaryPairEquiv : (ImaginaryUnit × ImaginaryUnit) ≃ OrientedTwoPlane where
  toFun := ofImaginaryPair
  invFun := coordinates
  left_inv := coordinates_ofImaginaryPair
  right_inv := ofImaginaryPair_coordinates

def blochPairEquiv :
    (Projectivization.BlochSphere × Projectivization.BlochSphere) ≃ OrientedTwoPlane :=
  (ImaginaryUnit.blochSphereEquiv.symm.prodCongr ImaginaryUnit.blochSphereEquiv.symm).trans
    imaginaryPairEquiv

/-- The actual underlying quaternion submodule. -/
def toSubmodule (P : OrientedTwoPlane) : Submodule ℝ ℍ :=
  intertwiningPlane (coordinates P).1 (coordinates P).2

@[simp] theorem toSubmodule_ofImaginaryPair (p : ImaginaryUnit × ImaginaryUnit) :
    toSubmodule (ofImaginaryPair p) = intertwiningPlane p.1 p.2 := by
  rw [toSubmodule, coordinates_ofImaginaryPair]

theorem toSubmodule_mk (e : OrthonormalTwoFrame) :
    toSubmodule (mk e) = Submodule.span ℝ (Set.range e.val) := by
  change intertwiningPlane (frameLeft (e.val 0) (e.val 1)
      (e.property.norm_eq_one 0) (e.property.norm_eq_one 1)
      (e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))) (frameRight (e.val 0) (e.val 1)
      (e.property.norm_eq_one 0) (e.property.norm_eq_one 1)
      (e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))) = _
  rw [intertwiningPlane_frame_eq_span]
  congr 1
  ext q
  constructor
  · intro hq
    rcases hq with rfl | hq
    · exact ⟨0, rfl⟩
    · have hq' : q = e.val 1 := by simpa only [Set.mem_singleton_iff] using hq
      exact ⟨1, hq'.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

theorem finrank_toSubmodule (P : OrientedTwoPlane) :
    Module.finrank ℝ P.toSubmodule = 2 := finrank_intertwiningPlane _ _

/-- The ordinary finite-dimensional Grassmannian receives every actual plane. -/
theorem exists_toSubmodule_eq (L : Submodule ℝ ℍ) (hL : Module.finrank ℝ L = 2) :
    ∃ P : OrientedTwoPlane, P.toSubmodule = L := by
  obtain ⟨x, y, hxy⟩ := exists_intertwiningPlane_eq L hL
  exact ⟨ofImaginaryPair (x, y), (toSubmodule_ofImaginaryPair (x, y)).trans hxy⟩

def reverse (P : OrientedTwoPlane) : OrientedTwoPlane :=
  ofImaginaryPair ((coordinates P).1.antipode, (coordinates P).2.antipode)

@[simp] theorem coordinates_reverse (P : OrientedTwoPlane) :
    coordinates P.reverse = ((coordinates P).1.antipode, (coordinates P).2.antipode) :=
  coordinates_ofImaginaryPair _

/-- Orientation reversal is the ordinary reversal of the second frame vector. -/
theorem reverse_mk (e : OrthonormalTwoFrame) : (mk e).reverse = mk e.reverse := by
  apply imaginaryPairEquiv.symm.injective
  change coordinates ((mk e).reverse) = coordinates (mk e.reverse)
  simp only [coordinates_reverse, coordinates_mk, OrthonormalTwoFrame.coordinates_reverse]

@[simp] theorem reverse_reverse (P : OrientedTwoPlane) : P.reverse.reverse = P := by
  apply imaginaryPairEquiv.symm.injective
  change coordinates P.reverse.reverse = coordinates P
  simp only [coordinates_reverse, ImaginaryUnit.antipode_antipode]

@[simp] theorem toSubmodule_reverse (P : OrientedTwoPlane) :
    P.reverse.toSubmodule = P.toSubmodule := by
  rw [toSubmodule, coordinates_reverse, intertwiningPlane_antipode]
  rfl

theorem reverse_ne_self (P : OrientedTwoPlane) : P.reverse ≠ P := by
  intro h
  have hx := congrArg (fun Q : OrientedTwoPlane => ((coordinates Q).1 : ℍ)) h
  simp only [coordinates_reverse, ImaginaryUnit.coe_antipode] at hx
  change -((coordinates P).1 : ℍ) = ((coordinates P).1 : ℍ) at hx
  have hzero : (2 : ℝ) • ((coordinates P).1 : ℍ) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hx.symm
  exact (coordinates P).1.ne_zero
    ((smul_eq_zero.mp hzero).resolve_left (by norm_num))

/-- The fibers of the ordinary plane projection are precisely the two
orientations, with no further identifications. -/
theorem toSubmodule_eq_iff (P Q : OrientedTwoPlane) :
    P.toSubmodule = Q.toSubmodule ↔ Q = P ∨ Q = P.reverse := by
  rw [toSubmodule, toSubmodule, intertwiningPlane_eq_iff]
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · left
      apply imaginaryPairEquiv.symm.injective
      exact Prod.ext hx hy
    · right
      apply imaginaryPairEquiv.symm.injective
      change coordinates Q = coordinates P.reverse
      rw [coordinates_reverse]
      exact Prod.ext hx hy
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨congrArg Prod.fst (coordinates_reverse P),
        congrArg Prod.snd (coordinates_reverse P)⟩

/-- Actual projective point incidence, independent of the oriented frame. -/
theorem mem_toSubmodule_iff_conjugate (P : OrientedTwoPlane) {q : ℍ} (hq : q ≠ 0) :
    q ∈ P.toSubmodule ↔ q⁻¹ * ((coordinates P).1 : ℍ) * q = ((coordinates P).2 : ℍ) :=
  mem_intertwiningPlane_iff_conjugate _ _ hq

end OrientedTwoPlane

end Quaternion
