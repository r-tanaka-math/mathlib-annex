/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.QuaternionUnitaryGraphs

/-!
# Actual SU(2), the unit-quaternion sphere, and the antipodal PU(2) quotient

SU(2) is the determinant-one subgroup of the actual operator unitary group on
the fixed complex plane. The explicit quaternion matrix is a multiplicative
homeomorphism from the actual unit sphere in ℍ. The existing projective-unitary
quotient has exactly antipodal quaternion fibers; its quotient homeomorphism
uses the actual quotient topologies and the same algebraic inverse.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace Quaternion

open Projectivization

def specialUnitaryTwo : Subgroup (ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) where
  carrier := {U | U.toLinearEquiv.toLinearMap.det = 1}
  one_mem' := by
    change (LinearMap.id : ComplexPlane2 →ₗ[ℂ] ComplexPlane2).det = 1
    simp
  mul_mem' := by
    intro U V hU hV
    change (U.toLinearEquiv.toLinearMap.comp V.toLinearEquiv.toLinearMap).det = 1
    rw [LinearMap.det_comp, hU, hV, mul_one]
  inv_mem' := by
    intro U hU
    change U.toLinearEquiv.symm.toLinearMap.det = 1
    rw [LinearEquiv.det_coe_symm, hU, inv_one]

/-- The only scalar phases between determinant-one two-dimensional
unitaries are the two real signs. -/
theorem phase_eq_one_or_neg_one_of_det_eq_one
    (U V : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2)
    (hU : U.toLinearEquiv.toLinearMap.det = 1)
    (hV : V.toLinearEquiv.toLinearMap.det = 1)
    (c : ℂ) (hc : ∀ v : ComplexPlane2, U v = c • V v) : c = 1 ∨ c = -1 := by
  have hlin : U.toLinearEquiv.toLinearMap = c • V.toLinearEquiv.toLinearMap :=
    LinearMap.ext hc
  have hdet := congrArg (fun L : ComplexPlane2 →ₗ[ℂ] ComplexPlane2 => L.det) hlin
  rw [hU, LinearMap.det_smul, hV, mul_one] at hdet
  have hc2 : c ^ 2 = 1 := by
    simpa only [ComplexPlane2, finrank_euclideanSpace_fin] using hdet.symm
  exact sq_eq_one_iff.mp hc2

def unitSphereSpecialUnitaryHom : UnitSphere →* specialUnitaryTwo where
  toFun q := ⟨unitaryTwo q, det_unitaryTwoOfNormOne q.val (norm_unitSphere q)⟩
  map_one' := Subtype.ext unitaryTwo_one
  map_mul' q r := Subtype.ext (unitaryTwo_mul q r)

theorem unitSphereSpecialUnitaryHom_injective : Function.Injective unitSphereSpecialUnitaryHom := by
  intro q r h
  exact unitaryTwo_injective (congrArg Subtype.val h)

theorem unitSphereSpecialUnitaryHom_surjective : Function.Surjective unitSphereSpecialUnitaryHom := by
  intro U
  obtain ⟨q, hq, c, hcn, hU⟩ := exists_phase_unitaryTwo U.val
  have hc := phase_eq_one_or_neg_one_of_det_eq_one U.val (unitaryTwoOfNormOne q hq)
    U.property (det_unitaryTwoOfNormOne q hq) c hU
  let qS : UnitSphere := ⟨q, mem_sphere_zero_iff_norm.mpr hq⟩
  rcases hc with hc | hc
  · refine ⟨qS, Subtype.ext ?_⟩
    apply LinearIsometryEquiv.ext
    intro v
    simpa only [hc, one_smul] using! (hU v).symm
  · refine ⟨-qS, Subtype.ext ?_⟩
    apply LinearIsometryEquiv.ext
    intro v
    change unitaryTwo (-qS) v = U.val v
    rw [unitaryTwo_neg_apply]
    simpa only [hc, neg_one_smul] using! (hU v).symm

def unitSphereSpecialUnitaryEquiv : UnitSphere ≃* specialUnitaryTwo :=
  MulEquiv.ofBijective unitSphereSpecialUnitaryHom
    ⟨unitSphereSpecialUnitaryHom_injective, unitSphereSpecialUnitaryHom_surjective⟩

@[simp] theorem unitSphereSpecialUnitaryEquiv_val (q : UnitSphere) :
    (unitSphereSpecialUnitaryEquiv q).val = unitaryTwo q := rfl

theorem continuous_unitSphereSpecialUnitaryEquiv : Continuous unitSphereSpecialUnitaryEquiv :=
  continuous_unitaryTwo.subtype_mk _

theorem compactSpace_unitSphere : CompactSpace UnitSphere := by
  letI : ProperSpace ℍ := FiniteDimensional.proper ℝ ℍ
  infer_instance

/-- The native S³→SU(2) equivalence is a homeomorphism with the same inverse. -/
def unitSphereSpecialUnitaryHomeomorph : UnitSphere ≃ₜ specialUnitaryTwo := by
  letI : CompactSpace UnitSphere := compactSpace_unitSphere
  exact unitSphereSpecialUnitaryEquiv.toEquiv.toHomeomorphOfContinuousClosed
    continuous_unitSphereSpecialUnitaryEquiv continuous_unitSphereSpecialUnitaryEquiv.isClosedMap

@[simp] theorem unitSphereSpecialUnitaryHomeomorph_apply (q : UnitSphere) :
    unitSphereSpecialUnitaryHomeomorph q = unitSphereSpecialUnitaryEquiv q := rfl

@[simp] theorem unitSphereSpecialUnitaryHomeomorph_symm_apply (U : specialUnitaryTwo) :
    unitSphereSpecialUnitaryHomeomorph.symm U = unitSphereSpecialUnitaryEquiv.symm U := rfl

/-- The native real Euclidean S³ and the actual determinant-one operator
unitary subgroup, through the same quaternion coordinate homeomorphism. -/
def sphereThreeSpecialUnitaryHomeomorph : EuclideanThreeSphere ≃ₜ specialUnitaryTwo :=
  unitSphereHomeomorph.symm.trans unitSphereSpecialUnitaryHomeomorph

@[simp] theorem sphereThreeSpecialUnitaryHomeomorph_val (p : EuclideanThreeSphere) :
    (sphereThreeSpecialUnitaryHomeomorph p).val = unitaryTwo (unitSphereHomeomorph.symm p) := rfl

def projectiveUnitaryTwoHom : UnitSphere →* ProjectiveUnitaryGroup ComplexPlane2 :=
  (unitaryClass ComplexPlane2).comp unitaryTwoHom

@[simp] theorem projectiveUnitaryTwoHom_apply (q : UnitSphere) :
    projectiveUnitaryTwoHom q = projectiveUnitaryTwo q := rfl

/-- Exactly two opposite unit quaternions determine each actual PU(2) point. -/
theorem projectiveUnitaryTwo_eq_iff (q r : UnitSphere) :
    projectiveUnitaryTwo q = projectiveUnitaryTwo r ↔ q = r ∨ q = -r := by
  constructor
  · intro h
    have hdim : 1 < Module.rank ℂ ComplexPlane2 := by
      rw [← Module.finrank_eq_rank]
      norm_num [ComplexPlane2]
    obtain ⟨c, hcn, hc⟩ := (unitaryClass_eq_iff_exists_norm_one_smul _ _ hdim).mp h
    rcases phase_eq_one_or_neg_one_of_det_eq_one (unitaryTwo q) (unitaryTwo r)
        (det_unitaryTwoOfNormOne q.val (norm_unitSphere q))
        (det_unitaryTwoOfNormOne r.val (norm_unitSphere r)) c hc with hc1 | hc1
    · left
      apply unitaryTwo_injective
      apply LinearIsometryEquiv.ext
      intro v
      simpa only [hc1, one_smul] using hc v
    · right
      apply unitaryTwo_injective
      apply LinearIsometryEquiv.ext
      intro v
      rw [unitaryTwo_neg_apply]
      simpa only [hc1, neg_one_smul] using hc v
  · rintro (rfl | rfl)
    · rfl
    · exact projectiveUnitaryTwo_neg r

theorem mem_projectiveUnitaryTwoHom_ker_iff (q : UnitSphere) :
    q ∈ projectiveUnitaryTwoHom.ker ↔ q = 1 ∨ q = -1 := by
  rw [MonoidHom.mem_ker, ← map_one projectiveUnitaryTwoHom]
  exact projectiveUnitaryTwo_eq_iff q 1

abbrev AntipodalUnitSphereQuotient := UnitSphere ⧸ projectiveUnitaryTwoHom.ker

def antipodalUnitSphereProjectiveUnitaryEquiv :
    AntipodalUnitSphereQuotient ≃* ProjectiveUnitaryGroup ComplexPlane2 :=
  QuotientGroup.quotientKerEquivOfSurjective projectiveUnitaryTwoHom projectiveUnitaryTwo_surjective

@[simp] theorem antipodalUnitSphereProjectiveUnitaryEquiv_mk (q : UnitSphere) :
    antipodalUnitSphereProjectiveUnitaryEquiv (QuotientGroup.mk q) = projectiveUnitaryTwo q := rfl

/-- The quotient relation is the literal antipodal relation on the native sphere. -/
theorem antipodalUnitSphereQuotient_mk_eq_iff (q r : UnitSphere) :
    (QuotientGroup.mk q : AntipodalUnitSphereQuotient) = QuotientGroup.mk r ↔
      q = r ∨ q = -r := by
  rw [← antipodalUnitSphereProjectiveUnitaryEquiv.injective.eq_iff,
    antipodalUnitSphereProjectiveUnitaryEquiv_mk, antipodalUnitSphereProjectiveUnitaryEquiv_mk]
  exact projectiveUnitaryTwo_eq_iff q r

theorem continuous_antipodalUnitSphereProjectiveUnitaryEquiv :
    Continuous antipodalUnitSphereProjectiveUnitaryEquiv := by
  rw [(QuotientGroup.isQuotientMap_mk projectiveUnitaryTwoHom.ker).continuous_iff]
  exact continuous_projectiveUnitaryTwo

/-- Actual quotient topologies on both sides; the inverse is exactly the
inverse of the previously constructed group equivalence. -/
def antipodalUnitSphereProjectiveUnitaryHomeomorph :
    AntipodalUnitSphereQuotient ≃ₜ ProjectiveUnitaryGroup ComplexPlane2 := by
  letI : CompactSpace UnitSphere := compactSpace_unitSphere
  letI : T2Space (ProjectiveUnitaryGroup ComplexPlane2) :=
    projectiveUnitaryGroup_t2Space ComplexPlane2 (by
      rw [← Module.finrank_eq_rank]
      norm_num [ComplexPlane2])
  exact antipodalUnitSphereProjectiveUnitaryEquiv.toEquiv.toHomeomorphOfContinuousClosed
    continuous_antipodalUnitSphereProjectiveUnitaryEquiv
    continuous_antipodalUnitSphereProjectiveUnitaryEquiv.isClosedMap

@[simp] theorem antipodalUnitSphereProjectiveUnitaryHomeomorph_apply
    (p : AntipodalUnitSphereQuotient) :
    antipodalUnitSphereProjectiveUnitaryHomeomorph p = antipodalUnitSphereProjectiveUnitaryEquiv p := rfl

@[simp] theorem antipodalUnitSphereProjectiveUnitaryHomeomorph_symm_apply
    (g : ProjectiveUnitaryGroup ComplexPlane2) :
    antipodalUnitSphereProjectiveUnitaryHomeomorph.symm g =
      antipodalUnitSphereProjectiveUnitaryEquiv.symm g := rfl

end Quaternion
