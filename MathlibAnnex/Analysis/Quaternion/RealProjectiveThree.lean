/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.SpecialUnitaryTwo
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousOn

/-!
# The ordinary real-projective three-space and its four affine charts

The topology on the literal carrier `ℙ ℝ ℍ` is the quotient topology of
nonzero quaternions. Normalization proves that this is the same topology as
the antipodal quotient of the actual unit sphere. The already constructed
PU(2) quotient is consequently homeomorphic to this ordinary RP³, with the
same explicit unit-quaternion map and inverse.

The four charts are the usual ratios q_j/q_i. Their inverses insert 1 into
the i-th coordinate and take its projective class. Transition maps are
rational, and their real analyticity is proved on the actual overlap.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization Topology ContDiff

namespace Quaternion

/-- The ordinary quotient topology, not a topology transported from PU(2). -/
instance instTopologicalSpaceRealProjective : TopologicalSpace (ℙ ℝ ℍ) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℝ ℍ)))

theorem realProjectiveMk_isQuotientMap :
    Topology.IsQuotientMap (Projectivization.mk' ℝ : {q : ℍ // q ≠ 0} → ℙ ℝ ℍ) :=
  isQuotientMap_quot_mk

def normalizeNonzero (q : ℍ) (hq : q ≠ 0) : UnitSphere :=
  ⟨‖q‖⁻¹ • q, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hq)⟩

theorem unitSphere_ne_zero (q : UnitSphere) : (q : ℍ) ≠ 0 := by
  intro h
  simpa [h] using norm_unitSphere q

@[simp] theorem normalizeNonzero_unitSphere (q : UnitSphere) :
    normalizeNonzero q.val (unitSphere_ne_zero q) = q := by
  apply Subtype.ext
  simp only [normalizeNonzero, norm_unitSphere, inv_one, one_smul]

theorem realProjective_mk_normalizeNonzero (q : ℍ) (hq : q ≠ 0) :
    Projectivization.mk ℝ (normalizeNonzero q hq).val
        (unitSphere_ne_zero (normalizeNonzero q hq)) = Projectivization.mk ℝ q hq := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨‖q‖⁻¹, rfl⟩

/-- Equality of real projective classes of unit vectors is exactly antipodality. -/
theorem realProjective_unitSphere_mk_eq_iff (q r : UnitSphere) :
    Projectivization.mk ℝ q.val (unitSphere_ne_zero q) =
      Projectivization.mk ℝ r.val (unitSphere_ne_zero r) ↔ q = r ∨ q = -r := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    have hn := congrArg norm hc
    simp only [norm_smul, norm_unitSphere, mul_one, Real.norm_eq_abs] at hn
    rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hn with hc1 | hc1
    · left
      apply Subtype.ext
      simpa only [hc1, one_smul] using hc.symm
    · right
      apply Subtype.ext
      simpa only [hc1, neg_one_smul] using! hc.symm
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul ℝ q.val⟩
    · exact ⟨-1, neg_one_smul ℝ r.val⟩

def antipodalToRealProjective : AntipodalUnitSphereQuotient → ℙ ℝ ℍ :=
  Quotient.lift (fun q : UnitSphere =>
      Projectivization.mk ℝ q.val (unitSphere_ne_zero q)) (by
    intro q r h
    exact (realProjective_unitSphere_mk_eq_iff q r).mpr
      ((antipodalUnitSphereQuotient_mk_eq_iff q r).mp (Quotient.sound h)))

@[simp] theorem antipodalToRealProjective_mk (q : UnitSphere) :
    antipodalToRealProjective (QuotientGroup.mk q) =
      Projectivization.mk ℝ q.val (unitSphere_ne_zero q) := rfl

def realProjectiveToAntipodal : (ℙ ℝ ℍ) → AntipodalUnitSphereQuotient :=
  Projectivization.lift (fun q : {q : ℍ // q ≠ 0} =>
      QuotientGroup.mk (normalizeNonzero q.val q.property)) (by
    intro q r c h
    apply (antipodalUnitSphereQuotient_mk_eq_iff _ _).mpr
    apply (realProjective_unitSphere_mk_eq_iff _ _).mp
    rw [realProjective_mk_normalizeNonzero, realProjective_mk_normalizeNonzero]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c, h.symm⟩)

@[simp] theorem realProjectiveToAntipodal_mk (q : ℍ) (hq : q ≠ 0) :
    realProjectiveToAntipodal (Projectivization.mk ℝ q hq) =
      QuotientGroup.mk (normalizeNonzero q hq) := rfl

def antipodalRealProjectiveEquiv : AntipodalUnitSphereQuotient ≃ (ℙ ℝ ℍ) where
  toFun := antipodalToRealProjective
  invFun := realProjectiveToAntipodal
  left_inv p := by
    induction p using QuotientGroup.induction_on with
    | H q => simp only [antipodalToRealProjective_mk,
        realProjectiveToAntipodal_mk, normalizeNonzero_unitSphere]
  right_inv p := by
    induction p using Projectivization.ind with
    | h q hq => exact realProjective_mk_normalizeNonzero q hq

theorem continuous_antipodalToRealProjective : Continuous antipodalToRealProjective := by
  rw [(QuotientGroup.isQuotientMap_mk projectiveUnitaryTwoHom.ker).continuous_iff]
  exact realProjectiveMk_isQuotientMap.continuous.comp
    (continuous_subtype_val.subtype_mk unitSphere_ne_zero)

theorem continuous_normalizeNonzero :
    Continuous (fun q : {q : ℍ // q ≠ 0} => normalizeNonzero q.val q.property) := by
  have h := (continuous_subtype_val.norm.inv₀
    (fun q : {q : ℍ // q ≠ 0} => norm_ne_zero_iff.mpr q.property)).smul continuous_subtype_val
  exact h.subtype_mk _

theorem continuous_realProjectiveToAntipodal : Continuous realProjectiveToAntipodal := by
  rw [realProjectiveMk_isQuotientMap.continuous_iff]
  exact QuotientGroup.continuous_mk.comp continuous_normalizeNonzero

def antipodalRealProjectiveHomeomorph : AntipodalUnitSphereQuotient ≃ₜ (ℙ ℝ ℍ) where
  toEquiv := antipodalRealProjectiveEquiv
  continuous_toFun := continuous_antipodalToRealProjective
  continuous_invFun := continuous_realProjectiveToAntipodal

/-- The actual PU(2) quotient and ordinary RP³, with both native quotient topologies. -/
def projectiveUnitaryRealProjectiveHomeomorph :
    Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 ≃ₜ (ℙ ℝ ℍ) :=
  antipodalUnitSphereProjectiveUnitaryHomeomorph.symm.trans antipodalRealProjectiveHomeomorph

@[simp] theorem projectiveUnitaryRealProjectiveHomeomorph_apply (q : UnitSphere) :
    projectiveUnitaryRealProjectiveHomeomorph (projectiveUnitaryTwo q) =
      Projectivization.mk ℝ q.val (unitSphere_ne_zero q) := by
  change antipodalToRealProjective
    (antipodalUnitSphereProjectiveUnitaryEquiv.symm (projectiveUnitaryTwo q)) = _
  rw [← antipodalUnitSphereProjectiveUnitaryEquiv_mk,
    MulEquiv.symm_apply_apply, antipodalToRealProjective_mk]

@[simp] theorem projectiveUnitaryRealProjectiveHomeomorph_symm_mk (q : ℍ) (hq : q ≠ 0) :
    projectiveUnitaryRealProjectiveHomeomorph.symm (Projectivization.mk ℝ q hq) =
      projectiveUnitaryTwo (normalizeNonzero q hq) := rfl

def realCoordinate (q : ℍ) (i : Fin 4) : ℝ := Quaternion.linearIsometryEquivTuple q i

def affineQuaternion (i : Fin 4) (x : Fin 3 → ℝ) : ℍ :=
  Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 (Fin.insertNth i 1 x))

@[simp] theorem realCoordinate_affineQuaternion_same (i : Fin 4) (x : Fin 3 → ℝ) :
    realCoordinate (affineQuaternion i x) i = 1 := by
  simp only [realCoordinate, affineQuaternion, LinearIsometryEquiv.apply_symm_apply,
    WithLp.ofLp_toLp, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

@[simp] theorem realCoordinate_affineQuaternion_succAbove
    (i : Fin 4) (x : Fin 3 → ℝ) (j : Fin 3) :
    realCoordinate (affineQuaternion i x) (i.succAbove j) = x j := by
  simp only [realCoordinate, affineQuaternion, LinearIsometryEquiv.apply_symm_apply,
    WithLp.ofLp_toLp, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem affineQuaternion_ne_zero (i : Fin 4) (x : Fin 3 → ℝ) : affineQuaternion i x ≠ 0 := by
  intro h
  have hh := realCoordinate_affineQuaternion_same i x
  rw [h, realCoordinate, map_zero] at hh
  simpa using hh

def realProjectiveAffineRay (i : Fin 4) (x : Fin 3 → ℝ) : ℙ ℝ ℍ :=
  Projectivization.mk ℝ (affineQuaternion i x) (affineQuaternion_ne_zero i x)

def realProjectiveAffineCoordinate (i : Fin 4) : (ℙ ℝ ℍ) → (Fin 3 → ℝ) :=
  Projectivization.lift (fun q : {q : ℍ // q ≠ 0} =>
      fun j => realCoordinate q.val (i.succAbove j) / realCoordinate q.val i) (by
    intro q r c h
    have hc : c ≠ 0 := by
      intro hc
      exact q.property (by simpa only [hc, zero_smul] using h)
    funext j
    rw [h]
    simp only [realCoordinate, map_smul, PiLp.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc)

@[simp] theorem realProjectiveAffineCoordinate_mk
    (i : Fin 4) (q : ℍ) (hq : q ≠ 0) (j : Fin 3) :
    realProjectiveAffineCoordinate i (Projectivization.mk ℝ q hq) j =
      realCoordinate q (i.succAbove j) / realCoordinate q i := rfl

def realProjectiveAffineSource (i : Fin 4) : Set (ℙ ℝ ℍ) :=
  {p | ∃ q : ℍ, ∃ hq : q ≠ 0, Projectivization.mk ℝ q hq = p ∧ realCoordinate q i ≠ 0}

theorem mk_mem_realProjectiveAffineSource_iff (i : Fin 4) (q : ℍ) (hq : q ≠ 0) :
    Projectivization.mk ℝ q hq ∈ realProjectiveAffineSource i ↔ realCoordinate q i ≠ 0 := by
  constructor
  · rintro ⟨r, hr, h, hri⟩ hqi
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hr hq).mp h
    apply hri
    rw [← hc]
    simp only [realCoordinate, map_smul, PiLp.smul_apply, smul_eq_mul] at hqi ⊢
    rw [hqi, mul_zero]
  · exact fun hi => ⟨q, hq, rfl, hi⟩

theorem isOpen_realProjectiveAffineSource (i : Fin 4) : IsOpen (realProjectiveAffineSource i) := by
  rw [← realProjectiveMk_isQuotientMap.isOpen_preimage]
  have hpre : Projectivization.mk' ℝ ⁻¹' realProjectiveAffineSource i =
      {q : {q : ℍ // q ≠ 0} | realCoordinate q.val i ≠ 0} := by
    ext q
    exact mk_mem_realProjectiveAffineSource_iff i q.val q.property
  rw [hpre]
  have hc : Continuous (fun q : {q : ℍ // q ≠ 0} => realCoordinate q.val i) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).continuous.comp
      Quaternion.linearIsometryEquivTuple.continuous).comp continuous_subtype_val
  exact (isClosed_singleton.preimage hc).isOpen_compl

@[simp] theorem realProjectiveAffineCoordinate_ray (i : Fin 4) (x : Fin 3 → ℝ) :
    realProjectiveAffineCoordinate i (realProjectiveAffineRay i x) = x := by
  funext j
  simp only [realProjectiveAffineRay, realProjectiveAffineCoordinate_mk,
    realCoordinate_affineQuaternion_same, realCoordinate_affineQuaternion_succAbove, div_one]

theorem affineQuaternion_coordinate (i : Fin 4) (q : ℍ) (hq : q ≠ 0)
    (hi : realCoordinate q i ≠ 0) :
    affineQuaternion i (realProjectiveAffineCoordinate i (Projectivization.mk ℝ q hq)) =
      (realCoordinate q i)⁻¹ • q := by
  apply Quaternion.linearIsometryEquivTuple.injective
  ext j
  by_cases hj : j = i
  · subst j
    change realCoordinate (affineQuaternion i
      (realProjectiveAffineCoordinate i (Projectivization.mk ℝ q hq))) i =
        realCoordinate ((realCoordinate q i)⁻¹ • q) i
    rw [realCoordinate_affineQuaternion_same]
    simp only [realCoordinate, map_smul, PiLp.smul_apply, smul_eq_mul]
    exact (inv_mul_cancel₀ hi).symm
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    change realCoordinate (affineQuaternion i
      (realProjectiveAffineCoordinate i (Projectivization.mk ℝ q hq))) (i.succAbove k) =
        realCoordinate ((realCoordinate q i)⁻¹ • q) (i.succAbove k)
    rw [realCoordinate_affineQuaternion_succAbove, realProjectiveAffineCoordinate_mk]
    simp only [realCoordinate, map_smul, PiLp.smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_comm]

theorem realProjectiveAffineRay_coordinate (i : Fin 4) (p : ℙ ℝ ℍ)
    (hp : p ∈ realProjectiveAffineSource i) :
    realProjectiveAffineRay i (realProjectiveAffineCoordinate i p) = p := by
  induction p using Projectivization.ind with
  | h q hq =>
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    exact ⟨(realCoordinate q i)⁻¹,
      (affineQuaternion_coordinate i q hq
        ((mk_mem_realProjectiveAffineSource_iff i q hq).mp hp)).symm⟩

theorem contDiff_realCoordinate (i : Fin 4) :
    ContDiff ℝ ω (fun q : ℍ => realCoordinate q i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).contDiff.comp
    Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff

theorem contDiff_affineQuaternion (i : Fin 4) : ContDiff ℝ ω (affineQuaternion i) := by
  have h : ContDiff ℝ ω (fun x : Fin 3 → ℝ => Fin.insertNth (α := fun _ : Fin 4 => ℝ) i 1 x) := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Fin.insertNth_apply_same] using
        (contDiff_const : ContDiff ℝ ω (fun _ : Fin 3 → ℝ => (1 : ℝ)))
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa only [Fin.insertNth_apply_succAbove] using
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k : ContDiff ℝ ω (fun x : Fin 3 → ℝ => x k))
  exact Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp
    (PiLp.contDiff_toLp.comp h)

theorem continuous_realProjectiveAffineRay (i : Fin 4) : Continuous (realProjectiveAffineRay i) :=
  realProjectiveMk_isQuotientMap.continuous.comp
    ((contDiff_affineQuaternion i).continuous.subtype_mk (affineQuaternion_ne_zero i))

theorem continuousOn_realProjectiveAffineCoordinate (i : Fin 4) :
    ContinuousOn (realProjectiveAffineCoordinate i) (realProjectiveAffineSource i) := by
  rw [realProjectiveMk_isQuotientMap.continuousOn_isOpen_iff
    (isOpen_realProjectiveAffineSource i)]
  intro q hq
  apply continuousWithinAt_pi.mpr
  intro j
  exact (((contDiff_realCoordinate (i.succAbove j)).continuous.comp continuous_subtype_val).continuousAt.div
    (((contDiff_realCoordinate i).continuous.comp continuous_subtype_val).continuousAt)
    ((mk_mem_realProjectiveAffineSource_iff i q.val q.property).mp hq)).continuousWithinAt

/-- Each source is the ordinary nonzero-coordinate projective patch. -/
def realProjectiveAffineChart (i : Fin 4) : OpenPartialHomeomorph (ℙ ℝ ℍ) (Fin 3 → ℝ) where
  toFun := realProjectiveAffineCoordinate i
  invFun := realProjectiveAffineRay i
  source := realProjectiveAffineSource i
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' x _ := (mk_mem_realProjectiveAffineSource_iff i _ _).mpr (by simp)
  left_inv' p hp := realProjectiveAffineRay_coordinate i p hp
  right_inv' x _ := realProjectiveAffineCoordinate_ray i x
  open_source := isOpen_realProjectiveAffineSource i
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_realProjectiveAffineCoordinate i
  continuousOn_invFun := (continuous_realProjectiveAffineRay i).continuousOn

theorem exists_mem_realProjectiveAffineChart_source (p : ℙ ℝ ℍ) :
    ∃ i : Fin 4, p ∈ (realProjectiveAffineChart i).source := by
  induction p using Projectivization.ind with
  | h q hq =>
    by_contra h
    push_neg at h
    apply hq
    apply Quaternion.linearIsometryEquivTuple.injective
    ext i
    have hi := mt (mk_mem_realProjectiveAffineSource_iff i q hq).mpr (h i)
    simpa only [not_not, realCoordinate, map_zero, PiLp.zero_apply] using hi

/-- All sixteen transitions are the ordinary rational affine changes of coordinates. -/
theorem contDiffOn_realProjectiveAffine_transition (i j : Fin 4) :
    ContDiffOn ℝ ω
      (fun x => realProjectiveAffineChart j ((realProjectiveAffineChart i).symm x))
      {x | realCoordinate (affineQuaternion i x) j ≠ 0} := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  rw [contDiffAt_pi]
  intro k
  exact ((contDiff_realCoordinate (j.succAbove k)).comp
    (contDiff_affineQuaternion i)).contDiffAt.div
    (((contDiff_realCoordinate j).comp (contDiff_affineQuaternion i)).contDiffAt) hx

end Quaternion
