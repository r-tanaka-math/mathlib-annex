/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.LeftSupport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LeftIdealHull
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.PureState
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Pure states separate an original element from a closed left ideal

The actual full-bidual support supplies a vector state vanishing on the
left ideal but not on the specified star-square. A compact face of the
unitization state space then supplies an extreme state with positive
value on that same star-square. Its nonzero restriction is a genuine
norm-one pure state of the original nonunital algebra.

No separation by two-sided ideals, norm attainment by an arbitrary
norm-one functional, or compactness of the nonunital norm-one state
space is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
noncomputable section

open Set Filter Topology
open scoped ComplexOrder Convex InnerProduct

namespace MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local instance weakDualIsScalarTower : IsScalarTower ℝ ℂ (WeakDual ℂ (Unitization ℂ A)) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ (Unitization ℂ A)))

local instance weakDualLocallyConvexSpace : LocallyConvexSpace ℝ (WeakDual ℂ (Unitization ℂ A)) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℂ (Unitization ℂ A))))

/-- The actual compact unitization-state face imposing the left-ideal
star-square constraints. The original ideal remains one-sided. -/
def weakUnitizationStateFace (L : ClosedLeftIdeal A) : Set (WeakDual ℂ (Unitization ℂ A)) :=
  {phi | phi ∈ weakStateSpace (Unitization ℂ A) ∧
    ∀ a ∈ L, phi (Unitization.inr (star a * a)) = 0}

theorem isClosed_weakUnitizationStateFace (L : ClosedLeftIdeal A) :
    IsClosed L.weakUnitizationStateFace := by
  simp only [weakUnitizationStateFace, Set.setOf_and, Set.setOf_forall]
  exact isClosed_weakStateSpace.inter
    (isClosed_iInter fun a => isClosed_iInter fun _ : a ∈ L =>
      isClosed_singleton.preimage (WeakDual.eval_continuous (Unitization.inr (star a * a))))

theorem isCompact_weakUnitizationStateFace (L : ClosedLeftIdeal A) :
    IsCompact L.weakUnitizationStateFace := by
  apply (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := Unitization ℂ A) 0 1).of_isClosed_subset
    L.isClosed_weakUnitizationStateFace
  intro phi hphi
  simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using!
    norm_le_one_of_mem_weakStateSpace hphi.1

theorem isExtreme_weakUnitizationStateFace (L : ClosedLeftIdeal A) :
    IsExtreme ℝ (weakStateSpace (Unitization ℂ A)) L.weakUnitizationStateFace := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro psi hpsi theta htheta phi hphi hseg
  refine ⟨hpsi, ?_⟩
  intro a ha
  obtain ⟨s, t, hs, ht, hst, hconv⟩ := hseg
  have hvalue := congrArg
    (fun f : WeakDual ℂ (Unitization ℂ A) => f (Unitization.inr (star a * a))) hconv
  change s • psi (Unitization.inr (star a * a)) +
    t • theta (Unitization.inr (star a * a)) =
      phi (Unitization.inr (star a * a)) at hvalue
  have hnonneg : (0 : Unitization ℂ A) ≤ Unitization.inr (star a * a) := by
    simpa only [Unitization.inr_star, Unitization.inr_mul] using
      star_mul_self_nonneg (Unitization.inr a : Unitization ℂ A)
  have hp := RCLike.nonneg_iff.mp (hpsi.1 _ hnonneg)
  have hq := RCLike.nonneg_iff.mp (htheta.1 _ hnonneg)
  have hsum : s * (psi (Unitization.inr (star a * a))).re +
      t * (theta (Unitization.inr (star a * a))).re = 0 := by
    have h := congrArg Complex.re hvalue
    rw [hphi.2 a ha] at h
    simpa [Complex.real_smul] using h
  apply Complex.ext
  · change (psi (Unitization.inr (star a * a))).re = 0
    have hp' : 0 ≤ (psi (Unitization.inr (star a * a))).re := hp.1
    have hq' : 0 ≤ (theta (Unitization.inr (star a * a))).re := hq.1
    nlinarith [hp', hq']
  · exact hp.2

/-- A point outside the ideal yields an actual unitization vector state
in the face with strictly positive value on its specified star-square. -/
theorem exists_mem_weakUnitizationStateFace_apply_pos (L : ClosedLeftIdeal A)
    {a : A} (ha : a ∉ L) :
    ∃ phi ∈ L.weakUnitizationStateFace,
      0 < (phi (Unitization.inr (star a * a))).re := by
  let pi := universalRepresentation (A := A)
  let P : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A := L.envelopingSupport
  have hneq : pi a * P ≠ pi a := by
    intro h
    apply ha
    apply (L.mem_iff_envelopingInclusion_mul_support a).mpr
    exact Subtype.ext h
  have hnonzero : pi a * (1 - P) ≠ 0 := by
    intro h
    rw [mul_sub, mul_one] at h
    exact hneq (sub_eq_zero.mp h).symm
  obtain ⟨xi, hxi⟩ : ∃ xi : UniversalHilbertSpace A, pi a ((1 - P) xi) ≠ 0 := by
    by_contra! h
    apply hnonzero
    apply ContinuousLinearMap.ext
    intro xi
    exact h xi
  let eta := (1 - P) xi
  have heta : eta ≠ 0 := by
    intro h
    apply hxi
    change pi a eta = 0
    rw [h, map_zero]
  have hn : ‖eta‖ ≠ 0 := norm_ne_zero_iff.mpr heta
  let c : ℂ := (‖eta‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
  let zeta := c • eta
  have hzeta : ‖zeta‖ = 1 := by
    simp only [zeta, c, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg eta), inv_mul_cancel₀ hn]
  have hazeta : pi a zeta ≠ 0 := by
    dsimp only [zeta]
    rw [map_smul]
    exact smul_ne_zero hc hxi
  have hzL {b : A} (hb : b ∈ L) : pi b zeta = 0 := by
    have hfix : pi b * P = pi b :=
      congrArg Subtype.val (L.envelopingInclusion_mul_support_of_mem hb)
    have hzero : pi b * (1 - P) = 0 := by rw [mul_sub, mul_one, hfix, sub_self]
    dsimp only [zeta]
    rw [map_smul]
    have hval : pi b eta = 0 := congrArg
      (fun T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A => T xi) hzero
    rw [hval, smul_zero]
  let phi := Representation.vectorFunctional pi.unitization zeta
  have hstate : phi ∈ stateSpace (Unitization ℂ A) :=
    ⟨fun b hb => Representation.vectorFunctional_nonnegative pi.unitization zeta hb,
      Representation.vectorFunctional_one pi.unitization hzeta⟩
  refine ⟨StrongDual.toWeakDual phi, ⟨hstate, ?_⟩, ?_⟩
  · intro b hb
    change phi (Unitization.inr (star b * b)) = 0
    simp only [phi, Representation.vectorFunctional_apply, NonUnitalCStarRepresentation.unitization_inr]
    change NonUnitalCStarRepresentation.matrixCoefficient pi zeta zeta (star b * b) = 0
    rw [NonUnitalCStarRepresentation.matrixCoefficient_star_mul, hzL hb, inner_zero_left]
  · change 0 < (phi (Unitization.inr (star a * a))).re
    simp only [phi, Representation.vectorFunctional_apply, NonUnitalCStarRepresentation.unitization_inr]
    change 0 < (NonUnitalCStarRepresentation.matrixCoefficient pi zeta zeta (star a * a)).re
    rw [NonUnitalCStarRepresentation.matrixCoefficient_star_mul]
    change 0 < RCLike.re (inner ℂ (pi a zeta) (pi a zeta))
    rw [inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hazeta)

/-- Compact-face extremality keeps a positive value on the specified
star-square. This is a genuine pure state of the unitization. -/
theorem exists_pureUnitizationState_separating (L : ClosedLeftIdeal A)
    {a : A} (ha : a ∉ L) :
    ∃ psi : Unitization ℂ A →L[ℂ] ℂ,
      IsPureState (Unitization ℂ A) psi ∧
      (∀ b ∈ L, psi (Unitization.inr (star b * b)) = 0) ∧
      0 < (psi (Unitization.inr (star a * a))).re := by
  obtain ⟨phi, hphi, hpositive⟩ := L.exists_mem_weakUnitizationStateFace_apply_pos ha
  let l : (WeakDual ℂ (Unitization ℂ A)) →L[ℝ] ℝ :=
    { toFun := fun f => (f (Unitization.inr (star a * a))).re
      map_add' := by intros; rfl
      map_smul' := by
        intro r f
        change (r • f (Unitization.inr (star a * a))).re =
          r * (f (Unitization.inr (star a * a))).re
        simp [Complex.real_smul]
      cont := Complex.continuous_re.comp (WeakDual.eval_continuous _) }
  let S : Set (WeakDual ℂ (Unitization ℂ A)) :=
    {psi ∈ L.weakUnitizationStateFace | ∀ theta ∈ L.weakUnitizationStateFace, l theta ≤ l psi}
  have hS : IsExposed ℝ L.weakUnitizationStateFace S := fun _ => ⟨l, rfl⟩
  obtain ⟨z, hz, hmax⟩ := L.isCompact_weakUnitizationStateFace.exists_isMaxOn
    ⟨phi, hphi⟩ l.continuous.continuousOn
  obtain ⟨psi, hpsi⟩ :=
    (hS.isCompact L.isCompact_weakUnitizationStateFace).extremePoints_nonempty ⟨z, hz, hmax⟩
  have hpure : psi ∈ (weakStateSpace (Unitization ℂ A)).extremePoints ℝ :=
    (L.isExtreme_weakUnitizationStateFace.trans hS.isExtreme).extremePoints_subset_extremePoints
      hpsi
  refine ⟨psi.toStrongDual, ?_, hpsi.1.1.2, hpositive.trans_le (hpsi.1.2 phi hphi)⟩
  rw [IsPureState, mem_extremePoints_iff_left]
  rw [mem_extremePoints_iff_left] at hpure
  refine ⟨hpure.1, ?_⟩
  intro alpha halpha beta hbeta hseg
  let alpha' : WeakDual ℂ (Unitization ℂ A) := StrongDual.toWeakDual alpha
  let beta' : WeakDual ℂ (Unitization ℂ A) := StrongDual.toWeakDual beta
  have hseg' : psi ∈ openSegment ℝ alpha' beta' := by
    obtain ⟨s, t, hs, ht, hst, hconv⟩ := hseg
    refine ⟨s, t, hs, ht, hst, ?_⟩
    apply DFunLike.ext
    intro b
    exact congrArg (fun f : StrongDual ℂ (Unitization ℂ A) => f b) hconv
  have h := hpure.2 alpha' halpha beta' hbeta hseg'
  apply ContinuousLinearMap.ext
  intro b
  exact congrArg (fun f : WeakDual ℂ (Unitization ℂ A) => f b) h

/-- Every point outside a norm-closed left ideal is detected by an actual
norm-one pure state annihilating that ideal at all star-squares. -/
theorem exists_pureNonUnitalState_separating (L : ClosedLeftIdeal A)
    {a : A} (ha : a ∉ L) :
    ∃ omega : PureNonUnitalState A,
      omega ∈ L.pureStateHull ∧ omega.val (star a * a) ≠ 0 := by
  obtain ⟨psi, hpure, hL, ha⟩ := L.exists_pureUnitizationState_separating ha
  have hne : unitizationRestriction psi ≠ 0 := by
    intro h
    have hz := congrArg (fun f : A →L[ℂ] ℂ => f (star a * a)) h
    change psi (Unitization.inr (star a * a)) = 0 at hz
    rw [hz, Complex.zero_re] at ha
    exact lt_irrefl _ ha
  refine ⟨⟨unitizationRestriction psi,
    isPureNonUnitalState_unitizationRestriction psi hpure hne⟩, hL, ?_⟩
  intro hz
  change psi (Unitization.inr (star a * a)) = 0 at hz
  rw [hz, Complex.zero_re] at ha
  exact lt_irrefl _ ha

/-- The actual ideal is the intersection of the null ideals of all states
in its actual hull; no two-sided-ideal substitution occurs. -/
theorem mem_iff_forall_mem_pureStateHull_null (L : ClosedLeftIdeal A) (a : A) :
    a ∈ L ↔ ∀ omega ∈ L.pureStateHull, omega.val (star a * a) = 0 := by
  constructor
  · intro ha omega homega
    exact homega a ha
  · intro ha
    by_contra h
    obtain ⟨omega, homega, hne⟩ := L.exists_pureNonUnitalState_separating h
    exact hne (ha omega homega)

theorem pureStateHull_injective : Function.Injective (pureStateHull (A := A)) := by
  intro L K h
  apply ClosedLeftIdeal.ext
  intro a
  simp only [mem_iff_forall_mem_pureStateHull_null, h]

end MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal
