/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.State.NonUnitalApproximation
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.ExtremeState
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.UnitCoefficient
import MathlibAnnex.Analysis.CStarAlgebra.PureStateGNS.PureIrreducible

/-!
# Pure states of a possibly nonunital C-star algebra

The carrier is the existing norm-one positive state space and its actual
extreme points. In particular, neither irreducibility of a chosen GNS model
nor a desired transport property is included in the definition.

The order parameters are those of the existing state providers. Every complex
C-star algebra supplies them by its canonical spectral order. No algebra unit,
separability, or restriction on representation dimension is assumed.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped ComplexOrder InnerProduct

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The actual extreme points of the norm-one positive functional state space. -/
abbrev PureNonUnitalState (A : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :=
  {phi : A →L[ℂ] ℂ // IsPureNonUnitalState A phi}

namespace PureNonUnitalState

theorem mem_stateSpace (omega : PureNonUnitalState A) :
    omega.val ∈ nonUnitalStateSpace A := by
  have h := omega.property
  rw [IsPureNonUnitalState, mem_extremePoints_iff_left] at h
  exact h.1

theorem nonnegative (omega : PureNonUnitalState A) (a : A) (ha : 0 ≤ a) :
    0 ≤ omega.val a := omega.mem_stateSpace.1 a ha

@[simp]
theorem norm_eq_one (omega : PureNonUnitalState A) : ‖omega.val‖ = 1 :=
  omega.mem_stateSpace.2

theorem ne_zero (omega : PureNonUnitalState A) : omega.val ≠ 0 := by
  intro h
  have hn := omega.norm_eq_one
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- The zero algebra has no pure norm-one functional. -/
theorem isEmpty_of_subsingleton [Subsingleton A] : IsEmpty (PureNonUnitalState A) := by
  refine ⟨fun omega => omega.ne_zero ?_⟩
  ext a
  simp only [Subsingleton.elim a 0, map_zero, ContinuousLinearMap.zero_apply]

end PureNonUnitalState

/-- State-space form of the dual-ball criterion. A norm-one functional
rules out a subsingleton domain, so the caller needs no nontriviality
instance. -/
theorem isPureNonUnitalState_of_mem_nonUnitalStateSpace_of_mem_extremePoints_dual_closedBall
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ nonUnitalStateSpace A)
    (hext : phi ∈ (closedBall (0 : A →L[ℂ] ℂ) 1).extremePoints ℝ) :
    IsPureNonUnitalState A phi := by
  letI : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with hs | hn
    · letI : Subsingleton A := hs
      have hz : phi = 0 := by
        apply ContinuousLinearMap.ext
        intro a
        change phi a = 0
        rw [Subsingleton.elim a 0, map_zero]
      have hnorm : ‖phi‖ = 1 := hphi.2
      rw [hz, norm_zero] at hnorm
      exact (zero_ne_one hnorm).elim
    · exact hn
  exact isPureNonUnitalState_of_mem_extremePoints_dual_closedBall
    (rho := phi) hext hphi.1

namespace NonUnitalCStarRepresentation

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positivity of a diagonal coefficient uses the actual unitization action. -/
theorem matrixCoefficient_self_nonnegative
    (pi : NonUnitalCStarRepresentation A H) (xi : H) (a : A) (ha : 0 ≤ a) :
    0 ≤ matrixCoefficient pi xi xi a := by
  simpa only [Representation.vectorFunctional_apply, unitization_inr,
    matrixCoefficient_apply] using
      Representation.vectorFunctional_nonnegative pi.unitization xi
        (Unitization.inr_nonneg_iff.mpr ha)

/-- A unit vector is norming here because the representation is irreducible. -/
theorem matrixCoefficient_self_mem_nonUnitalStateSpace
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) :
    matrixCoefficient pi xi xi ∈ nonUnitalStateSpace A := by
  refine ⟨matrixCoefficient_self_nonnegative pi xi, ?_⟩
  simpa only [hxi, one_mul] using norm_matrixCoefficient_of_isIrreducible pi hpi xi xi

/-- A unit diagonal coefficient is an actual pure state, proved via the
existing extremality theorem for the entire dual unit ball. -/
theorem isPureNonUnitalState_matrixCoefficient_self
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) :
    IsPureNonUnitalState A (matrixCoefficient pi xi xi) := by
  exact isPureNonUnitalState_of_mem_nonUnitalStateSpace_of_mem_extremePoints_dual_closedBall _
    (matrixCoefficient_self_mem_nonUnitalStateSpace pi hpi xi hxi)
    (matrixCoefficient_mem_extremePoints_dual_closedBall_of_isIrreducible
      pi hpi xi xi hxi hxi)

/-- The actual pure state defined by a unit vector. -/
def vectorPureState (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) : PureNonUnitalState A :=
  ⟨matrixCoefficient pi xi xi, isPureNonUnitalState_matrixCoefficient_self pi hpi xi hxi⟩

@[simp]
theorem vectorPureState_apply
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) (a : A) :
    (vectorPureState pi hpi xi hxi).val a = inner ℂ xi (pi a xi) := rfl

end NonUnitalCStarRepresentation

omit [PartialOrder A] [StarOrderedRing A] in
/-- The extension keeps affine combinations with coefficient sum one. -/
theorem unitizationExtension_convexCombination
    (phi psi : A →L[ℂ] ℂ) (s t : ℝ) (hst : s + t = 1) :
    unitizationExtension (s • phi + t • psi) =
      s • unitizationExtension phi + t • unitizationExtension psi := by
  ext z
  change z.fst + (s • phi z.snd + t • psi z.snd) =
    s • (z.fst + phi z.snd) + t • (z.fst + psi z.snd)
  rw [smul_add, smul_add]
  have hc : s • z.fst + t • z.fst = z.fst := by rw [← add_smul, hst, one_smul]
  calc
    z.fst + (s • phi z.snd + t • psi z.snd) =
        (s • z.fst + t • z.fst) + (s • phi z.snd + t • psi z.snd) := by rw [hc]
    _ = _ := by abel

omit [PartialOrder A] [StarOrderedRing A] in
/-- No information is lost by the canonical unitization extension. -/
theorem unitizationExtension_injective :
    Function.Injective (unitizationExtension (A := A)) := by
  intro phi psi h
  ext a
  have hv := congrArg (fun f : Unitization ℂ A →L[ℂ] ℂ => f (Unitization.inr a)) h
  change (0 : ℂ) + phi a = 0 + psi a at hv
  simpa only [zero_add] using hv

/-- For a norm-one positive functional, purity and purity of the canonical
unitization extension are equivalent. -/
theorem isPureState_unitizationExtension_iff
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ nonUnitalStateSpace A) :
    IsPureState (Unitization ℂ A) (unitizationExtension phi) ↔
      IsPureNonUnitalState A phi := by
  constructor
  · intro hpure
    rw [IsPureState, mem_extremePoints_iff_left] at hpure
    rw [IsPureNonUnitalState, mem_extremePoints_iff_left]
    refine ⟨hphi, ?_⟩
    intro psi hpsi theta htheta hs
    rcases hs with ⟨s, t, hs, ht, hst, hcomb⟩
    apply unitizationExtension_injective
    apply hpure.2 (unitizationExtension psi) (unitizationExtension_mem_stateSpace psi hpsi)
      (unitizationExtension theta) (unitizationExtension_mem_stateSpace theta htheta)
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [← unitizationExtension_convexCombination psi theta s t hst, hcomb]
  · exact isPureState_unitizationExtension phi hphi

/-- A pure state of the unitization whose restriction is nonzero restricts
to a norm-one positive functional. The pure-state hypothesis is essential. -/
theorem unitizationRestriction_mem_nonUnitalStateSpace_of_isPureState
    (psi : Unitization ℂ A →L[ℂ] ℂ)
    (hpure : IsPureState (Unitization ℂ A) psi)
    (hne : unitizationRestriction psi ≠ 0) :
    unitizationRestriction psi ∈ nonUnitalStateSpace A := by
  have hpsi : psi ∈ stateSpace (Unitization ℂ A) := by
    have h := hpure
    rw [IsPureState, mem_extremePoints_iff_left] at h
    exact h.1
  let f := positiveLinearMapOfMemStateSpace psi hpsi
  let xi : f.GNS := stateGNSVector psi hpsi
  have hxi : ‖xi‖ = 1 := norm_stateGNSVector psi hpsi
  have hxi0 : xi ≠ 0 := by
    intro h
    have hh := hxi
    rw [h, norm_zero] at hh
    exact zero_ne_one hh
  letI : Nontrivial f.GNS := ⟨⟨xi, 0, hxi0⟩⟩
  let rho : Representation (Unitization ℂ A) f.GNS := f.gnsStarAlgHom
  let pi : NonUnitalCStarRepresentation A f.GNS :=
    rho.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hcoeff : NonUnitalCStarRepresentation.matrixCoefficient pi xi xi =
      unitizationRestriction psi := by
    ext a
    change inner ℂ (stateGNSVector psi hpsi)
      (f.gnsStarAlgHom (Unitization.inr a) (stateGNSVector psi hpsi)) =
        psi (Unitization.inr a)
    exact inner_gnsStarAlgHom_stateGNSVector psi hpsi (Unitization.inr a)
  have hrho : rho.IsIrreducible := by
    apply (Representation.isIrreducible_iff_starAlgHom rho).2
    exact MathlibAnnex.CStarAlgebra.isIrreducible_pureState_gnsStarAlgHom psi hpsi hpure
  have hnz : pi.IsNonzero := by
    change ∃ a : A, pi a ≠ 0
    by_contra! hz
    apply hne
    rw [← hcoeff]
    ext a
    simp only [NonUnitalCStarRepresentation.matrixCoefficient_apply, hz a,
      ContinuousLinearMap.zero_apply, inner_zero_right, ContinuousLinearMap.zero_apply]
  have hpi : pi.IsIrreducible :=
    NonUnitalCStarRepresentation.isIrreducible_restriction_of_isIrreducible_unitization
      rho hrho hnz
  rw [← hcoeff]
  exact NonUnitalCStarRepresentation.matrixCoefficient_self_mem_nonUnitalStateSpace
    pi hpi xi hxi

/-- The nonzero restriction of a pure unitization state is pure. -/
theorem isPureNonUnitalState_unitizationRestriction
    (psi : Unitization ℂ A →L[ℂ] ℂ)
    (hpure : IsPureState (Unitization ℂ A) psi)
    (hne : unitizationRestriction psi ≠ 0) :
    IsPureNonUnitalState A (unitizationRestriction psi) := by
  have hstate := unitizationRestriction_mem_nonUnitalStateSpace_of_isPureState psi hpure hne
  apply (isPureState_unitizationExtension_iff _ hstate).1
  have hpsi : psi ∈ stateSpace (Unitization ℂ A) := by
    have h := hpure
    rw [IsPureState, mem_extremePoints_iff_left] at h
    exact h.1
  have heq := eq_unitizationExtension_of_restriction_eq
    (unitizationRestriction psi) psi hpsi rfl
  rwa [← heq]

/-- Pure states are exactly pure unitization states other than the scalar
quotient character, expressed intrinsically by a nonzero restriction. -/
def pureNonUnitalStateUnitizationEquiv :
    PureNonUnitalState A ≃
      {psi : Unitization ℂ A →L[ℂ] ℂ //
        IsPureState (Unitization ℂ A) psi ∧ unitizationRestriction psi ≠ 0} where
  toFun omega := ⟨unitizationExtension omega.val,
    isPureState_unitizationExtension _ omega.mem_stateSpace omega.property,
    by simpa only [unitizationRestriction_extension] using omega.ne_zero⟩
  invFun psi := ⟨unitizationRestriction psi.val,
    isPureNonUnitalState_unitizationRestriction psi.val psi.property.1 psi.property.2⟩
  left_inv omega := by
    apply Subtype.ext
    exact unitizationRestriction_extension omega.val
  right_inv psi := by
    apply Subtype.ext
    have hs := psi.property.1
    rw [IsPureState, mem_extremePoints_iff_left] at hs
    exact (eq_unitizationExtension_of_restriction_eq
      (unitizationRestriction psi.val) psi.val hs.1 rfl).symm

@[simp]
theorem pureNonUnitalStateUnitizationEquiv_apply
    (omega : PureNonUnitalState A) (z : Unitization ℂ A) :
    (pureNonUnitalStateUnitizationEquiv omega).val z = z.fst + omega.val z.snd := rfl

@[simp]
theorem pureNonUnitalStateUnitizationEquiv_symm_apply
    (psi : {psi : Unitization ℂ A →L[ℂ] ℂ //
      IsPureState (Unitization ℂ A) psi ∧ unitizationRestriction psi ≠ 0}) (a : A) :
    (pureNonUnitalStateUnitizationEquiv.symm psi).val a = psi.val (Unitization.inr a) := rfl

end MathlibAnnex.Analysis.CStarAlgebra
