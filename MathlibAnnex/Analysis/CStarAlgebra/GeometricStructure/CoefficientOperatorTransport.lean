/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientKernelTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientKernelProfile
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterComponents
import MathlibAnnex.Analysis.InnerProductSpace.OperatorCongr
import MathlibAnnex.Analysis.InnerProductSpace.ConjLinearIsometry

/-!
# Operations on coefficient-kernel transports

The inverse uses the inverse of the very same operator equivalence and the
inverse of the very same maximal-filter equivalence.  These lemmas are purely
consequences of the shared datum; its existence is proved separately.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type w} {K : Type z}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Membership of a specified unit coefficient in an operator profile is
the zero coefficient for those same vectors, regardless of the representative
chosen by the existential definition of the profile. -/
theorem mem_coefficientKernelProfile_coefficientMaximalBirkhoffJamesFilter_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X : H →L[ℂ] H) (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy ∈
        coefficientKernelProfile pi hpi X ↔ inner ℂ y (X x) = 0 := by
  constructor
  · rintro ⟨u, v, hu, hv, heq, huv⟩
    have hsp := (coefficientMaximalBirkhoffJamesFilter_eq_iff_span_eq_and_span_eq
      pi hpi u v x y hu hv hx hy).1 heq
    have hxm : x ∈ Submodule.span ℂ ({u} : Set H) := by
      rw [hsp.1]
      exact Submodule.mem_span_singleton_self x
    have hym : y ∈ Submodule.span ℂ ({v} : Set H) := by
      rw [hsp.2]
      exact Submodule.mem_span_singleton_self y
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxm
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hym
    simp only [map_smul, inner_smul_left, inner_smul_right, huv, mul_zero]
  · intro hxy
    exact ⟨x, y, hx, hy, rfl, hxy⟩

namespace CoefficientKernelTransport

variable {pi : NonUnitalCStarRepresentation A H} {hpi : pi.IsIrreducible}
  {rho : NonUnitalCStarRepresentation B K} {hrho : rho.IsIrreducible}
  {h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
    NormedSpace.MaximalBirkhoffJamesFilter ℂ B}

/-- Package an actual equivalence of unit coefficient pairs and an actual
operator equivalence. This constructor contains the whole forward/reverse
profile argument, including the zero operator. It is a conditional constructor,
not the existence theorem from closure preservation. -/
def ofUnitPairAction
    (q : ({x : H // ‖x‖ = 1} × {y : H // ‖y‖ = 1}) ≃
      ({x : K // ‖x‖ = 1} × {y : K // ‖y‖ = 1}))
    (L : (H →L[ℂ] H) ≃ (K →L[ℂ] K)) (conjugates : Bool)
    (hadd : ∀ X Y, L (X + Y) = L X + L Y)
    (hsmul : ∀ (c : ℂ) X, L (c • X) =
      (if conjugates then star c else c) • L X)
    (hnorm : ∀ X, ‖L X‖ = ‖X‖)
    (hpoint : ∀ p,
      h (coefficientMaximalBirkhoffJamesFilter pi hpi
        p.1.val p.2.val p.1.property p.2.property) =
      coefficientMaximalBirkhoffJamesFilter rho hrho
        (q p).1.val (q p).2.val (q p).1.property (q p).2.property)
    (hzero : ∀ (X : H →L[ℂ] H) p,
      inner ℂ (q p).2.val (L X (q p).1.val) = 0 ↔
        inner ℂ p.2.val (X p.1.val) = 0) :
    CoefficientKernelTransport pi hpi rho hrho h where
  operatorEquiv := L
  conjugatesScalars := conjugates
  map_add := hadd
  map_smul := hsmul
  norm_map := hnorm
  image_coefficientKernelProfile X := by
    ext V
    constructor
    · rintro ⟨U, ⟨x, y, hx, hy, rfl, hxy⟩, rfl⟩
      let p : {x : H // ‖x‖ = 1} × {y : H // ‖y‖ = 1} := (⟨x, hx⟩, ⟨y, hy⟩)
      exact ⟨(q p).1.val, (q p).2.val, (q p).1.property, (q p).2.property,
        (hpoint p).symm, (hzero X p).2 hxy⟩
    · rintro ⟨x, y, hx, hy, rfl, hxy⟩
      obtain ⟨p, hp⟩ := q.surjective (⟨x, hx⟩, ⟨y, hy⟩)
      refine ⟨coefficientMaximalBirkhoffJamesFilter pi hpi
        p.1.val p.2.val p.1.property p.2.property, ?_, ?_⟩
      · refine ⟨p.1.val, p.2.val, p.1.property, p.2.property, rfl, ?_⟩
        apply (hzero X p).1
        simpa only [hp] using hxy
      · simpa only [hp] using hpoint p

/-- The nonswapped unitary case, with its literal two-sided operator formula. -/
def ofLinearIsometryEquiv
    (U V : H ≃ₗᵢ[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
          ((U.norm_map x).trans hx) ((V.norm_map y).trans hy)) :
    CoefficientKernelTransport pi hpi rho hrho h :=
  ofUnitPairAction
    (Equiv.prodCongr (U.toEquiv.normOne U.norm_map) (V.toEquiv.normOne V.norm_map))
    (U.operatorCongr V).toEquiv false
    (fun X Y => (U.operatorCongr V).map_add X Y)
    (fun c X => by simpa using (U.operatorCongr V).map_smul c X)
    (U.operatorCongr V).norm_map
    (fun p => hpoint p.1.val p.2.val p.1.property p.2.property)
    (by
      intro X p
      change inner ℂ (V p.2.val) (V (X (U.symm (U p.1.val)))) = 0 ↔ _
      rw [U.symm_apply_apply, V.inner_map_map])

@[simp] theorem ofLinearIsometryEquiv_operatorEquiv_apply
    (U V : H ≃ₗᵢ[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
          ((U.norm_map x).trans hx) ((V.norm_map y).trans hy))
    (X : H →L[ℂ] H) (z : K) :
    (ofLinearIsometryEquiv U V hpoint).operatorEquiv X z =
      V (X (U.symm z)) := rfl

/-- The swapped unitary case. The adjoint is what exchanges the two
coefficient arguments; consequently this operator map conjugates scalars. -/
def ofLinearIsometryEquivSwapped
    (U V : H ≃ₗᵢ[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
          ((U.norm_map y).trans hy) ((V.norm_map x).trans hx)) :
    CoefficientKernelTransport pi hpi rho hrho h :=
  ofUnitPairAction
    ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (U.toEquiv.normOne U.norm_map) (V.toEquiv.normOne V.norm_map)))
    (ContinuousLinearMap.adjoint.toEquiv.trans (U.operatorCongr V).toEquiv) true
    (by
      intro X Y
      change (U.operatorCongr V) (ContinuousLinearMap.adjoint (X + Y)) = (U.operatorCongr V) (ContinuousLinearMap.adjoint X) + (U.operatorCongr V) (ContinuousLinearMap.adjoint Y)
      rw [_root_.map_add, _root_.map_add])
    (by
      intro c X
      change (U.operatorCongr V) (ContinuousLinearMap.adjoint (c • X)) = star c • (U.operatorCongr V) (ContinuousLinearMap.adjoint X)
      rw [map_smulₛₗ, _root_.map_smul]
      simp only [starRingEnd_apply])
    (by intro X; exact ((U.operatorCongr V).norm_map _).trans (ContinuousLinearMap.adjoint.norm_map X))
    (fun p => hpoint p.1.val p.2.val p.1.property p.2.property)
    (by
      intro X p
      change inner ℂ (V p.1.val)
        (V (X.adjoint (U.symm (U p.2.val)))) = 0 ↔ _
      rw [U.symm_apply_apply, V.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
      exact inner_eq_zero_symm)

/-- The nonswapped antiunitary case. The two antiunitaries again send every
complex-linear bounded operator to a complex-linear bounded operator. -/
def ofConjLinearIsometryEquiv
    (U V : H ≃ₗᵢ⋆[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
          ((U.norm_map x).trans hx) ((V.norm_map y).trans hy)) :
    CoefficientKernelTransport pi hpi rho hrho h :=
  ofUnitPairAction
    (Equiv.prodCongr (U.toEquiv.normOne U.norm_map) (V.toEquiv.normOne V.norm_map))
    (U.operatorCongrConj V).toEquiv true
    (fun X Y => (U.operatorCongrConj V).map_add X Y)
    (fun c X => by simpa only [starRingEnd_apply, if_pos rfl] using! (U.operatorCongrConj V).map_smulₛₗ c X)
    (U.operatorCongrConj V).norm_map
    (fun p => hpoint p.1.val p.2.val p.1.property p.2.property)
    (by
      intro X p
      change inner ℂ (V p.2.val) (V (X (U.symm (U p.1.val)))) = 0 ↔ _
      rw [U.symm_apply_apply, V.inner_map_map_conj]
      exact star_eq_zero)

/-- In the swapped antiunitary case the adjoint and the antiunitaries both
conjugate scalars, so the resulting operator equivalence is complex-linear. -/
def ofConjLinearIsometryEquivSwapped
    (U V : H ≃ₗᵢ⋆[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
          ((U.norm_map y).trans hy) ((V.norm_map x).trans hx)) :
    CoefficientKernelTransport pi hpi rho hrho h :=
  ofUnitPairAction
    ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (U.toEquiv.normOne U.norm_map) (V.toEquiv.normOne V.norm_map)))
    (ContinuousLinearMap.adjoint.toEquiv.trans (U.operatorCongrConj V).toEquiv) false
    (by
      intro X Y
      change (U.operatorCongrConj V) (ContinuousLinearMap.adjoint (X + Y)) = (U.operatorCongrConj V) (ContinuousLinearMap.adjoint X) + (U.operatorCongrConj V) (ContinuousLinearMap.adjoint Y)
      rw [_root_.map_add, _root_.map_add])
    (by
      intro c X
      change (U.operatorCongrConj V) (ContinuousLinearMap.adjoint (c • X)) = c • (U.operatorCongrConj V) (ContinuousLinearMap.adjoint X)
      rw [map_smulₛₗ, map_smulₛₗ]
      simp only [starRingEnd_apply, star_star])
    (by intro X; exact ((U.operatorCongrConj V).norm_map _).trans (ContinuousLinearMap.adjoint.norm_map X))
    (fun p => hpoint p.1.val p.2.val p.1.property p.2.property)
    (by
      intro X p
      change inner ℂ (V p.1.val)
        (V (X.adjoint (U.symm (U p.2.val)))) = 0 ↔ _
      rw [U.symm_apply_apply, V.inner_map_map_conj, star_eq_zero,
        ContinuousLinearMap.adjoint_inner_right]
      exact inner_eq_zero_symm)

/-- The family image equation follows by specializing the full profile equation
to the actual zero operator. -/
theorem image_family (d : CoefficientKernelTransport pi hpi rho hrho h) :
    h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho := by
  simpa only [map_zero, coefficientKernelProfile_zero] using
    d.image_coefficientKernelProfile 0

end CoefficientKernelTransport

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
