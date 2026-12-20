/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The operator-norm topology on the actual projective unitary group

Linear isometry equivalences carry the topology inherited from unitary
continuous operators through Mathlib's actual multiplicative equivalence.
The existing `ProjectiveUnitaryGroup` then carries the quotient topology of
that group, not a topology chosen on an abstract isomorphic carrier.

No local-section or simply-connected-sphere theorem is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped LinearAlgebra.Projectivization

universe u v w

namespace LinearIsometryEquiv

variable {𝕜 : Type u} [RCLike 𝕜]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The actual operator-norm topology, transported from unitary operators. -/
instance instTopologicalSpaceOpNorm : TopologicalSpace (H ≃ₗᵢ[𝕜] H) :=
  TopologicalSpace.induced
    (Unitary.linearIsometryEquiv.symm : (H ≃ₗᵢ[𝕜] H) → unitary (H →L[𝕜] H))
    inferInstance

/-- The algebraic unitary-operator equivalence is a homeomorphism for exactly
the preceding induced topology. -/
def unitaryOperatorHomeomorph : unitary (H →L[𝕜] H) ≃ₜ (H ≃ₗᵢ[𝕜] H) where
  toEquiv := Unitary.linearIsometryEquiv.toEquiv
  continuous_toFun := continuous_induced_rng.mpr (by
    change Continuous (fun u : unitary (H →L[𝕜] H) =>
      Unitary.linearIsometryEquiv.symm (Unitary.linearIsometryEquiv u))
    simpa only [MulEquiv.symm_apply_apply] using!
      (continuous_id : Continuous (fun u : unitary (H →L[𝕜] H) => u)))
  continuous_invFun := continuous_induced_dom

instance instIsTopologicalGroupOpNorm : IsTopologicalGroup (H ≃ₗᵢ[𝕜] H) :=
  isTopologicalGroup_induced
    (Unitary.linearIsometryEquiv.symm : (H ≃ₗᵢ[𝕜] H) ≃* unitary (H →L[𝕜] H))

theorem isEmbedding_coeContinuousLinearMap :
    IsEmbedding (fun U : H ≃ₗᵢ[𝕜] H => (U : H →L[𝕜] H)) := by
  have h : IsEmbedding
      (Unitary.linearIsometryEquiv.symm : (H ≃ₗᵢ[𝕜] H) → unitary (H →L[𝕜] H)) :=
    ⟨⟨rfl⟩, Unitary.linearIsometryEquiv.symm.injective⟩
  exact IsEmbedding.subtypeVal.comp h

instance instT2SpaceOpNorm : T2Space (H ≃ₗᵢ[𝕜] H) :=
  isEmbedding_coeContinuousLinearMap.t2Space

@[fun_prop] theorem continuous_coeContinuousLinearMap :
    Continuous (fun U : H ≃ₗᵢ[𝕜] H => (U : H →L[𝕜] H)) :=
  isEmbedding_coeContinuousLinearMap.continuous

theorem continuous_iff_coeContinuousLinearMap
    {X : Type w} [TopologicalSpace X] (f : X → H ≃ₗᵢ[𝕜] H) :
    Continuous f ↔ Continuous (fun x => (f x : H →L[𝕜] H)) :=
  isEmbedding_coeContinuousLinearMap.continuous_iff

@[fun_prop] theorem continuous_apply_const (x : H) :
    Continuous (fun U : H ≃ₗᵢ[𝕜] H => U x) :=
  (ContinuousLinearMap.apply 𝕜 H x).continuous.comp continuous_coeContinuousLinearMap

/-- Compactness follows from closedness and operator-norm boundedness of the
actual unitary operators. It also covers the zero Hilbert space. -/
instance instCompactSpaceOpNorm [FiniteDimensional 𝕜 H] :
    CompactSpace (H ≃ₗᵢ[𝕜] H) := by
  letI : ProperSpace (H →L[𝕜] H) := FiniteDimensional.proper 𝕜 _
  have hc : IsCompact (unitary (H →L[𝕜] H) : Set (H →L[𝕜] H)) := by
    apply (isCompact_closedBall (0 : H →L[𝕜] H) 1).of_isClosed_subset isClosed_unitary
    intro U hU
    rw [Metric.mem_closedBall, dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [U.norm_map_of_mem_unitary hU, one_mul]
  letI : CompactSpace (unitary (H →L[𝕜] H)) := isCompact_iff_compactSpace.mp hc
  exact unitaryOperatorHomeomorph.compactSpace

end LinearIsometryEquiv

namespace Projectivization

variable (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- This is the existing quotient-group topology on this carrier. -/
theorem unitaryClass_isQuotientMap :
    IsQuotientMap (unitaryClass H) :=
  QuotientGroup.isQuotientMap_mk (unitaryActionHom H).ker

@[fun_prop] theorem continuous_unitaryClass : Continuous (unitaryClass H) :=
  QuotientGroup.continuous_mk

theorem unitaryClass_surjective : Function.Surjective (unitaryClass H) := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H U => exact ⟨U, rfl⟩

theorem unitaryClass_isOpenMap : IsOpenMap (unitaryClass H) :=
  QuotientGroup.isOpenMap_coe

/-- Descent of continuity is checked against the actual quotient map. -/
theorem continuous_projectiveUnitary_iff
    {X : Type w} [TopologicalSpace X] (f : ProjectiveUnitaryGroup H → X) :
    Continuous f ↔ Continuous (f ∘ unitaryClass H) :=
  (unitaryClass_isQuotientMap H).continuous_iff

theorem continuous_projectiveUnitary_inv :
    Continuous (fun g : ProjectiveUnitaryGroup H => g⁻¹) := continuous_inv

/-- The central unit phases, acting on the actual Hilbert space. -/
def scalarUnitary (c : unitary ℂ) : H ≃ₗᵢ[ℂ] H :=
  c • LinearIsometryEquiv.refl ℂ H

@[simp] theorem scalarUnitary_apply (c : unitary ℂ) (x : H) :
    scalarUnitary H c x = (c : ℂ) • x := rfl

@[simp] theorem unitaryClass_scalarUnitary_mul
    (c : unitary ℂ) (U : H ≃ₗᵢ[ℂ] H) :
    unitaryClass H (scalarUnitary H c * U) = unitaryClass H U := by
  apply projectiveUnitaryAction_injective H
  ext p
  induction p using Projectivization.ind with
  | h x hx =>
      change Projectivization.mk ℂ ((c : ℂ) • U x) _ = Projectivization.mk ℂ (U x) _
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, rfl⟩

@[fun_prop] theorem continuous_scalarUnitary : Continuous (scalarUnitary H) := by
  apply (LinearIsometryEquiv.continuous_iff_coeContinuousLinearMap _).2
  change Continuous (fun c : unitary ℂ => (c : ℂ) • (1 : H →L[ℂ] H))
  fun_prop

theorem range_scalarUnitary_eq_ker (hdim : 1 < Module.rank ℂ H) :
    Set.range (scalarUnitary H) = ((unitaryActionHom H).ker : Set (H ≃ₗᵢ[ℂ] H)) := by
  ext U
  constructor
  · rintro ⟨c, rfl⟩
    exact (mem_unitaryActionHom_ker_iff _ hdim).2
      ⟨c, CStarRing.norm_coe_unitary c, fun _ => rfl⟩
  · intro hU
    obtain ⟨c, hc, h⟩ := (mem_unitaryActionHom_ker_iff U hdim).1 hU
    have hc' : c ∈ unitary ℂ := by
      simp only [Unitary.mem_iff, RCLike.star_def, RCLike.conj_mul,
        RCLike.mul_conj, hc, one_pow, Complex.ofReal_one, RCLike.ofReal_one, and_self]
    exact ⟨⟨c, hc'⟩, LinearIsometryEquiv.ext (fun x => (h x).symm)⟩

/-- The ray-action kernel is a compact, hence closed, subgroup. The rank
assumption is used only to identify it with the scalar circle. -/
theorem isCompact_unitaryActionHom_ker (hdim : 1 < Module.rank ℂ H) :
    IsCompact ((unitaryActionHom H).ker : Set (H ≃ₗᵢ[ℂ] H)) := by
  have hc : IsCompact (unitary ℂ : Set ℂ) := by
    apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_unitary
    intro c hc
    simpa only [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hc]
      using (le_refl (1 : ℝ))
  letI : CompactSpace (unitary ℂ) := isCompact_iff_compactSpace.mp hc
  rw [← range_scalarUnitary_eq_ker H hdim]
  exact isCompact_range (continuous_scalarUnitary H)

theorem isClosed_unitaryActionHom_ker (hdim : 1 < Module.rank ℂ H) :
    IsClosed ((unitaryActionHom H).ker : Set (H ≃ₗᵢ[ℂ] H)) :=
  (isCompact_unitaryActionHom_ker H hdim).isClosed

/-- The actual quotient topology is Hausdorff in every rank greater than one,
including rank two. No finite-dimensionality is used. -/
theorem projectiveUnitaryGroup_t2Space (hdim : 1 < Module.rank ℂ H) :
    T2Space (ProjectiveUnitaryGroup H) := by
  letI : IsClosed ((unitaryActionHom H).ker : Set (H ≃ₗᵢ[ℂ] H)) :=
    isClosed_unitaryActionHom_ker H hdim
  infer_instance

/-- Continuous projective fields have the same pointwise inverse. -/
def inverseProjectiveUnitaryField
    {X : Type w} [TopologicalSpace X] (g : C(X, ProjectiveUnitaryGroup H)) :
    C(X, ProjectiveUnitaryGroup H) := ⟨fun x => (g x)⁻¹, g.continuous.inv⟩

@[simp] theorem inverseProjectiveUnitaryField_apply
    {X : Type w} [TopologicalSpace X] (g : C(X, ProjectiveUnitaryGroup H)) (x : X) :
    inverseProjectiveUnitaryField H g x = (g x)⁻¹ := rfl

@[simp] theorem inverseProjectiveUnitaryField_inverse
    {X : Type w} [TopologicalSpace X] (g : C(X, ProjectiveUnitaryGroup H)) :
    inverseProjectiveUnitaryField H (inverseProjectiveUnitaryField H g) = g := by
  ext x
  simp

end Projectivization
