/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductPredual
import MathlibAnnex.Analysis.Normed.Operator.DualIsometry

/-! # Preadjoints of the same operator-product Jordan equivalences

The predual is the independently constructed, norm-closed coordinate
functional span.  Its whole dual is the actual bounded operator product by
`predualEquiv`.  Pullback preserves this predual in both directions.  Thus
the actual product map and its actual inverse have continuous realizations
on the existing `WeakDual` spaces, for arbitrary index universes and Hilbert
fibers.  No boundedness assumption is imposed on convergent nets.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe uι uκ uH uK
variable {ι : Type uι} {κ : Type uκ} {H : ι → Type uH} {K : κ → Type uK}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]
variable [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
variable [∀ j, CompleteSpace (K j)]
variable (e : ι ≃ κ)
variable (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))

/-- The pullback on the full norm dual is the literal composition with the
already constructed Jordan map. -/
def jordanDualEquiv : StrongDual ℂ (OperatorBoundedProduct K) ≃ₗᵢ[ℂ]
    StrongDual ℂ (OperatorBoundedProduct H) :=
  (jordanEquiv e U).strongDualCongr

@[simp]
theorem jordanDualEquiv_apply (f : StrongDual ℂ (OperatorBoundedProduct K))
    (X : OperatorBoundedProduct H) :
    jordanDualEquiv e U f X = f (jordanEquiv e U X) := rfl

@[simp]
theorem jordanDualEquiv_symm_apply (g : StrongDual ℂ (OperatorBoundedProduct H))
    (Y : OperatorBoundedProduct K) :
    (jordanDualEquiv e U).symm g Y = g ((jordanEquiv e U).symm Y) := rfl

/-- The antiunitary branch swaps the two vectors: adjoint and conjugation
cancel rather than leaving an unrecorded scalar conjugation. -/
theorem jordanDualEquiv_coordinateFunctional (i : ι) (xi eta : K (e i)) :
    jordanDualEquiv e U (coordinateFunctional (e i) xi eta) =
      match U i with
      | Sum.inl V => coordinateFunctional i (V.symm xi) (V.symm eta)
      | Sum.inr V => coordinateFunctional i (V.symm eta) (V.symm xi) := by
  ext X
  rw [jordanDualEquiv_apply, coordinateFunctional_apply, jordanEquiv_apply_apply]
  rcases hU : U i with V | V
  · obtain ⟨x, rfl⟩ := V.surjective xi
    obtain ⟨y, rfl⟩ := V.surjective eta
    simp only [LinearIsometryEquiv.operatorJordan, LinearIsometryEquiv.operatorCongr_apply,
      V.symm_apply_apply, V.inner_map_map, coordinateFunctional_apply]
  · obtain ⟨x, rfl⟩ := V.surjective xi
    obtain ⟨y, rfl⟩ := V.surjective eta
    simp only [LinearIsometryEquiv.operatorJordan, LinearIsometryEquiv.operatorJordanConj_apply,
      V.symm_apply_apply, V.inner_map_map_conj, coordinateFunctional_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
    exact inner_conj_symm _ _

/-- The actual inverse pullback sends each generator to a generator. -/
theorem jordanDualEquiv_symm_coordinateFunctional (i : ι) (xi eta : H i) :
    (jordanDualEquiv e U).symm (coordinateFunctional i xi eta) =
      match U i with
      | Sum.inl V => coordinateFunctional (e i) (V xi) (V eta)
      | Sum.inr V => coordinateFunctional (e i) (V eta) (V xi) := by
  apply (jordanDualEquiv e U).injective
  rw [(jordanDualEquiv e U).apply_symm_apply]
  rcases hU : U i with V | V <;>
    simp only [jordanDualEquiv_coordinateFunctional, hU, V.symm_apply_apply]

/-- Pullback sends the whole closed span into the whole closed span. -/
theorem jordanDualEquiv_mem_predual {f : StrongDual ℂ (OperatorBoundedProduct K)}
    (hf : f ∈ predual K) : jordanDualEquiv e U f ∈ predual H := by
  let Q := (predual H).comap (jordanDualEquiv e U).toLinearEquiv.toLinearMap
  have hQclosed : IsClosed (Q : Set (StrongDual ℂ (OperatorBoundedProduct K))) :=
    isClosed_predual.preimage (jordanDualEquiv e U).continuous
  have hgen : coordinateFunctionals K ⊆ Q := by
    rintro f ⟨j, xi, eta, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    change jordanDualEquiv e U (coordinateFunctional (e i) xi eta) ∈ predual H
    rw [jordanDualEquiv_coordinateFunctional]
    rcases U i with V | V <;> exact coordinateFunctional_mem_predual _ _ _
  exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hQclosed) hf

/-- The inverse uses the same actual inverse, on the whole closed span. -/
theorem jordanDualEquiv_symm_mem_predual {f : StrongDual ℂ (OperatorBoundedProduct H)}
    (hf : f ∈ predual H) : (jordanDualEquiv e U).symm f ∈ predual K := by
  let Q := (predual K).comap (jordanDualEquiv e U).symm.toLinearEquiv.toLinearMap
  have hQclosed : IsClosed (Q : Set (StrongDual ℂ (OperatorBoundedProduct H))) :=
    isClosed_predual.preimage (jordanDualEquiv e U).symm.continuous
  have hgen : coordinateFunctionals H ⊆ Q := by
    rintro f ⟨i, xi, eta, rfl⟩
    change (jordanDualEquiv e U).symm (coordinateFunctional i xi eta) ∈ predual K
    rw [jordanDualEquiv_symm_coordinateFunctional]
    rcases U i with V | V <;> exact coordinateFunctional_mem_predual _ _ _
  exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hQclosed) hf

/-- The actual preadjoint.  Its range is the entire concrete predual and its
inverse is the restriction of the inverse pullback, not a fresh choice. -/
def jordanPreadjoint : predual K ≃ₗᵢ[ℂ] predual H where
  toLinearEquiv :=
    { toFun := fun f => ⟨jordanDualEquiv e U f.val, jordanDualEquiv_mem_predual e U f.property⟩
      invFun := fun g =>
        ⟨(jordanDualEquiv e U).symm g.val, jordanDualEquiv_symm_mem_predual e U g.property⟩
      left_inv := fun f => Subtype.ext ((jordanDualEquiv e U).symm_apply_apply f.val)
      right_inv := fun g => Subtype.ext ((jordanDualEquiv e U).apply_symm_apply g.val)
      map_add' := fun f g => Subtype.ext (map_add (jordanDualEquiv e U) f.val g.val)
      map_smul' := fun c f => Subtype.ext (map_smul (jordanDualEquiv e U) c f.val) }
  norm_map' := fun f => (jordanDualEquiv e U).norm_map f.val

@[simp]
theorem jordanPreadjoint_pairing (f : predual K) (X : OperatorBoundedProduct H) :
    (jordanPreadjoint e U f).val X = f.val (jordanEquiv e U X) := rfl

@[simp]
theorem jordanPreadjoint_symm_pairing (g : predual H) (Y : OperatorBoundedProduct K) :
    ((jordanPreadjoint e U).symm g).val Y = g.val ((jordanEquiv e U).symm Y) := rfl

theorem jordanPreadjoint_range : Set.range (jordanPreadjoint e U) = Set.univ :=
  Set.range_eq_univ.mpr (jordanPreadjoint e U).surjective

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false
set_option backward.synthInstance.canonInstances false

/-- The forward Jordan map on the existing weak duals of the concrete
preduals.  Both continuity proofs come from the actual preadjoint. -/
def jordanWeakStarEquiv : WeakDual ℂ (predual H) ≃ₜ WeakDual ℂ (predual K) :=
  LinearIsometryEquiv.weakDualCongr (E := predual K) (F := predual H) (jordanPreadjoint e U)

/-- The weak-star map is the same Jordan map in the proved dual realization. -/
theorem jordanWeakStarEquiv_same_map (X : OperatorBoundedProduct H) :
    jordanWeakStarEquiv e U (StrongDual.toWeakDual (predualEquiv X)) =
      StrongDual.toWeakDual (predualEquiv (jordanEquiv e U X)) := by
  apply WeakDual.toStrongDual.injective
  ext f
  rfl

/-- The inverse weak-star map is the same inverse Jordan map. -/
theorem jordanWeakStarEquiv_same_inverse (Y : OperatorBoundedProduct K) :
    (jordanWeakStarEquiv e U).symm (StrongDual.toWeakDual (predualEquiv Y)) =
      StrongDual.toWeakDual (predualEquiv ((jordanEquiv e U).symm Y)) := by
  apply WeakDual.toStrongDual.injective
  ext f
  rfl

/-- Continuity is on actual weak duals, not the norm topology or coordinate WOT. -/
theorem continuous_jordanWeakStarEquiv : Continuous (jordanWeakStarEquiv e U) :=
  (jordanWeakStarEquiv e U).continuous

theorem continuous_jordanWeakStarEquiv_symm : Continuous (jordanWeakStarEquiv e U).symm :=
  (jordanWeakStarEquiv e U).symm.continuous

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
