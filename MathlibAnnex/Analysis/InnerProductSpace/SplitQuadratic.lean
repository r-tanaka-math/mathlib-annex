/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Normalized actions preserving a split quadratic form

A real linear equivalence preserving `‖x‖² - ‖y‖²` acts on the product of unit
spheres by a common positive normalization. The inverse and composition use
the same linear maps. No dimension or nontriviality premise is required.
-/

set_option autoImplicit false
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual product of the two norm-one spheres. -/
abbrev UnitSpherePair (E : Type u) [NormedAddCommGroup E] :=
  {x : E // ‖x‖ = 1} × {y : E // ‖y‖ = 1}

namespace UnitSpherePair

def toVector (p : UnitSpherePair E) : E × E := (p.1.val, p.2.val)

theorem toVector_injective : Function.Injective (toVector (E := E)) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))

theorem toVector_ne_zero (p : UnitSpherePair E) : p.toVector ≠ 0 := by
  intro h
  have hx : p.1.val = 0 := congrArg Prod.fst h
  have hn := p.1.property
  rw [hx, norm_zero] at hn
  exact zero_ne_one hn

theorem norm_fst_pos {p : E × E} (hp : ‖p.1‖ = ‖p.2‖) (hp0 : p ≠ 0) :
    0 < ‖p.1‖ := by
  apply norm_pos_iff.mpr
  intro hx
  have hy : p.2 = 0 := norm_eq_zero.mp (by simpa [hx] using hp.symm)
  exact hp0 (Prod.ext hx hy)

/-- Positive normalization of a nonzero balanced vector. -/
def normalize (p : E × E) (hp : ‖p.1‖ = ‖p.2‖) (hp0 : p ≠ 0) :
    UnitSpherePair E := by
  have hn := norm_fst_pos hp hp0
  refine (⟨‖p.1‖⁻¹ • p.1, ?_⟩, ⟨‖p.1‖⁻¹ • p.2, ?_⟩)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      ← hp, inv_mul_cancel₀ hn.ne']

@[simp]
theorem normalize_toVector (p : E × E) (hp : ‖p.1‖ = ‖p.2‖) (hp0 : p ≠ 0) :
    (normalize p hp hp0).toVector = ‖p.1‖⁻¹ • p := rfl

@[simp]
theorem normalize_unit (p : UnitSpherePair E)
    (hp : ‖p.toVector.1‖ = ‖p.toVector.2‖) (hp0 : p.toVector ≠ 0) :
    normalize p.toVector hp hp0 = p := by
  apply toVector_injective
  simp only [normalize_toVector]
  change ‖p.1.val‖⁻¹ • p.toVector = p.toVector
  simp only [p.1.property, inv_one, one_smul]

/-- A positive scalar introduced by an earlier normalization cancels exactly. -/
theorem normalize_smul_pos (p : E × E) (hp : ‖p.1‖ = ‖p.2‖) (hp0 : p ≠ 0)
    (c : ℝ) (hc : 0 < c)
    (hcp : ‖(c • p).1‖ = ‖(c • p).2‖) (hcp0 : c • p ≠ 0) :
    normalize (c • p) hcp hcp0 = normalize p hp hp0 := by
  apply toVector_injective
  rw [normalize_toVector, normalize_toVector, smul_smul]
  have hn := norm_fst_pos hp hp0
  change ((‖c • p.1‖)⁻¹ * c) • p = ‖p.1‖⁻¹ • p
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  congr 1
  field_simp [hc.ne', hn.ne']

def antipode (p : UnitSpherePair E) : UnitSpherePair E :=
  (⟨-p.1.val, by simpa only [norm_neg] using p.1.property⟩,
   ⟨-p.2.val, by simpa only [norm_neg] using p.2.property⟩)

@[simp]
theorem antipode_toVector (p : UnitSpherePair E) : p.antipode.toVector = -p.toVector := rfl

@[simp]
theorem antipode_antipode (p : UnitSpherePair E) : p.antipode.antipode = p := by
  apply toVector_injective
  simp only [antipode_toVector, neg_neg]

theorem normalize_neg (p : E × E) (hp : ‖p.1‖ = ‖p.2‖) (hp0 : p ≠ 0)
    (hneg : ‖(-p).1‖ = ‖(-p).2‖) (hneg0 : -p ≠ 0) :
    normalize (-p) hneg hneg0 = (normalize p hp hp0).antipode := by
  apply toVector_injective
  simp only [normalize_toVector, antipode_toVector]
  change ‖-p.1‖⁻¹ • (-p) = -(‖p.1‖⁻¹ • p)
  rw [norm_neg, smul_neg]

end UnitSpherePair

/-- A linear symmetry of the split norm-square form. -/
structure SplitQuadraticIsometry (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toLinearEquiv : (E × E) ≃ₗ[ℝ] (E × E)
  norm_sq_sub_norm_sq' : ∀ p,
    ‖(toLinearEquiv p).1‖ ^ 2 - ‖(toLinearEquiv p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2

namespace SplitQuadraticIsometry

@[ext]
theorem ext {L M : SplitQuadraticIsometry E}
    (h : L.toLinearEquiv = M.toLinearEquiv) : L = M := by
  cases L
  cases M
  cases h
  rfl

def refl (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SplitQuadraticIsometry E := ⟨LinearEquiv.refl ℝ (E × E), fun _ => rfl⟩

def symm (L : SplitQuadraticIsometry E) : SplitQuadraticIsometry E where
  toLinearEquiv := L.toLinearEquiv.symm
  norm_sq_sub_norm_sq' p := by
    simpa only [LinearEquiv.apply_symm_apply] using
      (L.norm_sq_sub_norm_sq' (L.toLinearEquiv.symm p)).symm

def trans (L M : SplitQuadraticIsometry E) : SplitQuadraticIsometry E where
  toLinearEquiv := L.toLinearEquiv.trans M.toLinearEquiv
  norm_sq_sub_norm_sq' p := by
    change ‖(M.toLinearEquiv (L.toLinearEquiv p)).1‖ ^ 2 -
      ‖(M.toLinearEquiv (L.toLinearEquiv p)).2‖ ^ 2 = _
    rw [M.norm_sq_sub_norm_sq', L.norm_sq_sub_norm_sq']

@[simp]
theorem trans_symm (L : SplitQuadraticIsometry E) : L.trans L.symm = refl E := by
  apply ext
  apply LinearEquiv.ext
  intro p
  exact L.toLinearEquiv.symm_apply_apply p

@[simp]
theorem symm_trans (L : SplitQuadraticIsometry E) : L.symm.trans L = refl E := by
  apply ext
  apply LinearEquiv.ext
  intro p
  exact L.toLinearEquiv.apply_symm_apply p

theorem balanced (L : SplitQuadraticIsometry E) (p : E × E)
    (hp : ‖p.1‖ = ‖p.2‖) :
    ‖(L.toLinearEquiv p).1‖ = ‖(L.toLinearEquiv p).2‖ := by
  have h := L.norm_sq_sub_norm_sq' p
  rw [hp, sub_self] at h
  nlinarith [norm_nonneg (L.toLinearEquiv p).1, norm_nonneg (L.toLinearEquiv p).2]

def mapSphere (L : SplitQuadraticIsometry E) (p : UnitSpherePair E) :
    UnitSpherePair E :=
  UnitSpherePair.normalize (L.toLinearEquiv p.toVector)
    (L.balanced p.toVector (p.1.property.trans p.2.property.symm))
    (by simpa only [map_zero] using L.toLinearEquiv.injective.ne p.toVector_ne_zero)

@[simp]
theorem mapSphere_toVector (L : SplitQuadraticIsometry E) (p : UnitSpherePair E) :
    (L.mapSphere p).toVector =
      ‖(L.toLinearEquiv p.toVector).1‖⁻¹ • L.toLinearEquiv p.toVector := rfl

theorem mapSphere_denominator_pos (L : SplitQuadraticIsometry E) (p : UnitSpherePair E) :
    0 < ‖(L.toLinearEquiv p.toVector).1‖ :=
  UnitSpherePair.norm_fst_pos
    (L.balanced p.toVector (p.1.property.trans p.2.property.symm))
    (by simpa only [map_zero] using L.toLinearEquiv.injective.ne p.toVector_ne_zero)

@[simp]
theorem mapSphere_refl (p : UnitSpherePair E) : (refl E).mapSphere p = p := by
  exact UnitSpherePair.normalize_unit p _ _

/-- Composition is literal composition of the original linear symmetries. -/
theorem mapSphere_trans (L M : SplitQuadraticIsometry E) (p : UnitSpherePair E) :
    (L.trans M).mapSphere p = M.mapSphere (L.mapSphere p) := by
  have hscale : M.toLinearEquiv (L.mapSphere p).toVector =
      ‖(L.toLinearEquiv p.toVector).1‖⁻¹ •
        M.toLinearEquiv (L.toLinearEquiv p.toVector) := by
    rw [mapSphere_toVector, map_smul]
  change UnitSpherePair.normalize (M.toLinearEquiv (L.toLinearEquiv p.toVector)) _ _ =
    UnitSpherePair.normalize (M.toLinearEquiv (L.mapSphere p).toVector) _ _
  simp only [hscale]
  symm
  exact UnitSpherePair.normalize_smul_pos _ _ _ _
    (inv_pos.mpr (L.mapSphere_denominator_pos p)) _ _

/-- The normalized bijection and its actual inverse. -/
def sphereEquiv (L : SplitQuadraticIsometry E) : UnitSpherePair E ≃ UnitSpherePair E where
  toFun := L.mapSphere
  invFun := L.symm.mapSphere
  left_inv p := by rw [← mapSphere_trans, trans_symm, mapSphere_refl]
  right_inv p := by rw [← mapSphere_trans, symm_trans, mapSphere_refl]

@[simp]
theorem sphereEquiv_symm_apply (L : SplitQuadraticIsometry E) (p : UnitSpherePair E) :
    L.sphereEquiv.symm p = L.symm.mapSphere p := rfl

theorem mapSphere_antipode (L : SplitQuadraticIsometry E) (p : UnitSpherePair E) :
    L.mapSphere p.antipode = (L.mapSphere p).antipode := by
  change UnitSpherePair.normalize (L.toLinearEquiv p.antipode.toVector) _ _ = _
  simp only [UnitSpherePair.antipode_toVector, map_neg]
  exact UnitSpherePair.normalize_neg _ _ _ _ _

end SplitQuadraticIsometry
