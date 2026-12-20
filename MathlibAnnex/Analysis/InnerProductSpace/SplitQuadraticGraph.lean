/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.SplitQuadratic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Whole orthogonal graphs under normalized split quadratic symmetries

The first and second projections of a transformed orthogonal graph are
injective. In finite dimension this gives the new graph isometry, and the
normalized action carries the entire old unit-sphere graph onto the new one.
This is stronger than preservation of a two-point incidence relation.
Orientation of an orthogonal graph is a separate issue: this file does not
assert that an arbitrary split quadratic symmetry preserves determinant one.
-/

set_option autoImplicit false
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LinearIsometryEquiv

/-- The full graph on the actual unit spheres, including the empty sphere. -/
def sphereGraph (R : E ≃ₗᵢ[ℝ] E) : Set (UnitSpherePair E) :=
  {p | R p.1.val = p.2.val}

theorem normalize_mem_sphereGraph (R : E ≃ₗᵢ[ℝ] E)
    (v : E × E) (hv : ‖v.1‖ = ‖v.2‖) (hv0 : v ≠ 0)
    (hR : R v.1 = v.2) :
    UnitSpherePair.normalize v hv hv0 ∈ R.sphereGraph := by
  change R (‖v.1‖⁻¹ • v.1) = ‖v.1‖⁻¹ • v.2
  rw [map_smul, hR]

end LinearIsometryEquiv

namespace SplitQuadraticIsometry

def graphFst (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E where
  toFun x := (L.toLinearEquiv (x, R x)).1
  map_add' x y := by
    change (L.toLinearEquiv (x + y, R (x + y))).1 = _
    rw [map_add]
    change (L.toLinearEquiv ((x, R x) + (y, R y))).1 = _
    rw [map_add] <;> rfl
  map_smul' c x := by
    change (L.toLinearEquiv (c • x, R (c • x))).1 = _
    rw [map_smul]
    change (L.toLinearEquiv (c • (x, R x))).1 = _
    rw [map_smul] <;> rfl

def graphSnd (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E where
  toFun x := (L.toLinearEquiv (x, R x)).2
  map_add' x y := by
    change (L.toLinearEquiv (x + y, R (x + y))).2 = _
    rw [map_add]
    change (L.toLinearEquiv ((x, R x) + (y, R y))).2 = _
    rw [map_add] <;> rfl
  map_smul' c x := by
    change (L.toLinearEquiv (c • x, R (c • x))).2 = _
    rw [map_smul]
    change (L.toLinearEquiv (c • (x, R x))).2 = _
    rw [map_smul] <;> rfl

theorem norm_graphFst_eq_norm_graphSnd (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) : ‖L.graphFst R x‖ = ‖L.graphSnd R x‖ :=
  L.balanced (x, R x) (R.norm_map x).symm

theorem graphFst_eq_zero_iff (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) : L.graphFst R x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : L.graphSnd R x = 0 := norm_eq_zero.mp (by
      rw [← L.norm_graphFst_eq_norm_graphSnd R x, h, norm_zero])
    have hL : L.toLinearEquiv (x, R x) = L.toLinearEquiv 0 := by
      rw [map_zero]
      exact Prod.ext h hs
    exact congrArg Prod.fst (L.toLinearEquiv.injective hL)
  · intro h
    rw [h, map_zero]

theorem graphSnd_eq_zero_iff (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) : L.graphSnd R x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, ← L.norm_graphFst_eq_norm_graphSnd R x, norm_eq_zero,
    L.graphFst_eq_zero_iff]

theorem graphFst_injective (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) :
    Function.Injective (L.graphFst R) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (L.graphFst_eq_zero_iff R (x - y)).mp
  rw [map_sub, h, sub_self]

theorem graphSnd_injective (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) :
    Function.Injective (L.graphSnd R) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (L.graphSnd_eq_zero_iff R (x - y)).mp
  rw [map_sub, h, sub_self]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

def graphFstEquiv (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveEndo (L.graphFst R) (L.graphFst_injective R)

def graphSndEquiv (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveEndo (L.graphSnd R) (L.graphSnd_injective R)

@[simp]
theorem graphFstEquiv_apply (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) : L.graphFstEquiv R x = L.graphFst R x := rfl

@[simp]
theorem graphSndEquiv_apply (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) : L.graphSndEquiv R x = L.graphSnd R x := rfl

/-- The new orthogonal graph map, explicitly `B ∘ A⁻¹`. -/
def graphTransform (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (L.graphFstEquiv R).symm.trans (L.graphSndEquiv R)
  norm_map' x := by
    change ‖L.graphSnd R ((L.graphFstEquiv R).symm x)‖ = ‖x‖
    rw [← L.norm_graphFst_eq_norm_graphSnd R]
    change ‖L.graphFstEquiv R ((L.graphFstEquiv R).symm x)‖ = ‖x‖
    rw [LinearEquiv.apply_symm_apply]

theorem graphTransform_apply_graphFst (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    L.graphTransform R (L.graphFst R x) = L.graphSnd R x := by
  change L.graphSndEquiv R ((L.graphFstEquiv R).symm (L.graphFstEquiv R x)) = _
  rw [LinearEquiv.symm_apply_apply] <;> rfl

theorem apply_graphVector (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    L.toLinearEquiv (x, R x) =
      (L.graphFst R x, L.graphTransform R (L.graphFst R x)) := by
  rw [L.graphTransform_apply_graphFst] <;> rfl

theorem symm_apply_graphVector (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) (y : E) :
    L.toLinearEquiv.symm (y, L.graphTransform R y) =
      ((L.graphFstEquiv R).symm y, R ((L.graphFstEquiv R).symm y)) := by
  apply L.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, L.apply_graphVector]
  change (y, L.graphTransform R y) =
    (L.graphFstEquiv R ((L.graphFstEquiv R).symm y),
     L.graphTransform R (L.graphFstEquiv R ((L.graphFstEquiv R).symm y)))
  rw [LinearEquiv.apply_symm_apply]

theorem mapSphere_mem_graphTransform (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) {p : UnitSpherePair E} (hp : p ∈ R.sphereGraph) :
    L.mapSphere p ∈ (L.graphTransform R).sphereGraph := by
  apply LinearIsometryEquiv.normalize_mem_sphereGraph
  have hp' : p.toVector = (p.1.val, R p.1.val) := Prod.ext rfl hp.symm
  rw [hp', L.apply_graphVector]

theorem symm_mapSphere_mem_sphereGraph (L : SplitQuadraticIsometry E)
    (R : E ≃ₗᵢ[ℝ] E) {q : UnitSpherePair E}
    (hq : q ∈ (L.graphTransform R).sphereGraph) :
    L.symm.mapSphere q ∈ R.sphereGraph := by
  apply LinearIsometryEquiv.normalize_mem_sphereGraph
  have hq' : q.toVector = (q.1.val, L.graphTransform R q.1.val) :=
    Prod.ext rfl hq.symm
  change R (L.toLinearEquiv.symm q.toVector).1 = (L.toLinearEquiv.symm q.toVector).2
  rw [hq', L.symm_apply_graphVector]

/-- Equality of the full graphs, with the same inverse in the reverse inclusion. -/
theorem image_sphereGraph (L : SplitQuadraticIsometry E) (R : E ≃ₗᵢ[ℝ] E) :
    L.sphereEquiv '' R.sphereGraph = (L.graphTransform R).sphereGraph := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact L.mapSphere_mem_graphTransform R hp
  · intro hq
    exact ⟨L.sphereEquiv.symm q, L.symm_mapSphere_mem_sphereGraph R hq,
      L.sphereEquiv.apply_symm_apply q⟩

end FiniteDimensional
end SplitQuadraticIsometry
