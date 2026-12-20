/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.LinearAlgebra.Projectivization.Semilinear
import MathlibAnnex.LinearAlgebra.PointwiseScalar
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Real projective collineations and their exact inverse

The existing semilinear fundamental theorem is specialized to the real field.
`Real.ringHom_apply` eliminates the scalar automorphism without any continuity
assumption. The result implements the prescribed projective equivalence and
its inverse, and its linear implementer is unique up to a nonzero scalar.
The Grassmannian-to-projective incidence reconstruction is not an assumption
hidden in these declarations: finite-span preservation is displayed explicitly.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v w

namespace Projectivization

section Real

variable {V : Type u} {W : Type v}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem exists_real_linearEquiv_of_finite_span
    (e : ℙ ℝ V ≃ ℙ ℝ W)
    (he : ∀ (T : Set (ℙ ℝ V)), T.Finite → ∀ p,
      p ∈ Subspace.span T ↔ e p ∈ Subspace.span (e '' T))
    (hdim : 3 ≤ Module.rank ℝ V) :
    ∃ U : V ≃ₗ[ℝ] W, Projectivization.map U.toLinearMap U.injective = e := by
  obtain ⟨σ, U, hU⟩ := exists_map_eq_of_finite_span e he hdim
  have hσ : σ = RingEquiv.refl ℝ := by
    ext x
    exact Real.ringHom_apply σ x
  subst σ
  exact ⟨U, hU⟩

/-- The same linear map realizes `e`, and its actual inverse realizes `e.symm`. -/
theorem exists_real_linearEquiv_and_inverse_of_finite_span
    (e : ℙ ℝ V ≃ ℙ ℝ W)
    (he : ∀ (T : Set (ℙ ℝ V)), T.Finite → ∀ p,
      p ∈ Subspace.span T ↔ e p ∈ Subspace.span (e '' T))
    (hdim : 3 ≤ Module.rank ℝ V) :
    ∃ U : V ≃ₗ[ℝ] W,
      Projectivization.map U.toLinearMap U.injective = e ∧
      Projectivization.map U.symm.toLinearMap U.symm.injective = e.symm := by
  obtain ⟨U, hU⟩ := exists_real_linearEquiv_of_finite_span e he hdim
  refine ⟨U, hU, ?_⟩
  funext p
  apply e.injective
  rw [e.apply_symm_apply, ← hU]
  induction p using Projectivization.ind with
  | h w hw =>
    simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end Real

section Uniqueness

variable {K : Type w} [Field K]
variable {V : Type u} {W : Type v}
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Equality on all projective points forces one scalar on all vectors.
Nontriviality is derived from rank and is not a public typeclass assumption. -/
theorem linearEquiv_map_eq_iff_exists_ne_zero_smul
    (U V' : V ≃ₗ[K] W) (hdim : 1 < Module.rank K V) :
    Projectivization.map U.toLinearMap U.injective =
        Projectivization.map V'.toLinearMap V'.injective ↔
      ∃ c : K, c ≠ 0 ∧ ∀ x : V, U x = c • V' x := by
  classical
  letI : Nontrivial V := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hdim)
  constructor
  · intro hmap
    let f : V ≃ₗ[K] V := U.trans V'.symm
    have hf : ∀ x : V, ∃ c : K, f x = c • x := by
      intro x
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx]⟩
      have h := congrFun hmap (mk K x hx)
      rw [Projectivization.map_mk, Projectivization.map_mk] at h
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp h
      refine ⟨c, ?_⟩
      have h' := congrArg V'.symm hc
      simpa only [LinearEquiv.coe_coe, map_smul, LinearEquiv.symm_apply_apply] using! h'.symm
    obtain ⟨c, hc⟩ := AddMonoidHom.exists_eq_smul_of_forall_exists_smul
      f.toAddEquiv.toAddMonoidHom hdim hf
    have hc0 : c ≠ 0 := by
      intro hz
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      have hfx := hc x
      rw [hz, zero_smul] at hfx
      exact hx (f.injective (hfx.trans (map_zero f).symm))
    refine ⟨c, hc0, fun x => ?_⟩
    have h := congrArg V' (hc x)
    change V' (V'.symm (U x)) = V' (c • x) at h
    simpa only [LinearEquiv.apply_symm_apply, map_smul] using h
  · rintro ⟨c, hc, h⟩
    funext p
    induction p using Projectivization.ind with
    | h x hx =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, (h x).symm⟩

end Uniqueness
end Projectivization
