/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionProbability
import MathlibAnnex.Analysis.InnerProductSpace.ConjLinearIsometry
import Mathlib.Tactic

/-!
# Uniqueness of the unitary/antiunitary ray type

The obstruction uses the four vectors `e₀`, `e₁`, `e₀ + e₁`, and
`e₀ + I • e₁`. It therefore includes complex dimension two and requires no
rank-three projective theorem. An explicit orthonormal pair records the exact
noncommutative-dimensional hypothesis; no statement is made in dimension one.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v

namespace Projectivization

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Projectivize any specified semilinear isometric equivalence, with its
actual inverse rather than a separately chosen inverse ray action. -/
def ofSemilinearIsometryEquiv {σ σ' : ℂ →+* ℂ}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (U : H ≃ₛₗᵢ[σ] K) : ℙ ℂ H ≃ ℙ ℂ K where
  toFun := Projectivization.map U.toLinearEquiv.toLinearMap U.injective
  invFun := Projectivization.map U.symm.toLinearEquiv.toLinearMap U.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h x hx =>
      simp only [Projectivization.map_mk]
      change mk ℂ (U.symm (U x)) _ = mk ℂ x hx
      simp only [U.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with
    | h x hx =>
      simp only [Projectivization.map_mk]
      change mk ℂ (U (U.symm x)) _ = mk ℂ x hx
      simp only [U.apply_symm_apply]

@[simp] theorem ofSemilinearIsometryEquiv_apply {σ σ' : ℂ →+* ℂ}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (U : H ≃ₛₗᵢ[σ] K) (p : ℙ ℂ H) :
    ofSemilinearIsometryEquiv U p =
      Projectivization.map U.toLinearEquiv.toLinearMap U.injective p := rfl

private theorem pair_add_smul_ne_zero (e : Fin 2 → H) (he : Orthonormal ℂ e) (c : ℂ) :
    e 0 + c • e 1 ≠ 0 := by
  intro h
  have hi := congrArg (fun z => inner ℂ (e 0) z) h
  simpa [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp he, he.ne_zero] using hi

/-- No antiunitary can send every nonzero vector into its own complex line
once an orthonormal pair exists. The scalar is allowed to depend on the vector. -/
theorem not_conjLinearIsometryEquiv_pointwise_proportional
    (e : Fin 2 → H) (he : Orthonormal ℂ e) (W : H ≃ₗᵢ⋆[ℂ] H) :
    ¬ (∀ x : H, x ≠ 0 → ∃ c : ℂ, W x = c • x) := by
  intro h
  obtain ⟨a, ha⟩ := h (e 0) (he.ne_zero 0)
  obtain ⟨b, hb⟩ := h (e 1) (he.ne_zero 1)
  obtain ⟨c, hc⟩ := h (e 0 + e 1)
    (by simpa using pair_add_smul_ne_zero e he (1 : ℂ))
  obtain ⟨d, hd⟩ := h (e 0 + Complex.I • e 1)
    (pair_add_smul_ne_zero e he Complex.I)
  have hac : a = c := by
    have h₀ := congrArg (fun z => inner ℂ (e 0) z) hc
    simpa [map_add, ha, hb, smul_add, inner_add_right, inner_smul_right,
      orthonormal_iff_ite.mp he, he.ne_zero] using h₀
  have hbc : b = c := by
    have h₁ := congrArg (fun z => inner ℂ (e 1) z) hc
    simpa [map_add, ha, hb, smul_add, inner_add_right, inner_smul_right,
      orthonormal_iff_ite.mp he, he.ne_zero] using h₁
  have had : a = d := by
    have h₀ := congrArg (fun z => inner ℂ (e 0) z) hd
    simp only [map_add, map_smulₛₗ W, starRingEnd_apply, ha, hb, smul_add,
      smul_smul, inner_add_right, inner_smul_right, orthonormal_iff_ite.mp he] at h₀
    simpa [he.ne_zero] using h₀
  have hphase : -Complex.I * b = d * Complex.I := by
    have h₁ := congrArg (fun z => inner ℂ (e 1) z) hd
    simp only [map_add, map_smulₛₗ W, starRingEnd_apply, ha, hb, smul_add,
      smul_smul, inner_add_right, inner_smul_right, orthonormal_iff_ite.mp he] at h₁
    simpa [he.ne_zero] using h₁
  have ha0 : a ≠ 0 := by
    intro hzero
    have hw : W (e 0) = W 0 := by simpa [hzero] using ha
    exact he.ne_zero 0 (W.injective hw)
  have hba : b = a := hbc.trans hac.symm
  rw [hba, ← had] at hphase
  have hzero : (2 * Complex.I) * a = 0 := by linear_combination -hphase
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ha0) hzero

/-- An antiunitary cannot fix every projective point in complex dimension at
least two. Completeness and finite dimensionality are unnecessary. -/
theorem not_conjLinearIsometryEquiv_fixes_all_rays
    (e : Fin 2 → H) (he : Orthonormal ℂ e) (W : H ≃ₗᵢ⋆[ℂ] H) :
    ¬ (∀ p : ℙ ℂ H,
      Projectivization.map W.toLinearEquiv.toLinearMap W.injective p = p) := by
  intro h
  apply not_conjLinearIsometryEquiv_pointwise_proportional e he W
  intro x hx
  have hxW : W x ≠ 0 := by simpa only [map_zero] using W.injective.ne hx
  have hxray := h (Projectivization.mk ℂ x hx)
  rw [Projectivization.map_mk] at hxray
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (W x) x hxW hx).1 hxray
  exact ⟨c, hc.symm⟩

/-- The same ray action cannot have both a unitary and an antiunitary
implementation. The Hilbert spaces have independent universes. -/
theorem linear_conj_projective_actions_ne
    (e : Fin 2 → H) (he : Orthonormal ℂ e)
    (U : H ≃ₗᵢ[ℂ] K) (V : H ≃ₗᵢ⋆[ℂ] K) :
    Projectivization.map U.toLinearEquiv.toLinearMap U.injective ≠
      Projectivization.map V.toLinearEquiv.toLinearMap V.injective := by
  intro hUV
  let W : H ≃ₗᵢ⋆[ℂ] H := V.trans U.symm
  apply not_conjLinearIsometryEquiv_pointwise_proportional e he W
  intro x hx
  have hUx : U x ≠ 0 := by simpa only [map_zero] using U.injective.ne hx
  have hVx : V x ≠ 0 := by simpa only [map_zero] using V.injective.ne hx
  have h := congrFun hUV (Projectivization.mk ℂ x hx)
  simp only [Projectivization.map_mk] at h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (V x) (U x) hVx hUx).1 h.symm
  refine ⟨c, ?_⟩
  change U.symm (V x) = c • x
  rw [← hc, U.symm.map_smul, U.symm_apply_apply]

/-- Two orthonormal vectors determine different rays. -/
theorem mk_orthonormal_pair_ne (e : Fin 2 → H) (he : Orthonormal ℂ e) :
    Projectivization.mk ℂ (e 0) (he.ne_zero 0) ≠
      Projectivization.mk ℂ (e 1) (he.ne_zero 1) := by
  intro h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
  have hi := congrArg (fun z => inner ℂ (e 0) z) hc
  simpa [inner_smul_right, orthonormal_iff_ite.mp he, he.1] using hi

/-- The orthonormal-pair hypothesis supplies the nontriviality needed for
ruling-orientation uniqueness, without adding a global typeclass assumption. -/
theorem nontrivial_of_orthonormal_pair (e : Fin 2 → H) (he : Orthonormal ℂ e) :
    Nontrivial (ℙ ℂ H) :=
  ⟨⟨_, _, mk_orthonormal_pair_ne e he⟩⟩

end Projectivization

namespace Equiv

universe a b c d

/-- With a nontrivial first ruling, an invertible direct product action can
never equal an invertible swapped action. This is purely set-theoretic. -/
theorem direct_product_action_ne_swapped
    {P : Type a} {Q : Type b} {R : Type c} {S : Type d}
    [Nontrivial P] [Nonempty Q]
    (f : P ≃ R) (g : Q ≃ S) (f' : Q ≃ R) (g' : P ≃ S) :
    (fun p : P × Q => (f p.1, g p.2)) ≠
      (fun p : P × Q => (f' p.2, g' p.1)) := by
  intro h
  obtain ⟨p₀, p₁, hp⟩ := exists_pair_ne P
  obtain ⟨q⟩ := ‹Nonempty Q›
  have h₀ := congrArg Prod.fst (congrFun h (p₀, q))
  have h₁ := congrArg Prod.fst (congrFun h (p₁, q))
  exact hp (f.injective (h₀.trans h₁.symm))

end Equiv
