/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.WignerSemilinear

/-!
# The zero-, one- and two-dimensional branches of Wigner's theorem

The rank-two argument is independent of the rank-three fundamental theorem.
The actual normalized pencil fixes one. Transition values determine its real
part and the common choice of the sign of its imaginary part. This determines
the action on every affine ray; the omitted anchor-zero ray is checked separately.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization.Wigner

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

local instance lowDimensionRingHomInvPair (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance lowDimensionRingHomInvPairSymm (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- Every ray of a two-coordinate basis is either in its anchor chart or is
the other basis ray. No projective-line surjectivity is assumed here. -/
theorem semilinear_map_eq_of_two_basis
    (e : ℙ ℂ H ≃ ℙ ℂ K) (b : Module.Basis (Fin 2) ℂ H)
    (c : Module.Basis (Fin 2) ℂ K) (σ : ℂ ≃+* ℂ)
    (hbc : ∀ i, e (mk ℂ (b i) (b.ne_zero i)) = mk ℂ (c i) (c.ne_zero i))
    (hp : ∀ z : ℂ, e (Projectivization.basisPencilPoint b 0 1 (by decide) z) =
      Projectivization.basisPencilPoint c 0 1 (by decide) (σ z)) :
    Projectivization.map (b.semilinearEquiv c σ).toLinearMap
      (b.semilinearEquiv c σ).injective = e := by
  classical
  let U := b.semilinearEquiv c σ
  funext p
  induction p using Projectivization.ind with
  | h x hx =>
    have hcoords : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
      apply b.repr.injective
      ext i
      fin_cases i <;> simp
    by_cases ha : b.repr x 0 = 0
    · have hxray : mk ℂ x hx = mk ℂ (b 1) (b.ne_zero 1) := by
        apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
        refine ⟨b.repr x 1, ?_⟩
        simpa only [ha, zero_smul, zero_add] using hcoords.symm
      rw [hxray, Projectivization.map_mk]
      simpa only [U, LinearEquiv.coe_coe, Module.Basis.semilinearEquiv_apply_basis] using! (hbc 1).symm
    · let z : ℂ := b.repr x 1 / b.repr x 0
      have haz : b.repr x 0 * z = b.repr x 1 := by
        dsimp [z]
        field_simp [ha]
      have hxray : mk ℂ x hx = Projectivization.basisPencilPoint b 0 1 (by decide) z := by
        apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
        refine ⟨b.repr x 0, ?_⟩
        simpa only [smul_add, smul_smul, haz] using hcoords.symm
      rw [hxray]
      rw [hp]
      simp only [Projectivization.basisPencilPoint, Projectivization.map_mk,
        U, map_add, map_smulₛₗ, LinearEquiv.coe_coe,
        Module.Basis.semilinearEquiv_apply_basis] <;> rfl

/-- Rank two: the chosen target basis is phase-normalized using the image of
the actual `e₀+e₁` ray, then the scalar pencil is determined by transition values. -/
theorem unitary_or_antiunitary_of_two_basis
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (b : OrthonormalBasis (Fin 2) ℂ H) :
    (∃ U : H ≃ₗᵢ[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e) := by
  classical
  let hf := finite_span_iff e he
  let c : Module.Basis (Fin 2) ℂ K :=
    Projectivization.normalizedBasisOfFiniteSpan e hf b.toBasis 0
  have hbc (i : Fin 2) : e (mk ℂ (b i) (b.toBasis.ne_zero i)) =
      mk ℂ (c i) (c.ne_zero i) :=
    Projectivization.image_mk_normalizedBasisOfFiniteSpan e hf b.toBasis 0 i
  let s : ℂ → ℂ := Projectivization.pencilScalar e b.toBasis c 0 1 (by decide)
  have h1 : s 1 = 1 :=
    Projectivization.pencilScalar_one_normalizedBasisOfFiniteSpan e hf b.toBasis 0 1 (by decide)
  have hp (z : ℂ) : e (Projectivization.basisPencilPoint b.toBasis 0 1 (by decide) z) =
      Projectivization.basisPencilPoint c 0 1 (by decide) (s z) :=
    Projectivization.image_basisPencilPoint e hf b.toBasis c hbc 0 1 (by decide) z
  have hb01 : inner ℂ (b 0) (b 1) = 0 := b.inner_eq_zero (by decide)
  have hc01 : inner ℂ (c 0) (c 1) = 0 := by
    have h := he (mk ℂ (b 0) (b.toBasis.ne_zero 0)) (mk ℂ (b 1) (b.toBasis.ne_zero 1))
    rw [hbc, hbc] at h
    apply (transitionProbability_mk_eq_zero_iff _ _ _ _).mp
    rw [h]
    exact (transitionProbability_mk_eq_zero_iff _ _ _ _).mpr hb01
  have hcn : ‖c 0‖ = ‖c 1‖ := by
    have h := he (mk ℂ (b 0) (b.toBasis.ne_zero 0))
      (Projectivization.basisPencilPoint b.toBasis 0 1 (by decide) 1)
    rw [hbc, hp, h1] at h
    change transitionProbability (mk ℂ (c 0) _) (mk ℂ (c 0 + (1 : ℂ) • c 1) _) =
      transitionProbability (mk ℂ (b 0) _) (mk ℂ (b 0 + (1 : ℂ) • b 1) _) at h
    erw [transition_orthogonal_pencil _ _ (c.ne_zero 0) hc01,
      transition_orthogonal_pencil _ _ (show b 0 ≠ 0 from b.toBasis.ne_zero 0) hb01] at h
    simp only [norm_one, one_pow, one_mul, b.norm_eq_one] at h
    have hd : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 ≠ 0 := by
      have hc0 := norm_pos_iff.mpr (c.ne_zero 0)
      positivity
    have hs := (div_eq_div_iff hd (by norm_num : (1 : ℝ) + 1 ≠ 0)).mp h
    nlinarith [norm_nonneg (c 0), norm_nonneg (c 1)]
  have hsn (z : ℂ) : ‖s z‖ = ‖z‖ := by
    have h := he (mk ℂ (b 0) (b.toBasis.ne_zero 0))
      (Projectivization.basisPencilPoint b.toBasis 0 1 (by decide) z)
    rw [hbc, hp] at h
    change transitionProbability (mk ℂ (c 0) _) (mk ℂ (c 0 + s z • c 1) _) =
      transitionProbability (mk ℂ (b 0) _) (mk ℂ (b 0 + z • b 1) _) at h
    erw [transition_orthogonal_pencil_of_norm_eq _ _ (c.ne_zero 0) hc01 hcn,
      transition_orthogonal_pencil_of_norm_eq _ _ (show b 0 ≠ 0 from b.toBasis.ne_zero 0) hb01
        (by rw [b.norm_eq_one, b.norm_eq_one])] at h
    have hs : 1 + ‖s z‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
      simpa only [one_div, inv_inj] using h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith
  have hsp (z w : ℂ) : ‖1 + star (s z) * s w‖ = ‖1 + star z * w‖ := by
    have h := he (Projectivization.basisPencilPoint b.toBasis 0 1 (by decide) z)
      (Projectivization.basisPencilPoint b.toBasis 0 1 (by decide) w)
    rw [hp, hp] at h
    change transitionProbability (mk ℂ (c 0 + s z • c 1) _) (mk ℂ (c 0 + s w • c 1) _) =
      transitionProbability (mk ℂ (b 0 + z • b 1) _) (mk ℂ (b 0 + w • b 1) _) at h
    erw [transition_orthogonal_pencils _ _ (c.ne_zero 0) hc01 hcn,
      transition_orthogonal_pencils _ _ (show b 0 ≠ 0 from b.toBasis.ne_zero 0) hb01
        (by rw [b.norm_eq_one, b.norm_eq_one]), hsn, hsn] at h
    have hd : ((1 : ℝ) + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) ≠ 0 := by positivity
    have hs := (div_eq_div_iff hd hd).mp h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact mul_right_cancel₀ hd hs
  rcases scalar_pencil_rigidity s h1 hsn hsp with hid | hconj
  · let σ : ℂ ≃+* ℂ := RingEquiv.refl ℂ
    let U := b.toBasis.semilinearEquiv c σ
    have hU : Projectivization.map U.toLinearMap U.injective = e :=
      semilinear_map_eq_of_two_basis e b.toBasis c σ hbc (by
        intro z
        simpa only [hid, σ, RingEquiv.refl_apply] using hp z)
    exact unitary_or_antiunitary_of_semilinear e he σ U hU
      (fun z => rfl) (b 0) (b.norm_eq_one 0)
  · let σ : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv
    let U := b.toBasis.semilinearEquiv c σ
    have hU : Projectivization.map U.toLinearMap U.injective = e :=
      semilinear_map_eq_of_two_basis e b.toBasis c σ hbc (by
        intro z
        simpa only [hconj, σ, Complex.conjAe_coe, Complex.star_def] using! hp z)
    exact unitary_or_antiunitary_of_semilinear e he σ U hU
      (fun z => by simpa only [σ, Complex.conjAe_coe, Complex.star_def] using! norm_star z)
      (b 0) (b.norm_eq_one 0)

/-- The one-dimensional branch explicitly uses the actual source and target
bases. All rays are the single basis ray. -/
theorem unitary_of_one_basis
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (b : OrthonormalBasis (Fin 1) ℂ H) :
    ∃ U : H ≃ₗᵢ[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e := by
  classical
  let hf := finite_span_iff e he
  let c := Projectivization.basisOfFiniteSpan e hf b.toBasis
  let d : Module.Basis (Fin 1) ℂ K := c.unitsSMul fun _ =>
    Units.mk0 (‖c 0‖⁻¹ : ℂ) (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (c.ne_zero 0)))
  have hd0 : ‖d 0‖ = 1 := by
    simpa only [d, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0] using!
      norm_smul_inv_norm (𝕜 := ℂ) (c.ne_zero 0)
  have hd : Orthonormal ℂ d := by
    rw [orthonormal_subsingleton_iff]
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using hd0
  let U : H ≃ₗᵢ[ℂ] K :=
    Orthonormal.equiv (v := b.toBasis) (v' := d) b.orthonormal hd (Equiv.refl (Fin 1))
  have hdc : mk ℂ (d 0) (d.ne_zero 0) = mk ℂ (c 0) (c.ne_zero 0) := by
    apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨(‖c 0‖⁻¹ : ℂ), by simp only [d, Module.Basis.unitsSMul_apply,
      Units.smul_def, Units.val_mk0]⟩
  refine ⟨U, ?_⟩
  funext p
  induction p using Projectivization.ind with
  | h x hx =>
    have hx0 : b.toBasis.repr x 0 • b 0 = x := by
      apply b.toBasis.repr.injective
      apply Finsupp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    have hxray : mk ℂ x hx = mk ℂ (b 0) (b.toBasis.ne_zero 0) :=
      (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨b.toBasis.repr x 0, hx0⟩
    erw [hxray, Projectivization.map_mk]
    have hUb : U (b 0) = d 0 := by
      exact Orthonormal.equiv_apply (v := b.toBasis) (v' := d) b.orthonormal hd
        (Equiv.refl (Fin 1)) 0
    simpa only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hUb, hdc]
      using! Projectivization.mk_basisOfFiniteSpan e hf b.toBasis 0

/-- The zero-dimensional branch has empty projective spaces and an actual
linear isometry of their zero vector spaces. -/
theorem unitary_of_zero_basis
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (b : Module.Basis (Fin 0) ℂ H) :
    ∃ U : H ≃ₗᵢ[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e := by
  classical
  let c := Projectivization.basisOfFiniteSpan e (finite_span_iff e he) b
  have hx0 (x : H) : x = 0 := by
    apply b.repr.injective
    ext i
    exact Fin.elim0 i
  let L := b.equiv c (Equiv.refl (Fin 0))
  let U : H ≃ₗᵢ[ℂ] K := { L with norm_map' := fun x => by simp [hx0 x] }
  refine ⟨U, ?_⟩
  funext p
  exact (p.rep_nonzero (hx0 p.rep)).elim

end Projectivization.Wigner
