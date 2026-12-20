/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.StarAlgHom
import MathlibAnnex.LinearAlgebra.PointwiseScalar

/-!
# One-dimensional nonunital C⋆-algebras

A nonzero complex C⋆-algebra of rank at most one is actually star-algebra
isomorphic to `ℂ`. No unit is supplied as a premise: a selfadjoint idempotent
spanning the algebra is constructed from a nonzero square `star x * x`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- A nonzero complex C⋆-algebra of rank at most one has a nonzero selfadjoint
idempotent which spans it. The idempotent is produced inside the algebra,
without adding a unitality hypothesis. -/
theorem exists_selfAdjoint_idempotent_generator_of_rank_le_one
    (hdim : Module.rank ℂ A ≤ 1) :
    ∃ e : A, e ≠ 0 ∧ star e = e ∧ e * e = e ∧
      ∀ a : A, ∃ c : ℂ, c • e = a := by
  obtain ⟨x, hx⟩ := (rank_le_one_iff (K := ℂ) (V := A)).mp hdim
  have hx0 : x ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    obtain ⟨c, hc⟩ := hx a
    exact ha (by simpa [hzero] using hc.symm)
  let p : A := star x * x
  have hp0 : p ≠ 0 := by
    intro hzero
    have hn : ‖x‖ * ‖x‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self]
      exact congrArg norm hzero |>.trans norm_zero
    rcases mul_eq_zero.mp hn with hn | hn
    · exact hx0 (norm_eq_zero.mp hn)
    · exact hx0 (norm_eq_zero.mp hn)
  have hpstar : star p = p := by simp [p, star_mul]
  obtain ⟨c, hc⟩ := hx p
  have hc0 : c ≠ 0 := by
    intro hzero
    exact hp0 (by simpa [hzero] using hc.symm)
  have hpgen : ∀ a : A, ∃ r : ℂ, r • p = a := by
    intro a
    obtain ⟨r, hr⟩ := hx a
    refine ⟨r * c⁻¹, ?_⟩
    rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    exact hr
  obtain ⟨m, hm⟩ := hpgen (p * p)
  have hm0 : m ≠ 0 := by
    intro hzero
    have hpp : p * p = 0 := by simpa [hzero] using hm.symm
    have hn : ‖p‖ * ‖p‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hpstar, hpp, norm_zero]
    rcases mul_eq_zero.mp hn with hn | hn
    · exact hp0 (norm_eq_zero.mp hn)
    · exact hp0 (norm_eq_zero.mp hn)
  have hmstar : star m = m := by
    apply smul_left_injective ℂ hp0
    calc
      star m • p = star (m • p) := by rw [star_smul, hpstar]
      _ = star (p * p) := congrArg star hm
      _ = p * p := by rw [star_mul, hpstar]
      _ = m • p := hm.symm
  let e : A := m⁻¹ • p
  have he0 : e ≠ 0 := smul_ne_zero (inv_ne_zero hm0) hp0
  have hestar : star e = e := by
    dsimp [e]
    rw [star_smul, star_inv₀, hmstar, hpstar]
  have hee : e * e = e := by
    calc
      e * e = m⁻¹ • (m⁻¹ • (p * p)) := by
        simp only [e, smul_mul_assoc, mul_smul_comm]
      _ = m⁻¹ • p := by
        rw [← hm]
        simp only [smul_smul, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
      _ = e := rfl
  refine ⟨e, he0, hestar, hee, fun a => ?_⟩
  obtain ⟨r, hr⟩ := hpgen a
  refine ⟨r * m, ?_⟩
  simpa only [e, smul_smul, mul_assoc, mul_inv_cancel₀ hm0, mul_one] using hr

/-- The one-dimensional nonunital complex C⋆-algebra is `ℂ`, by an actual
star-algebra equivalence. The construction does not assume an existing unit. -/
theorem nonempty_starAlgEquiv_complex_of_rank_le_one
    (hdim : Module.rank ℂ A ≤ 1) : Nonempty (A ≃⋆ₐ[ℂ] ℂ) := by
  obtain ⟨e, he0, hestar, hee, hegen⟩ :=
    exists_selfAdjoint_idempotent_generator_of_rank_le_one hdim
  let f : ℂ →⋆ₙₐ[ℂ] A :=
    { toFun := fun c => c • e
      map_smul' := by
        intro c z
        simp only [smul_eq_mul, smul_smul, MonoidHom.id_apply]
      map_zero' := zero_smul ℂ e
      map_add' := fun c d => add_smul c d e
      map_mul' := by
        intro c d
        calc
          (c * d) • e = (c * d) • (e * e) := by rw [hee]
          _ = (c • e) * (d • e) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c d]
      map_star' := by
        intro c
        simp only [star_smul, hestar] }
  have hf : Function.Bijective f := by
    constructor
    · intro c d hcd
      exact smul_left_injective ℂ he0 hcd
    · exact hegen
  exact ⟨(StarAlgEquiv.ofBijective f hf).symm⟩

/-- The manuscript's exclusion `A ≄ ℂ` supplies the actual rank condition
needed by scalar-line rigidity. It is not silently replaced by that condition. -/
theorem one_lt_rank_of_not_nonempty_starAlgEquiv_complex
    (hA : ¬ Nonempty (A ≃⋆ₐ[ℂ] ℂ)) : 1 < Module.rank ℂ A := by
  apply lt_of_not_ge
  intro hdim
  exact hA (nonempty_starAlgEquiv_complex_of_rank_le_one hdim)

end CStarAlgebra
