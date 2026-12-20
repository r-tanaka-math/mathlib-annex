/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.Bidual
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.ClosedLeft
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The original algebra as an essential ideal of its native multipliers

These are statements about Mathlib's existing `DoubleCentralizer.coeHom`.
They give the actual closed left ideal and both ideal actions needed for
the multiplier-bidual recovery argument. They do not assert that an
arbitrary isomorphism of multiplier algebras preserves the original ideal.
-/

set_option autoImplicit false
noncomputable section

namespace DoubleCentralizer

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]

theorem coeHom_injective :
    Function.Injective (coeHom (𝕜 := ℂ) (A := A)) := by
  intro a b hab
  let z := a - b
  have hz : z * star z = 0 := by
    have h := congrArg (fun m : DoubleCentralizer ℂ A => m.fst (star z)) hab
    change a * star z = b * star z at h
    exact (sub_mul a b (star z)).trans (sub_eq_zero.mpr h)
  have hn : ‖z‖ * ‖z‖ = 0 := by
    calc
      ‖z‖ * ‖z‖ = ‖star (star z) * star z‖ := by
        rw [CStarRing.norm_star_mul_self, norm_star]
      _ = 0 := by rw [star_star, hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

theorem isometry_coeHom : Isometry (coeHom (𝕜 := ℂ) (A := A)) :=
  NonUnitalStarAlgHom.isometry _ coeHom_injective

@[simp]
theorem norm_coeHom (a : A) : ‖coeHom (𝕜 := ℂ) (A := A) a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ coeHom_injective a

theorem mul_coeHom (m : DoubleCentralizer ℂ A) (a : A) :
    m * coeHom (𝕜 := ℂ) (A := A) a = coeHom (𝕜 := ℂ) (A := A) (m.fst a) := by
  apply DoubleCentralizer.ext ℂ A
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro b
    exact m.fst_mul a b
  · apply ContinuousLinearMap.ext
    intro b
    exact m.central b a

theorem coeHom_mul (a : A) (m : DoubleCentralizer ℂ A) :
    coeHom (𝕜 := ℂ) (A := A) a * m = coeHom (𝕜 := ℂ) (A := A) (m.snd a) := by
  apply DoubleCentralizer.ext ℂ A
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro b
    exact (m.central a b).symm
  · apply ContinuousLinearMap.ext
    intro b
    exact m.snd_mul b a

/-- Faithfulness of the left action holds for the native multiplier algebra,
including the zero original algebra. -/
theorem eq_zero_of_forall_mul_coeHom_eq_zero (m : DoubleCentralizer ℂ A)
    (hm : ∀ a : A, m * coeHom (𝕜 := ℂ) (A := A) a = 0) : m = 0 := by
  have hfst : m.fst = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    apply coeHom_injective
    simpa only [mul_coeHom, ContinuousLinearMap.zero_apply, map_zero] using hm a
  apply norm_eq_zero.mp
  rw [← norm_fst, hfst, norm_zero]

theorem eq_zero_of_forall_coeHom_mul_eq_zero (m : DoubleCentralizer ℂ A)
    (hm : ∀ a : A, coeHom (𝕜 := ℂ) (A := A) a * m = 0) : m = 0 := by
  have hsnd : m.snd = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    apply coeHom_injective
    simpa only [coeHom_mul, ContinuousLinearMap.zero_apply, map_zero] using hm a
  apply norm_eq_zero.mp
  rw [← norm_snd, hsnd, norm_zero]

/-- The actual original-algebra range, as a norm-closed left ideal of the
native multiplier algebra. Right stability is separately proved below. -/
def originalClosedLeftIdeal :
    MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal (DoubleCentralizer ℂ A) where
  toSubmodule := (coeHom (𝕜 := ℂ) (A := A) : A →ₗ[ℂ] DoubleCentralizer ℂ A).range
  mul_mem_left' m n hn := by
    obtain ⟨a, rfl⟩ := hn
    exact ⟨m.fst a, (mul_coeHom m a).symm⟩
  isClosed' := isometry_coeHom.isClosedEmbedding.isClosed_range

@[simp]
theorem mem_originalClosedLeftIdeal (m : DoubleCentralizer ℂ A) :
    m ∈ originalClosedLeftIdeal (A := A) ↔
      ∃ a : A, coeHom (𝕜 := ℂ) (A := A) a = m := Iff.rfl

theorem originalClosedLeftIdeal_mul_mem_right
    {m : DoubleCentralizer ℂ A} (hm : m ∈ originalClosedLeftIdeal (A := A))
    (n : DoubleCentralizer ℂ A) : m * n ∈ originalClosedLeftIdeal (A := A) := by
  obtain ⟨a, rfl⟩ := hm
  exact ⟨n.snd a, (coeHom_mul a n).symm⟩

theorem originalClosedLeftIdeal_star_mem
    {m : DoubleCentralizer ℂ A} (hm : m ∈ originalClosedLeftIdeal (A := A)) :
    star m ∈ originalClosedLeftIdeal (A := A) := by
  obtain ⟨a, rfl⟩ := hm
  exact ⟨star a, map_star (coeHom (𝕜 := ℂ) (A := A)) a⟩

/-- An element annihilating this actual ideal is zero. -/
theorem originalClosedLeftIdeal_essential (m : DoubleCentralizer ℂ A)
    (hm : ∀ n ∈ originalClosedLeftIdeal (A := A), m * n = 0) : m = 0 :=
  eq_zero_of_forall_mul_coeHom_eq_zero m (fun a => hm _ ⟨a, rfl⟩)

/-- Restriction of the original inclusion onto its literal ideal carrier. -/
def originalClosedLeftIdealEquiv : A ≃ₗᵢ[ℂ] (originalClosedLeftIdeal (A := A)).toSubmodule where
  toFun a := ⟨coeHom (𝕜 := ℂ) (A := A) a, ⟨a, rfl⟩⟩
  invFun m := Classical.choose m.property
  left_inv a := coeHom_injective (Classical.choose_spec
    (show ∃ b : A, coeHom (𝕜 := ℂ) (A := A) b = coeHom a from ⟨a, rfl⟩))
  right_inv m := Subtype.ext (Classical.choose_spec m.property)
  map_add' a b := Subtype.ext (map_add (coeHom (𝕜 := ℂ) (A := A)) a b)
  map_smul' c a := Subtype.ext (map_smul (coeHom (𝕜 := ℂ) (A := A)) c a)
  norm_map' := norm_coeHom

@[simp]
theorem originalClosedLeftIdealEquiv_apply (a : A) :
    (originalClosedLeftIdealEquiv a : DoubleCentralizer ℂ A) =
      coeHom (𝕜 := ℂ) (A := A) a := rfl

end DoubleCentralizer
