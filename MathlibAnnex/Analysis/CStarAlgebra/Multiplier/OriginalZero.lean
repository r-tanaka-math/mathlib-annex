/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.EssentialIdeal

/-!
# Zero-algebra branches of original-algebra recovery

The coefficient-class model is used only for nonzero original algebras.
These lemmas discharge the zero branches directly on native multipliers
and arbitrary actual faithful multiplier realizations.  They do not add
an irreducible component or a norm-one state to the zero algebra.
-/

set_option autoImplicit false
noncomputable section

namespace DoubleCentralizer

universe u v w z
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The native multiplier algebra of the zero algebra is the zero algebra. -/
theorem subsingleton_of_original_subsingleton [Subsingleton A] :
    Subsingleton (DoubleCentralizer ℂ A) := by
  refine ⟨fun m n => ?_⟩
  apply DoubleCentralizer.ext ℂ A
  apply Prod.ext
  · ext a
    exact Subsingleton.elim _ _
  · ext a
    exact Subsingleton.elim _ _

/-- The faithful native original inclusion also detects the zero algebra. -/
theorem original_subsingleton_of_subsingleton [Subsingleton (DoubleCentralizer ℂ A)] :
    Subsingleton A :=
  ⟨fun a b => coeHom_injective (Subsingleton.elim _ _)⟩

variable {E : Type w} {F : Type z}
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Actual multiplier image equality transfers a zero source algebra to
the target, provided the specified target multiplier realization is faithful. -/
theorem original_subsingleton_of_multiplier_image_eq_of_subsingleton
    [Subsingleton A]
    (iA : DoubleCentralizer ℂ A →ₗ[ℂ] E)
    (iB : DoubleCentralizer ℂ B →ₗ[ℂ] F) (hiB : Function.Injective iB)
    (T : E →ₗ[ℂ] F)
    (hM : T '' Set.range iA = Set.range iB) : Subsingleton B := by
  letI : Subsingleton (DoubleCentralizer ℂ A) := subsingleton_of_original_subsingleton
  have hn (n : DoubleCentralizer ℂ B) : n = 0 := by
    have hmem : iB n ∈ T '' Set.range iA := by rw [hM]; exact ⟨n, rfl⟩
    obtain ⟨x, ⟨m, rfl⟩, hm⟩ := hmem
    apply hiB
    rw [map_zero]
    simpa only [Subsingleton.elim m 0, map_zero] using hm.symm
  letI : Subsingleton (DoubleCentralizer ℂ B) :=
    ⟨fun m n => (hn m).trans (hn n).symm⟩
  exact original_subsingleton_of_subsingleton

/-- The zero branch of original recovery, with actual original maps
defined by composition with the two native original inclusions. -/
theorem image_original_range_eq_of_original_subsingleton
    [Subsingleton A]
    (iA : DoubleCentralizer ℂ A →ₗ[ℂ] E)
    (iB : DoubleCentralizer ℂ B →ₗ[ℂ] F) (hiB : Function.Injective iB)
    (T : E →ₗ[ℂ] F)
    (hM : T '' Set.range iA = Set.range iB) :
    T '' Set.range (iA.comp (coeHom (𝕜 := ℂ) (A := A) : A →ₗ[ℂ] DoubleCentralizer ℂ A)) =
      Set.range (iB.comp (coeHom (𝕜 := ℂ) (A := B) : B →ₗ[ℂ] DoubleCentralizer ℂ B)) := by
  letI : Subsingleton B :=
    original_subsingleton_of_multiplier_image_eq_of_subsingleton iA iB hiB T hM
  ext y
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    refine ⟨0, ?_⟩
    simp only [LinearMap.comp_apply, Subsingleton.elim a 0, map_zero]
  · rintro ⟨b, rfl⟩
    refine ⟨0, ⟨0, ?_⟩, ?_⟩
    · simp only [LinearMap.comp_apply, map_zero]
    · simp only [LinearMap.comp_apply, Subsingleton.elim b 0, map_zero]

/-- Under a faithful actual multiplier correspondence, either original
algebra is zero exactly when the other one is zero. -/
theorem original_subsingleton_iff_of_multiplier_image_eq
    (iA : DoubleCentralizer ℂ A →ₗ[ℂ] E) (hiA : Function.Injective iA)
    (iB : DoubleCentralizer ℂ B →ₗ[ℂ] F) (hiB : Function.Injective iB)
    (T : E ≃ₗ[ℂ] F)
    (hM : T '' Set.range iA = Set.range iB) :
    Subsingleton A ↔ Subsingleton B := by
  have hinv : T.symm '' Set.range iB = Set.range iA := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hM] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa only [T.symm_apply_apply] using hz
    · intro hx
      refine ⟨T x, ?_, T.symm_apply_apply x⟩
      rw [← hM]
      exact ⟨x, hx, rfl⟩
  constructor
  · intro hA
    letI := hA
    exact original_subsingleton_of_multiplier_image_eq_of_subsingleton iA iB hiB
      T.toLinearMap hM
  · intro hB
    letI := hB
    exact original_subsingleton_of_multiplier_image_eq_of_subsingleton iB iA hiA
      T.symm.toLinearMap hinv

/-- Both zero-space alternatives use the same original inclusions and
same map.  No nonzero target assumption is hidden in the case split. -/
theorem image_original_range_eq_of_subsingleton_either
    (iA : DoubleCentralizer ℂ A →ₗ[ℂ] E) (hiA : Function.Injective iA)
    (iB : DoubleCentralizer ℂ B →ₗ[ℂ] F) (hiB : Function.Injective iB)
    (T : E ≃ₗ[ℂ] F)
    (hM : T '' Set.range iA = Set.range iB)
    (hz : Subsingleton A ∨ Subsingleton B) :
    T '' Set.range (iA.comp (coeHom (𝕜 := ℂ) (A := A) : A →ₗ[ℂ] DoubleCentralizer ℂ A)) =
      Set.range (iB.comp (coeHom (𝕜 := ℂ) (A := B) : B →ₗ[ℂ] DoubleCentralizer ℂ B)) := by
  have hA : Subsingleton A := hz.elim id
    ((original_subsingleton_iff_of_multiplier_image_eq iA hiA iB hiB T hM).mpr)
  letI := hA
  exact image_original_range_eq_of_original_subsingleton iA iB hiB T.toLinearMap hM

end DoubleCentralizer
