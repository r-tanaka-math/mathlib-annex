/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.JordanHom.Continuous
import MathlibAnnex.Algebra.Star.JordanPolynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Real continuous functional calculus for arbitrary Jordan star homomorphisms

This argument uses polynomial density on the union of the two actual
spectra. It needs neither injectivity nor an isometric or local spatial
implementation. Automatic norm continuity is supplied by positivity.
-/

set_option autoImplicit false
noncomputable section
open scoped ContinuousFunctionalCalculus

universe u v
variable {A : Type u} {B : Type v}
variable [CStarAlgebra A] [CStarAlgebra B]

/-- A CFC on a common compact superset has the original value on each
globally continuous function. -/
theorem cfcHomSuperset_apply_restrict {a : A} (ha : IsSelfAdjoint a)
    {s : Set ℝ} (hs : spectrum ℝ a ⊆ s) (g : ℝ → ℝ) (hg : Continuous g) :
    cfcHomSuperset ha hs (⟨fun x : s => g x, hg.comp continuous_subtype_val⟩ : C(s, ℝ)) =
      cfc g a := by
  rw [cfc_apply g a ha hg.continuousOn]
  rfl

namespace JordanStarHom

/-- The same map commutes with real CFC on a self-adjoint element. -/
theorem map_cfc (f : JordanStarHom ℂ A B) (a : A) (ha : IsSelfAdjoint a)
    (g : ℝ → ℝ) (hg : Continuous g) : f (cfc g a) = cfc g (f a) := by
  let s : Set ℝ := spectrum ℝ a ∪ spectrum ℝ (f a)
  have hs₁ : spectrum ℝ a ⊆ s := Set.subset_union_left
  have hs₂ : spectrum ℝ (f a) ⊆ s := Set.subset_union_right
  letI : CompactSpace s :=
    isCompact_iff_compactSpace.mp ((ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a).union
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (f a)))
  let L : C(s, ℝ) → A := cfcHomSuperset ha hs₁
  let M : C(s, ℝ) → B := cfcHomSuperset (f.map_isSelfAdjoint ha) hs₂
  have hL : Continuous L := cfcHomSuperset_continuous ha hs₁
  have hM : Continuous M := cfcHomSuperset_continuous (f.map_isSelfAdjoint ha) hs₂
  have hclosed : IsClosed {q : C(s, ℝ) | f (L q) = M q} :=
    isClosed_eq (f.continuous.comp hL) hM
  have hpoly : (polynomialFunctions s : Set C(s, ℝ)) ⊆
      {q : C(s, ℝ) | f (L q) = M q} := by
    rw [polynomialFunctions_coe]
    rintro q ⟨p, rfl⟩
    change f (cfcHomSuperset ha hs₁ (p.toContinuousMapOn s)) =
      cfcHomSuperset (f.map_isSelfAdjoint ha) hs₂ (p.toContinuousMapOn s)
    have h₁ : cfcHomSuperset ha hs₁ (p.toContinuousMapOn s) = cfc p.eval a :=
      cfcHomSuperset_apply_restrict ha hs₁ p.eval p.continuous
    have h₂ : cfcHomSuperset (f.map_isSelfAdjoint ha) hs₂ (p.toContinuousMapOn s) =
        cfc p.eval (f a) :=
      cfcHomSuperset_apply_restrict (f.map_isSelfAdjoint ha) hs₂ p.eval p.continuous
    rw [h₁, h₂, cfc_polynomial p a ha, cfc_polynomial p (f a) (f.map_isSelfAdjoint ha)]
    exact (f.restrictScalars ℝ).map_aeval a p
  have hdense : closure (polynomialFunctions s : Set C(s, ℝ)) = Set.univ := by
    change ((polynomialFunctions s).topologicalClosure : Set C(s, ℝ)) = Set.univ
    rw [polynomialFunctions.topologicalClosure s]
    rfl
  have heq := closure_minimal hpoly hclosed
  rw [hdense] at heq
  let q : C(s, ℝ) := ⟨fun x => g x, hg.comp continuous_subtype_val⟩
  have hq := heq (Set.mem_univ q)
  change f (cfcHomSuperset ha hs₁ q) = cfcHomSuperset (f.map_isSelfAdjoint ha) hs₂ q at hq
  simpa only [q, cfcHomSuperset_apply_restrict ha hs₁ g hg,
    cfcHomSuperset_apply_restrict (f.map_isSelfAdjoint ha) hs₂ g hg] using hq

/-- The literal inverse of a bijective map has the same CFC property. -/
theorem inverse_map_cfc (f : JordanStarHom ℂ A B) (hf : Function.Bijective f)
    (b : B) (hb : IsSelfAdjoint b) (g : ℝ → ℝ) (hg : Continuous g) :
    f.inverse hf (cfc g b) = cfc g (f.inverse hf b) :=
  (f.inverse hf).map_cfc b hb g hg

end JordanStarHom
