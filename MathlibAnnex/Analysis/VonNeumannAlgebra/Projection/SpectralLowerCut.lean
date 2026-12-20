/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.VonNeumannAlgebra.Projection.SpectralCutoff
import MathlibAnnex.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.HalfLineDistance

/-!
# The actual lower spectral cut and its compression bounds

The lower cut is the complement of the existing strict positive cutoff.
Its represented operator is exactly the orthogonal projection onto the
distance-CFC kernel of the lower half-line. The compression estimates
hold for arbitrary bounded self-adjoint operators and arbitrary spectrum.
-/

set_option autoImplicit false
noncomputable section
open ContinuousLinearMap

namespace VonNeumannAlgebra

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance lowerCutKernelComplete (T : H →L[ℂ] H) : CompleteSpace T.ker :=
  T.isClosed_ker.completeSpace_coe

/-- The actual lower half-line cut in the specified von Neumann algebra. -/
def spectralLowerCut (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (t : ℝ) :
    M.toStarSubalgebra := 1 - spectralCutoff M h t

theorem isStarProjection_spectralLowerCut
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (t : ℝ) :
    IsStarProjection (spectralLowerCut M h t) :=
  (isStarProjection_spectralCutoff M h t).one_sub

theorem commute_spectralLowerCut
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (hh : IsSelfAdjoint h) (t : ℝ) :
    Commute (spectralLowerCut M h t) h := by
  change (1 - spectralCutoff M h t) * h = h * (1 - spectralCutoff M h t)
  rw [sub_mul, mul_sub, one_mul, mul_one, (commute_spectralCutoff M h t hh).eq]

/-- The lower compression is the scalar endpoint minus the actual
negative part of the same shifted operator. -/
theorem spectralLowerCut_mul
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (hh : IsSelfAdjoint h) (t : ℝ) :
    spectralLowerCut M h t * h = t • spectralLowerCut M h t - (h - t • 1)⁻ := by
  have hx : IsSelfAdjoint (h - t • (1 : M.toStarSubalgebra)) := by
    change star (h - t • (1 : M.toStarSubalgebra)) = _
    simp only [star_sub, hh.star_eq, star_smul, star_trivial, star_one]
  have hd := CFC.posPart_sub_negPart (h - t • 1) hx
  rw [spectralLowerCut, sub_mul, one_mul, spectralCutoff_mul M h t hh, smul_sub]
  calc
    h - (t • spectralCutoff M h t + (h - t • 1)⁺) =
        t • 1 - t • spectralCutoff M h t - (h - t • 1)⁻ := by
      have hh' : h = (h - t • 1)⁺ - (h - t • 1)⁻ + t • 1 := by
        rw [hd, sub_add_cancel]
      nth_rw 1 [hh']
      abel

theorem spectralLowerCut_mul_le
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (hh : IsSelfAdjoint h) (t : ℝ) :
    spectralLowerCut M h t * h ≤ t • spectralLowerCut M h t := by
  rw [spectralLowerCut_mul M h hh t]
  exact sub_le_self _ (CFC.negPart_nonneg _)

/-- The complementary compression is bounded below by the same scalar
endpoint. No positivity of the original operator is assumed. -/
theorem smul_one_sub_spectralLowerCut_le_mul
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (hh : IsSelfAdjoint h) (t : ℝ) :
    t • (1 - spectralLowerCut M h t) ≤ (1 - spectralLowerCut M h t) * h := by
  rw [spectralLowerCut, sub_sub_cancel, spectralCutoff_mul M h t hh]
  exact le_add_of_nonneg_right (CFC.posPart_nonneg _)

/-- The represented lower cut has exactly the kernel of the actual
shifted positive part as its range. -/
theorem range_spectralLowerCut
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (t : ℝ) :
    (spectralLowerCut M h t : H →L[ℂ] H).range =
      (((h - t • 1)⁺ : M.toStarSubalgebra) : H →L[ℂ] H).ker := by
  let x : M.toStarSubalgebra := (h - t • 1)⁺
  have hx : IsSelfAdjoint x := (CFC.posPart_nonneg _).isSelfAdjoint
  have hs : rightSupport M x = leftSupport M x := by rw [rightSupport, hx.star_eq]
  have hxq : x * spectralLowerCut M h t = 0 := by
    change x * (1 - leftSupport M x) = 0
    rw [mul_sub, mul_one, ← hs, mul_rightSupport, sub_self]
  ext xi
  constructor
  · rintro ⟨eta, rfl⟩
    exact congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H) eta) hxq
  · intro hxi
    have hker : xi ∈ (rightSupport M x : H →L[ℂ] H).ker := by
      rw [ker_rightSupport]
      exact hxi
    have hsxi : (leftSupport M x : H →L[ℂ] H) xi = 0 := by
      rw [hs] at hker
      exact hker
    refine ⟨xi, ?_⟩
    change xi - (leftSupport M x : H →L[ℂ] H) xi = xi
    rw [hsxi, sub_zero]

/-- Equality of actual represented projections, proved through their
ranges rather than a choice of a spectral representative. -/
theorem coe_spectralLowerCut_eq_kernelProjection
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (t : ℝ) :
    (spectralLowerCut M h t : H →L[ℂ] H) =
      (((h - t • 1)⁺ : M.toStarSubalgebra) : H →L[ℂ] H).ker.starProjection := by
  apply (ContinuousLinearMap.IsStarProjection.ext_iff
    ((isStarProjection_spectralLowerCut M h t).map M.toStarSubalgebra.subtype)
    (isStarProjection_starProjection (U :=
      (((h - t • 1)⁺ : M.toStarSubalgebra) : H →L[ℂ] H).ker))).mpr
  rw [Submodule.range_starProjection]
  exact range_spectralLowerCut M h t

/-- Coercion preserves the positive part of a specified self-adjoint
element, by the existing continuous functional calculus map theorem. -/
theorem coe_posPart_of_isSelfAdjoint
    (M : VonNeumannAlgebra H) (x : M.toStarSubalgebra) (hx : IsSelfAdjoint x) :
    ((x⁺ : M.toStarSubalgebra) : H →L[ℂ] H) = (x : H →L[ℂ] H)⁺ := by
  rw [CFC.posPart_def, CFC.posPart_def, cfcₙ_eq_cfc, cfcₙ_eq_cfc]
  exact M.toStarSubalgebra.subtype.map_cfc (·⁺ : ℝ → ℝ) x

/-- The distance-kernel definition and the support-cutoff definition
agree on the actual represented operator at every real level. -/
theorem coe_spectralLowerCut_eq_infDistKernel
    (M : VonNeumannAlgebra H) (h : M.toStarSubalgebra) (hh : IsSelfAdjoint h) (t : ℝ) :
    (spectralLowerCut M h t : H →L[ℂ] H) =
      (cfc (fun x : ℝ => Metric.infDist x (Set.Iic t)) (h : H →L[ℂ] H)).ker.starProjection := by
  have hx : IsSelfAdjoint (h - t • (1 : M.toStarSubalgebra)) := by
    change star (h - t • (1 : M.toStarSubalgebra)) = _
    simp only [star_sub, hh.star_eq, star_smul, star_trivial, star_one]
  have hc := coe_posPart_of_isSelfAdjoint M (h - t • 1) hx
  rw [coe_spectralLowerCut_eq_kernelProjection M h t, hc]
  rw [CFC.cfc_infDist_Iic (h : H →L[ℂ] H) (hh.map M.toStarSubalgebra.subtype) t]
  rfl

end VonNeumannAlgebra
