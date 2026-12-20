/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductJordanHom
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductKernelApproximation
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectral

/-!
# Spectral-kernel transport by arbitrary normal Jordan homomorphisms

The explicit kernel approximants converge on the entire actual predual.
The general Jordan CFC theorem sends them to the same approximants of the
image. Weak-star continuity and uniqueness of limits therefore identify
the actual kernel projection. No local implementation, injectivity, norm
isometry, surjectivity, or new spectral hypothesis is used.

The closed-set projection keeps its separate empty-set value zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false
set_option backward.synthInstance.canonInstances false
noncomputable section
open Filter Topology

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe uι uκ uH uK
variable {ι : Type uι} {κ : Type uκ} {H : ι → Type uH} {K : κ → Type uK}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
variable [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
  [∀ j, CompleteSpace (K j)]

/-- The already constructed kernel approximants converge on every actual
normal functional, not only on individual vector coefficients. -/
theorem tendsto_weakStar_kernelApproximation (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    Tendsto (fun n : ℕ => StrongDual.toWeakDual (predualEquiv (kernelApproximation X n)))
      atTop (𝓝 (StrongDual.toWeakDual (predualEquiv (kernelProjection X)))) := by
  apply tendsto_predualEquiv_of_bounded_of_coordinate (kernelApproximation X)
    (kernelProjection X) zero_le_one (norm_kernelApproximation_le_one X)
  intro i xi eta
  exact (innerSL ℂ eta).continuous.continuousAt.tendsto.comp
    (stronglyConverges_kernelApproximation_apply X hX i xi)

variable [∀ i, Nontrivial (H i)] [∀ j, Nontrivial (K j)]

/-- The coordinatewise approximant is the actual CFC of the same product. -/
theorem kernelApproximation_eq_cfc (X : OperatorBoundedProduct H)
    (hX : IsSelfAdjoint X) (n : ℕ) :
    kernelApproximation X n = cfc (ContinuousLinearMap.kernelApproximationFunction n) X := by
  apply lp.ext
  funext i
  rw [cfc_apply _ (ContinuousLinearMap.continuous_kernelApproximationFunction n) X hX i]
  rfl

/-- The displayed functional-kernel family equals the kernel of the actual
bounded product CFC. This equality does not change the projection value. -/
theorem functionalKernelProjection_eq_kernelProjection_cfc (g : ℝ → ℝ)
    (hg : Continuous g) (X : OperatorBoundedProduct H) (hX : IsSelfAdjoint X) :
    functionalKernelProjection g X = kernelProjection (cfc g X) := by
  apply lp.ext
  funext i
  rw [functionalKernelProjection_apply, kernelProjection_apply]
  simp only [cfc_apply g hg X hX i]

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

open MathlibAnnex.Analysis.CStarAlgebra
open MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

namespace JordanStarHom

universe uι uκ uH uK
variable {ι : Type uι} {κ : Type uκ} {H : ι → Type uH} {K : κ → Type uK}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, Nontrivial (H i)]
variable [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
  [∀ j, CompleteSpace (K j)] [∀ j, Nontrivial (K j)]

/-- The same map sends each explicit approximant to that of its image. -/
theorem map_kernelApproximation
    (f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K))
    (X : OperatorBoundedProduct H) (hX : IsSelfAdjoint X) (n : ℕ) :
    f (kernelApproximation X n) = kernelApproximation (f X) n := by
  rw [kernelApproximation_eq_cfc X hX n,
    kernelApproximation_eq_cfc (f X) (f.map_isSelfAdjoint hX) n]
  exact f.map_cfc X hX _ (ContinuousLinearMap.continuous_kernelApproximationFunction n)

/-- Kernel transport for an arbitrary normal unital Jordan star homomorphism.
Bijectivity and isometric or spatial implementation data are not assumptions. -/
theorem map_kernelProjection
    (f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K))
    (hf : f.IsNormal) (X : OperatorBoundedProduct H) (hX : IsSelfAdjoint X) :
    f (kernelProjection X) = kernelProjection (f X) := by
  have hsource := tendsto_weakStar_kernelApproximation X
    ((isSelfAdjoint_iff_forall X).mp hX)
  have hmap := OperatorBoundedProduct.IsNormalMap.tendsto hf hsource
  have hmap' : Tendsto (fun n : ℕ =>
      StrongDual.toWeakDual (predualEquiv (kernelApproximation (f X) n))) atTop
        (𝓝 (StrongDual.toWeakDual (predualEquiv (f (kernelProjection X))))) := by
    simpa only [toContinuousLinearMap_apply, f.map_kernelApproximation X hX] using hmap
  have htarget := tendsto_weakStar_kernelApproximation (f X)
    ((isSelfAdjoint_iff_forall (f X)).mp (f.map_isSelfAdjoint hX))
  letI : NormedSpace ℂ (predual K) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
  apply (predualEquiv (H := K)).injective
  apply StrongDual.toWeakDual.injective
  exact tendsto_nhds_unique hmap' htarget

/-- The actual kernel of every real continuous CFC is transported. -/
theorem map_functionalKernelProjection
    (f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K))
    (hf : f.IsNormal) (g : ℝ → ℝ) (hg : Continuous g)
    (X : OperatorBoundedProduct H) (hX : IsSelfAdjoint X) :
    f (functionalKernelProjection g X) = functionalKernelProjection g (f X) := by
  rw [functionalKernelProjection_eq_kernelProjection_cfc g hg X hX,
    functionalKernelProjection_eq_kernelProjection_cfc g hg (f X) (f.map_isSelfAdjoint hX),
    f.map_kernelProjection hf (cfc g X) IsSelfAdjoint.cfc, f.map_cfc X hX g hg]

/-- The closed-set formula, including its separate empty-set case. -/
theorem map_closedSpectralProjection
    (f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K))
    (hf : f.IsNormal) (X : OperatorBoundedProduct H) (hX : IsSelfAdjoint X) (F : Set ℝ) :
    f (closedSpectralProjection X F) = closedSpectralProjection (f X) F := by
  by_cases hF : F.Nonempty
  · rw [closedSpectralProjection_eq_functionalKernelProjection X hF,
      closedSpectralProjection_eq_functionalKernelProjection (f X) hF]
    exact f.map_functionalKernelProjection hf (fun t => Metric.infDist t F)
      (Metric.continuous_infDist_pt F) X hX
  · simp only [closedSpectralProjection, hF, ↓reduceIte, map_zero]

/-- The image of the whole closed-set-indexed family is the displayed
family for the same image operator. This does not require surjectivity. -/
theorem image_closedSpectralProjection_family
    (f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K))
    (hf : f.IsNormal) (X : OperatorBoundedProduct H) (hX : IsSelfAdjoint X) :
    f '' {P | ∃ F : Set ℝ, IsClosed F ∧ P = closedSpectralProjection X F} =
      {Q | ∃ F : Set ℝ, IsClosed F ∧ Q = closedSpectralProjection (f X) F} := by
  ext Q
  constructor
  · rintro ⟨P, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨F, hF, f.map_closedSpectralProjection hf X hX F⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨closedSpectralProjection X F, ⟨F, hF, rfl⟩,
      f.map_closedSpectralProjection hf X hX F⟩

/-- The inverse projection formula uses the algebraic literal inverse and
its proved normality, not an independently chosen spatial map. -/
theorem inverse_map_closedSpectralProjection
    (f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K))
    (hf : f.IsNormal) (hbij : Function.Bijective f)
    (Y : OperatorBoundedProduct K) (hY : IsSelfAdjoint Y) (F : Set ℝ) :
    f.inverse hbij (closedSpectralProjection Y F) =
      closedSpectralProjection (f.inverse hbij Y) F :=
  (f.inverse hbij).map_closedSpectralProjection (hf.inverse hbij) Y hY F

end JordanStarHom
