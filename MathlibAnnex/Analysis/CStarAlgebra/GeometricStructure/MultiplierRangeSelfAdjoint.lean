/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.LinearAlgebra.Complex.StarSubmodule
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplier

/-!
# Real and imaginary parts in the actual multiplier image

These carrier lemmas separate the complex-linear step from self-adjoint
spectral recognition. The range inclusions below are explicitly
conditional on the self-adjoint values. They do not assert the missing
general spectral criterion or count as its proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

theorem coefficientMultiplierEmbedding_realPart (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierEmbedding (A := A)) (realPart m : DoubleCentralizer ℂ A) =
      (realPart ((coefficientMultiplierEmbedding (A := A)) m) : CoefficientOperatorProduct A) :=
  map_realPart (coefficientMultiplierEmbedding (A := A)) m

theorem coefficientMultiplierEmbedding_imaginaryPart (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierEmbedding (A := A)) (imaginaryPart m : DoubleCentralizer ℂ A) =
      (imaginaryPart ((coefficientMultiplierEmbedding (A := A)) m) : CoefficientOperatorProduct A) :=
  map_imaginaryPart (coefficientMultiplierEmbedding (A := A)) m

theorem mem_multiplier_range_iff_realPart_and_imaginaryPart (X : CoefficientOperatorProduct A) :
    X ∈ Set.range (coefficientMultiplierEmbedding (A := A)) ↔
      (realPart X : CoefficientOperatorProduct A) ∈
        Set.range (coefficientMultiplierEmbedding (A := A)) ∧
      (imaginaryPart X : CoefficientOperatorProduct A) ∈
        Set.range (coefficientMultiplierEmbedding (A := A)) := by
  apply Submodule.mem_iff_realPart_and_imaginaryPart
    ({ toFun := (coefficientMultiplierEmbedding (A := A)), map_add' := (coefficientMultiplierEmbedding (A := A)).map_add', map_smul' := (coefficientMultiplierEmbedding (A := A)).map_smul' } : DoubleCentralizer ℂ A →ₗ[ℂ] CoefficientOperatorProduct A).range
  rintro _ ⟨m, rfl⟩
  exact ⟨star m, map_star (coefficientMultiplierEmbedding (A := A)) m⟩

variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B]
variable [PartialOrder B] [StarOrderedRing B]

/-- Exact complex range inclusion from the self-adjoint native values.
The linear map need not be bijective, isometric, normal, or Jordan. -/
theorem image_multiplier_range_subset_of_selfAdjoint
    (f : CoefficientOperatorProduct A →ₗ[ℂ] CoefficientOperatorProduct B)
    (hsa : ∀ m : DoubleCentralizer ℂ A, IsSelfAdjoint m →
      f ((coefficientMultiplierEmbedding (A := A)) m) ∈
        Set.range (coefficientMultiplierEmbedding (A := B))) :
    f '' Set.range (coefficientMultiplierEmbedding (A := A)) ⊆
      Set.range (coefficientMultiplierEmbedding (A := B)) := by
  have hle := LinearMap.range_le_of_forall_isSelfAdjoint
    (f.comp ({ toFun := (coefficientMultiplierEmbedding (A := A)), map_add' := (coefficientMultiplierEmbedding (A := A)).map_add', map_smul' := (coefficientMultiplierEmbedding (A := A)).map_smul' } : DoubleCentralizer ℂ A →ₗ[ℂ] CoefficientOperatorProduct A))
    ({ toFun := (coefficientMultiplierEmbedding (A := B)), map_add' := (coefficientMultiplierEmbedding (A := B)).map_add', map_smul' := (coefficientMultiplierEmbedding (A := B)).map_smul' } : DoubleCentralizer ℂ B →ₗ[ℂ] CoefficientOperatorProduct B).range hsa
  rintro _ ⟨X, ⟨m, rfl⟩, rfl⟩
  exact hle ⟨m, rfl⟩

/-- Both inclusions use one specified linear equivalence and its literal
inverse. The two self-adjoint hypotheses are precisely the pending input. -/
theorem image_multiplier_range_eq_of_selfAdjoint
    (e : CoefficientOperatorProduct A ≃ₗ[ℂ] CoefficientOperatorProduct B)
    (hforward : ∀ m : DoubleCentralizer ℂ A, IsSelfAdjoint m →
      e ((coefficientMultiplierEmbedding (A := A)) m) ∈
        Set.range (coefficientMultiplierEmbedding (A := B)))
    (hbackward : ∀ n : DoubleCentralizer ℂ B, IsSelfAdjoint n →
      e.symm ((coefficientMultiplierEmbedding (A := B)) n) ∈
        Set.range (coefficientMultiplierEmbedding (A := A))) :
    e '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)) := by
  apply Set.Subset.antisymm
    (image_multiplier_range_subset_of_selfAdjoint (A := A) (B := B) e.toLinearMap hforward)
  rintro _ ⟨n, rfl⟩
  have hinv := image_multiplier_range_subset_of_selfAdjoint (A := B) (B := A) e.symm.toLinearMap hbackward
  refine ⟨e.symm ((coefficientMultiplierEmbedding (A := B)) n), ?_, e.apply_symm_apply _⟩
  exact hinv ⟨(coefficientMultiplierEmbedding (A := B)) n, ⟨n, rfl⟩, rfl⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
