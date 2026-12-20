/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClopenMultiplier
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MultiplierSpectral
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralOrder

/-!
# Native multiplier projections and q-clopen atomic projections

The forward map is the existing coefficient multiplier embedding.
The inverse is the actual `ofIdealizer` construction proved in
`QClopenMultiplier`. Both inverse equations and the entire range are
tracked on these same carriers.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Q-clopen means that the actual projection and its literal complement
both have Akemann closed lifts under the specified atomic restriction. -/
def IsQClopenProjection (q : CoefficientOperatorProduct A) : Prop :=
  IsQClosedProjection q ∧ IsQClosedProjection
    (OperatorBoundedProduct.identity
      (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)

theorem IsQClopenProjection.isStarProjection {q : CoefficientOperatorProduct A}
    (hq : IsQClopenProjection q) : IsStarProjection q := hq.1.isStarProjection

theorem IsQClopenProjection.complement {q : CoefficientOperatorProduct A}
    (hq : IsQClopenProjection q) :
    IsQClopenProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q) := by
  refine ⟨hq.2, ?_⟩
  simpa only [sub_sub_cancel] using hq.1

@[simp]
theorem isQClopenProjection_zero : IsQClopenProjection (0 : CoefficientOperatorProduct A) := by
  exact ⟨isQClosedProjection_zero, by simpa only [sub_zero] using isQClosedProjection_identity⟩

@[simp]
theorem isQClopenProjection_identity :
    IsQClopenProjection (OperatorBoundedProduct.identity
      (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i)) := by
  simpa only [sub_zero] using (isQClopenProjection_zero (A := A)).complement

/-- The two kernel identities give both q-closed halves from a native
multiplier projection. The original multiplier is not selected anew. -/
theorem isQClopenProjection_coefficientMultiplierEmbedding
    {m : DoubleCentralizer ℂ A} (hm : IsStarProjection m) :
    IsQClopenProjection ((coefficientMultiplierEmbedding (A := A)) m) := by
  have hp := hm.map (coefficientMultiplierEmbedding (A := A))
  refine ⟨?_, ?_⟩
  · have hk := isQClosedProjection_kernelProjection_multiplier (1 - m)
    rw [map_sub (coefficientMultiplierEmbedding (A := A)) 1 m, coefficientMultiplierEmbedding_one (A := A),
      OperatorBoundedProduct.kernelProjection_identity_sub hp] at hk
    exact hk
  · have hk := isQClosedProjection_kernelProjection_multiplier m
    rwa [OperatorBoundedProduct.kernelProjection_eq_identity_sub hp] at hk

/-- Full projection recognition on the actual native and atomic carriers. -/
theorem isQClopenProjection_iff_exists_multiplier_projection (q : CoefficientOperatorProduct A) :
    IsQClopenProjection q ↔
      ∃ m : DoubleCentralizer ℂ A, IsStarProjection m ∧ (coefficientMultiplierEmbedding (A := A)) m = q := by
  constructor
  · intro hq
    exact ⟨qclopenMultiplier q hq.1 hq.2, isStarProjection_qclopenMultiplier q hq.1 hq.2,
      coefficientMultiplierEmbedding_qclopenMultiplier q hq.1 hq.2⟩
  · rintro ⟨m, hm, rfl⟩
    exact isQClopenProjection_coefficientMultiplierEmbedding hm

theorem IsQClopenProjection.mem_multiplier_range {q : CoefficientOperatorProduct A}
    (hq : IsQClopenProjection q) :
    q ∈ Set.range (coefficientMultiplierEmbedding (A := A)) :=
  qclopen_mem_range_coefficientMultiplierEmbedding q hq.1 hq.2

/-- The actual native projection and q-clopen atomic projection equivalence. -/
def multiplierProjectionEquivQClopen :
    {m : DoubleCentralizer ℂ A // IsStarProjection m} ≃
      {q : CoefficientOperatorProduct A // IsQClopenProjection q} where
  toFun m := ⟨(coefficientMultiplierEmbedding (A := A)) m.val,
    isQClopenProjection_coefficientMultiplierEmbedding m.property⟩
  invFun q := ⟨qclopenMultiplier q.val q.property.1 q.property.2,
    isStarProjection_qclopenMultiplier q.val q.property.1 q.property.2⟩
  left_inv m := by
    apply Subtype.ext
    have h := isQClopenProjection_coefficientMultiplierEmbedding m.property
    exact qclopenMultiplier_eq_of_embedding_eq
      (coefficientMultiplierEmbedding (A := A) m.val) h.1 h.2 m.val rfl
  right_inv q := Subtype.ext
    (coefficientMultiplierEmbedding_qclopenMultiplier q.val q.property.1 q.property.2)

@[simp]
theorem multiplierProjectionEquivQClopen_apply
    (m : {m : DoubleCentralizer ℂ A // IsStarProjection m}) :
    ((multiplierProjectionEquivQClopen (A := A)) m).val = (coefficientMultiplierEmbedding (A := A)) m.val := rfl

@[simp]
theorem multiplierProjectionEquivQClopen_symm_apply
    (q : {q : CoefficientOperatorProduct A // IsQClopenProjection q}) :
    ((multiplierProjectionEquivQClopen (A := A)).symm q).val =
      qclopenMultiplier q.val q.property.1 q.property.2 := rfl

theorem multiplierProjectionEquivQClopen_injective :
    Function.Injective (multiplierProjectionEquivQClopen (A := A)) :=
  (multiplierProjectionEquivQClopen (A := A)).injective

theorem multiplierProjectionEquivQClopen_surjective :
    Function.Surjective (multiplierProjectionEquivQClopen (A := A)) :=
  (multiplierProjectionEquivQClopen (A := A)).surjective

/-- Range is the complete q-clopen family, with no extra spectrum or
dimension hypothesis. -/
theorem range_coefficientMultiplierEmbedding_projections :
    Set.range (fun m : {m : DoubleCentralizer ℂ A // IsStarProjection m} =>
      (coefficientMultiplierEmbedding (A := A)) m.val) =
        {q : CoefficientOperatorProduct A | IsQClopenProjection q} := by
  ext q
  constructor
  · rintro ⟨m, rfl⟩
    exact isQClopenProjection_coefficientMultiplierEmbedding m.property
  · intro hq
    obtain ⟨m, hm, he⟩ := (isQClopenProjection_iff_exists_multiplier_projection q).mp hq
    exact ⟨⟨m, hm⟩, he⟩

@[simp]
theorem norm_qclopenMultiplier
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)) :
    ‖qclopenMultiplier q hq hc‖ = ‖q‖ := by
  rw [← norm_coefficientMultiplierEmbedding,
    coefficientMultiplierEmbedding_qclopenMultiplier]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
