/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplierProjection
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplierRestriction

/-!
# Closed spans of recognized native multiplier projections

Q-clopen recognition passes to complex linear combinations and norm limits,
because the actual native multiplier image is norm closed. The specified
coefficient Jordan map and its literal inverse preserve these closed spans.
No assertion that an arbitrary multiplier belongs to this span is made.
In particular this result does not assume real rank zero in a general
descent theorem or substitute it for general spectral recognition.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual norm-closed complex span of all q-clopen atomic projections. -/
def qClopenClosedSpan (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] : Submodule ℂ (CoefficientOperatorProduct A) :=
  (Submodule.span ℂ {q : CoefficientOperatorProduct A | IsQClopenProjection q}).topologicalClosure

theorem isClosed_qClopenClosedSpan :
    IsClosed (qClopenClosedSpan A : Set (CoefficientOperatorProduct A)) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_qClopenClosedSpan_of_qclopen {q : CoefficientOperatorProduct A}
    (hq : IsQClopenProjection q) : q ∈ qClopenClosedSpan A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span hq)

/-- Norm limits of finite complex combinations still have an actual native
multiplier value. This uses completeness of the native multiplier algebra. -/
theorem qClopenClosedSpan_le_multiplier_range :
    qClopenClosedSpan A ≤ (coefficientMultiplierLinearIsometry (A := A)).toLinearMap.range := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    intro q hq
    exact IsQClopenProjection.mem_multiplier_range (A := A) (q := q) hq
  · exact (isometry_coefficientMultiplierEmbedding (A := A)).isClosedEmbedding.isClosed_range

theorem exists_multiplier_of_mem_qClopenClosedSpan
    {X : CoefficientOperatorProduct A} (hX : X ∈ qClopenClosedSpan A) :
    ∃! m : DoubleCentralizer ℂ A, (coefficientMultiplierEmbedding (A := A)) m = X := by
  obtain ⟨m, hm⟩ := qClopenClosedSpan_le_multiplier_range hX
  exact ⟨m, hm, fun n hn => coefficientMultiplierEmbedding_injective (A := A) (hn.trans hm.symm)⟩

variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B]
variable [PartialOrder B] [StarOrderedRing B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

theorem coefficientProductJordanEquiv_mem_qClopenClosedSpan
    {X : CoefficientOperatorProduct A} (hX : X ∈ qClopenClosedSpan A) :
    coefficientProductJordanEquiv h hj d X ∈ qClopenClosedSpan B := by
  let J := coefficientProductJordanEquiv h hj d
  have via {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (S : Set E)
      (W : Submodule ℂ F) (hw : IsClosed (W : Set F)) (ht : ∀ p ∈ S, e p ∈ W)
      {p : E} (hp : p ∈ (Submodule.span ℂ S).topologicalClosure) : e p ∈ W := by
    have hle : (Submodule.span ℂ S).topologicalClosure ≤
        W.comap e.toLinearEquiv.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        exact fun q hq => ht q hq
      · exact hw.preimage e.continuous
    exact hle hp
  exact via (E := CoefficientOperatorProduct A) (F := CoefficientOperatorProduct B)
    J {q : CoefficientOperatorProduct A | IsQClopenProjection q}
    (qClopenClosedSpan B) (isClosed_qClopenClosedSpan (A := B))
    (fun q hq => mem_qClopenClosedSpan_of_qclopen (A := B)
      ((isQClopenProjection_coefficientProductJordanEquiv_iff h hj d q).mpr hq))
    (p := X) hX

theorem coefficientProductJordanEquiv_symm_mem_qClopenClosedSpan
    {Y : CoefficientOperatorProduct B} (hY : Y ∈ qClopenClosedSpan B) :
    (coefficientProductJordanEquiv h hj d).symm Y ∈ qClopenClosedSpan A := by
  let J := coefficientProductJordanEquiv h hj d
  have via {E : Type v} {F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (S : Set E)
      (W : Submodule ℂ F) (hw : IsClosed (W : Set F)) (ht : ∀ p ∈ S, e p ∈ W)
      {p : E} (hp : p ∈ (Submodule.span ℂ S).topologicalClosure) : e p ∈ W := by
    have hle : (Submodule.span ℂ S).topologicalClosure ≤
        W.comap e.toLinearEquiv.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        exact fun q hq => ht q hq
      · exact hw.preimage e.continuous
    exact hle hp
  exact via (E := CoefficientOperatorProduct B) (F := CoefficientOperatorProduct A)
    J.symm {q : CoefficientOperatorProduct B | IsQClopenProjection q}
    (qClopenClosedSpan A) (isClosed_qClopenClosedSpan (A := A))
    (fun q hq => mem_qClopenClosedSpan_of_qclopen (A := A)
      ((isQClopenProjection_coefficientProductJordanEquiv_symm_iff h hj d q).mpr hq))
    (p := Y) hY

theorem coefficientProductJordanEquiv_mem_qClopenClosedSpan_iff
    (X : CoefficientOperatorProduct A) :
    coefficientProductJordanEquiv h hj d X ∈ qClopenClosedSpan B ↔
      X ∈ qClopenClosedSpan A := by
  constructor
  · intro hX
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      coefficientProductJordanEquiv_symm_mem_qClopenClosedSpan h hj d hX
  · exact coefficientProductJordanEquiv_mem_qClopenClosedSpan h hj d

/-- The source span and target span use the same Jordan map and inverse. -/
def coefficientQClopenClosedSpanEquiv : qClopenClosedSpan A ≃ₗᵢ[ℂ] qClopenClosedSpan B where
  toFun X := ⟨coefficientProductJordanEquiv h hj d X.val,
    coefficientProductJordanEquiv_mem_qClopenClosedSpan h hj d X.property⟩
  invFun Y := ⟨(coefficientProductJordanEquiv h hj d).symm Y.val,
    coefficientProductJordanEquiv_symm_mem_qClopenClosedSpan h hj d Y.property⟩
  left_inv X := Subtype.ext ((coefficientProductJordanEquiv h hj d).symm_apply_apply X.val)
  right_inv Y := Subtype.ext ((coefficientProductJordanEquiv h hj d).apply_symm_apply Y.val)
  map_add' X Y := Subtype.ext ((coefficientProductJordanEquiv h hj d).map_add X.val Y.val)
  map_smul' c X := Subtype.ext ((coefficientProductJordanEquiv h hj d).map_smul c X.val)
  norm_map' X := (coefficientProductJordanEquiv h hj d).norm_map X.val

@[simp]
theorem coefficientQClopenClosedSpanEquiv_apply (X : qClopenClosedSpan A) :
    (coefficientQClopenClosedSpanEquiv h hj d X).val =
      coefficientProductJordanEquiv h hj d X.val := rfl

@[simp]
theorem coefficientQClopenClosedSpanEquiv_symm_apply (Y : qClopenClosedSpan B) :
    ((coefficientQClopenClosedSpanEquiv h hj d).symm Y).val =
      (coefficientProductJordanEquiv h hj d).symm Y.val := rfl

theorem image_qClopenClosedSpan_coefficientProductJordanEquiv :
    coefficientProductJordanEquiv h hj d ''
      (qClopenClosedSpan A : Set (CoefficientOperatorProduct A)) =
        (qClopenClosedSpan B : Set (CoefficientOperatorProduct B)) := by
  apply Set.ext
  intro Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact coefficientProductJordanEquiv_mem_qClopenClosedSpan h hj d hX
  · intro hY
    exact ⟨(coefficientProductJordanEquiv h hj d).symm Y,
      coefficientProductJordanEquiv_symm_mem_qClopenClosedSpan h hj d hY,
      (coefficientProductJordanEquiv h hj d).apply_symm_apply Y⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
