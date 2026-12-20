/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralApproximation
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralPullback
import MathlibAnnex.Analysis.CStarAlgebra.Projection.AffineChain
import MathlibAnnex.Analysis.InnerProductSpace.KernelCommutation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Basic

/-!
# Actual positive open lower and closed upper spectral steps

The lower sum uses positive weights on complements of closed lower
half-line projections. The upper sum uses positive weights on closed
upper half-line projections and the explicit identity. Their scalar mesh
is kept explicit; endpoint eigenprojections are retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
noncomputable section
open Set
open scoped BigOperators ENNReal

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

local instance spectralStepKernelComplete (i : ι) (T : H i →L[ℂ] H i) : CompleteSpace T.ker :=
  T.isClosed_ker.completeSpace_coe

/-- Reflection of the same actual family in a scalar height. -/
def positiveSpectralReflection (X : OperatorBoundedProduct H) (M : ℝ) :
    OperatorBoundedProduct H := M • identity H - X

@[simp]
theorem positiveSpectralReflection_apply (X : OperatorBoundedProduct H) (M : ℝ) (i : ι) :
    positiveSpectralReflection X M i = M • (1 : H i →L[ℂ] H i) - X i := rfl

theorem le_smul_one_of_norm_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {M : ℝ} (hM : ‖X‖ ≤ M) : ∀ i, X i ≤ M • (1 : H i →L[ℂ] H i) := by
  intro i
  calc
    X i ≤ ‖X i‖ • (1 : H i →L[ℂ] H i) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using
        IsSelfAdjoint.le_algebraMap_norm_self (X i) (hX i)
    _ ≤ M • (1 : H i →L[ℂ] H i) := smul_le_smul_of_nonneg_right
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero X i).trans hM) (IsStarProjection.one _).nonneg

theorem positiveSpectralReflection_nonneg
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i) {M : ℝ} (hM : ‖X‖ ≤ M) :
    ∀ i, 0 ≤ positiveSpectralReflection X M i := by
  intro i
  exact sub_nonneg.mpr (le_smul_one_of_norm_le X (fun j => (hX j).isSelfAdjoint) hM i)

theorem norm_positiveSpectralReflection_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i) {M : ℝ} (hM : ‖X‖ ≤ M) :
    ‖positiveSpectralReflection X M‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg X).trans hM
  apply (norm_le_iff _ hM0).mpr
  intro i
  apply (_root_.CStarAlgebra.norm_le_iff_le_algebraMap
    (positiveSpectralReflection X M i) hM0 (positiveSpectralReflection_nonneg X hX hM i)).mpr
  simpa only [positiveSpectralReflection_apply, Algebra.algebraMap_eq_smul_one] using
    sub_le_self (M • (1 : H i →L[ℂ] H i)) (hX i)

/-- A positive-weight finite sum of the actual open upper cuts. -/
def positiveSpectralLowerStep (X : OperatorBoundedProduct H) (δ : ℝ) (n : ℕ) :
    OperatorBoundedProduct H :=
  δ • ∑ j ∈ Finset.range n,
    (identity H - closedSpectralProjection X (Iic (((j + 1 : ℕ) : ℝ) * δ)))

/-- A positive-weight finite sum of actual closed upper cuts. The
leading identity term is itself a closed spectral projection of `univ`. -/
def positiveSpectralUpperStep (X : OperatorBoundedProduct H) (δ : ℝ) (n : ℕ) :
    OperatorBoundedProduct H :=
  δ • identity H + δ • ∑ j ∈ Finset.range n,
    closedSpectralProjection X
      (Ici ((((n + 1 : ℕ) : ℝ) * δ) - (((j + 1 : ℕ) : ℝ) * δ)))

/-- The upper sum has the same ascending thresholds as the lower sum.
The literal finite reflection is only a reindexing of the same values. -/
theorem positiveSpectralUpperStep_eq_same_thresholds
    (X : OperatorBoundedProduct H) (δ : ℝ) (n : ℕ) :
    positiveSpectralUpperStep X δ n = δ • identity H +
      δ • ∑ j ∈ Finset.range n, closedSpectralProjection X (Ici (((j + 1 : ℕ) : ℝ) * δ)) := by
  unfold positiveSpectralUpperStep
  congr 1
  congr 1
  calc
    (∑ j ∈ Finset.range n, closedSpectralProjection X
        (Ici ((((n + 1 : ℕ) : ℝ) * δ) - (((j + 1 : ℕ) : ℝ) * δ)))) =
        ∑ j ∈ Finset.range n, closedSpectralProjection X
          (Ici ((((n - 1 - j + 1 : ℕ) : ℝ) * δ))) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply congrArg (fun t : ℝ => closedSpectralProjection X (Ici t))
      have hjn : j < n := Finset.mem_range.mp hj
      have hnat : n - 1 - j + 1 = n - j := by omega
      rw [hnat, Nat.cast_sub (Nat.le_of_lt hjn)]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    _ = ∑ j ∈ Finset.range n, closedSpectralProjection X (Ici (((j + 1 : ℕ) : ℝ) * δ)) :=
      Finset.sum_range_reflect (fun j => closedSpectralProjection X (Ici (((j + 1 : ℕ) : ℝ) * δ))) n

/-- The actual strict upper cut lies below the actual closed upper cut
at the same endpoint. This follows from positive/negative part products,
including the possible endpoint eigenspace. -/
theorem one_sub_closedSpectralProjection_Iic_le_Ici
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) (t : ℝ) :
    ∀ i, 1 - closedSpectralProjection X (Iic t) i ≤ closedSpectralProjection X (Ici t) i := by
  intro i
  rw [closedSpectralProjection_eq_functionalKernelProjection X (F := Iic t) ⟨t, Set.mem_Iic.mpr le_rfl⟩,
    closedSpectralProjection_eq_functionalKernelProjection X (F := Ici t) ⟨t, Set.mem_Ici.mpr le_rfl⟩]
  change 1 - (cfc (fun x : ℝ => Metric.infDist x (Iic t)) (X i)).ker.starProjection ≤
    (cfc (fun x : ℝ => Metric.infDist x (Ici t)) (X i)).ker.starProjection
  rw [CFC.cfc_infDist_Iic (X i) (hX i) t, CFC.cfc_infDist_Ici (X i) (hX i) t]
  exact ContinuousLinearMap.one_sub_ker_starProjection_le_ker_starProjection
    (X i - t • 1)⁺ (X i - t • 1)⁻ (CFC.negPart_nonneg _).isSelfAdjoint
    (CFC.posPart_mul_negPart _)

theorem positiveSpectralLowerStep_nonneg
    (X : OperatorBoundedProduct H) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ i, 0 ≤ positiveSpectralLowerStep X δ n i := by
  intro i
  simp only [positiveSpectralLowerStep, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_sub, Pi.sub_apply, identity_apply]
  apply smul_nonneg hδ
  apply Finset.sum_nonneg
  intro j hj
  exact ((isStarProjection_closedSpectralProjection X _).map (coordinateEvaluation i)).one_sub.nonneg

theorem positiveSpectralUpperStep_nonneg
    (X : OperatorBoundedProduct H) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ i, 0 ≤ positiveSpectralUpperStep X δ n i := by
  intro i
  simp only [positiveSpectralUpperStep, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, identity_apply]
  apply add_nonneg (smul_nonneg hδ (IsStarProjection.one _).nonneg)
  apply smul_nonneg hδ
  apply Finset.sum_nonneg
  intro j hj
  exact ((isStarProjection_closedSpectralProjection X _).map (coordinateEvaluation i)).nonneg

/-- Termwise open/closed inclusion gives an actual lower/upper order
before the approximation bounds are used. -/
theorem positiveSpectralLowerStep_le_upper
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ i, positiveSpectralLowerStep X δ n i ≤ positiveSpectralUpperStep X δ n i := by
  intro i
  rw [positiveSpectralUpperStep_eq_same_thresholds]
  simp only [positiveSpectralLowerStep, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_sub, Pi.sub_apply, identity_apply]
  have hsum : (∑ j ∈ Finset.range n,
      (1 - closedSpectralProjection X (Iic (((j + 1 : ℕ) : ℝ) * δ)) i)) ≤
      ∑ j ∈ Finset.range n,
        closedSpectralProjection X (Ici (((j + 1 : ℕ) : ℝ) * δ)) i :=
    Finset.sum_le_sum fun j hj => one_sub_closedSpectralProjection_Iic_le_Ici X hX _ i
  exact (smul_le_smul_of_nonneg_left hsum hδ).trans
    (le_add_of_nonneg_left (smul_nonneg hδ (IsStarProjection.one _).nonneg))

private theorem positiveSpectralUpperStep_eq_sub_lower_of_reflection
    (X Y : OperatorBoundedProduct H) (δ : ℝ) (n : ℕ)
    (hR : ∀ t : ℝ, closedSpectralProjection Y (Iic t) =
      closedSpectralProjection X (Ici ((((n + 1 : ℕ) : ℝ) * δ) - t))) :
    positiveSpectralUpperStep X δ n = (((n + 1 : ℕ) : ℝ) * δ) • identity H -
      positiveSpectralLowerStep Y δ n := by
  unfold positiveSpectralUpperStep positiveSpectralLowerStep
  simp only [hR]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul, mul_comm δ (n : ℝ)]
  abel

/-- Finite summation by parts identifies the open lower sum with the
same actual lower-endpoint approximation from the projection chain. -/
theorem spectralStep_affine_eq_positiveSpectralLowerStep
    (X : OperatorBoundedProduct H) (δ : ℝ) (n : ℕ)
    (hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ)) :
    spectralStep X (fun j => (j : ℝ) * δ) (n + 1) = positiveSpectralLowerStep X δ n :=
  _root_.CStarAlgebra.projectionChainStep_affine_zero_eq_sum_complements
    (fun j => closedSpectralProjection X (Iic ((j : ℝ) * δ))) (identity H) δ n
    (closedSpectralProjection_Iic_eq_identity X hheight)

theorem positiveSpectralLowerStep_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ)) :
    ∀ i, positiveSpectralLowerStep X δ n i ≤ X i := by
  intro i
  rw [← spectralStep_affine_eq_positiveSpectralLowerStep X δ n hheight, spectralStep_apply]
  apply _root_.CStarAlgebra.projectionChainStep_le_source_of_initial_mul_eq_zero
    (fun j => closedSpectralProjection X (Iic ((j : ℝ) * δ)) i)
    (fun j => (isStarProjection_closedSpectralProjection X (Iic ((j : ℝ) * δ))).map
      (coordinateEvaluation i))
    (fun j k hjk => closedSpectralProjection_mono X
      (F := Iic ((j : ℝ) * δ)) (G := Iic ((k : ℝ) * δ))
      (fun _ hx => Set.mem_Iic.mpr ((Set.mem_Iic.mp hx).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hδ))) i)
    (X i) (fun j => commute_closedSpectralProjection_Iic X (fun k => (hX k).isSelfAdjoint) ((j : ℝ) * δ) i)
    (fun j => (j : ℝ) * δ) (n + 1)
  · simpa only [Nat.cast_zero, zero_mul] using closedSpectralProjection_Iic_zero_mul_of_nonneg X hX i
  · exact congrArg (fun Y : OperatorBoundedProduct H => Y i)
      (closedSpectralProjection_Iic_eq_identity X hheight)
  · exact fun j => smul_one_sub_closedSpectralProjection_Iic_le_mul X
      (fun k => (hX k).isSelfAdjoint) ((j : ℝ) * δ) i

/-- The actual lower sum misses the positive source by at most one
mesh. This includes its nonzero zero-eigenvalue kernel projection. -/
theorem le_positiveSpectralLowerStep_add_mesh
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ)) :
    ∀ i, X i ≤ positiveSpectralLowerStep X δ n i + δ • (1 : H i →L[ℂ] H i) := by
  intro i
  rw [← spectralStep_affine_eq_positiveSpectralLowerStep X δ n hheight, spectralStep_apply]
  apply _root_.CStarAlgebra.source_le_projectionChainStep_add_mesh_of_initial_mul_eq_zero
    (fun j => closedSpectralProjection X (Iic ((j : ℝ) * δ)) i)
    (fun j => (isStarProjection_closedSpectralProjection X (Iic ((j : ℝ) * δ))).map
      (coordinateEvaluation i))
    (fun j k hjk => closedSpectralProjection_mono X
      (F := Iic ((j : ℝ) * δ)) (G := Iic ((k : ℝ) * δ))
      (fun _ hx => Set.mem_Iic.mpr ((Set.mem_Iic.mp hx).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hδ))) i)
    (X i) (fun j => commute_closedSpectralProjection_Iic X (fun k => (hX k).isSelfAdjoint) ((j : ℝ) * δ) i)
    (fun j => (j : ℝ) * δ) (n + 1)
  · simpa only [Nat.cast_zero, zero_mul] using closedSpectralProjection_Iic_zero_mul_of_nonneg X hX i
  · exact congrArg (fun Y : OperatorBoundedProduct H => Y i)
      (closedSpectralProjection_Iic_eq_identity X hheight)
  · exact fun j => closedSpectralProjection_Iic_mul_le X (fun k => (hX k).isSelfAdjoint) ((j : ℝ) * δ) i
  · exact hδ
  · intro j hj
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
    exact le_rfl

/-- The closed upper sum is the literal complement of the open lower
sum for the actual reflected family. The supplier is the proved continuous
spectral pullback, specialized to the affine reflection. -/
theorem positiveSpectralUpperStep_eq_sub_lower_reflection
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) (δ : ℝ) (n : ℕ) :
    positiveSpectralUpperStep X δ n = (((n + 1 : ℕ) : ℝ) * δ) • identity H -
      positiveSpectralLowerStep (positiveSpectralReflection X (((n + 1 : ℕ) : ℝ) * δ)) δ n := by
  apply positiveSpectralUpperStep_eq_sub_lower_of_reflection
  intro t
  exact closedSpectralProjection_const_sub_Iic _ t X hX

theorem le_positiveSpectralUpperStep
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ)) :
    ∀ i, X i ≤ positiveSpectralUpperStep X δ n i := by
  intro i
  rw [positiveSpectralUpperStep_eq_sub_lower_reflection X (fun j => (hX j).isSelfAdjoint)]
  change X i ≤ (((n + 1 : ℕ) : ℝ) * δ) • (1 : H i →L[ℂ] H i) -
    positiveSpectralLowerStep (positiveSpectralReflection X (((n + 1 : ℕ) : ℝ) * δ)) δ n i
  apply le_sub_comm.mp
  exact positiveSpectralLowerStep_le (positiveSpectralReflection X _)
    (positiveSpectralReflection_nonneg X hX hheight) hδ n
    (norm_positiveSpectralReflection_le X hX hheight) i

theorem positiveSpectralUpperStep_le_add_mesh
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ)) :
    ∀ i, positiveSpectralUpperStep X δ n i ≤ X i + δ • (1 : H i →L[ℂ] H i) := by
  intro i
  have hy := le_positiveSpectralLowerStep_add_mesh (positiveSpectralReflection X _)
    (positiveSpectralReflection_nonneg X hX hheight) hδ n
    (norm_positiveSpectralReflection_le X hX hheight) i
  rw [positiveSpectralUpperStep_eq_sub_lower_reflection X (fun j => (hX j).isSelfAdjoint)]
  change (((n + 1 : ℕ) : ℝ) * δ) • (1 : H i →L[ℂ] H i) -
    positiveSpectralLowerStep (positiveSpectralReflection X (((n + 1 : ℕ) : ℝ) * δ)) δ n i ≤ _
  let m : ℝ := ((n + 1 : ℕ) : ℝ) * δ
  let D : H i →L[ℂ] H i := δ • (1 : H i →L[ℂ] H i)
  let C : H i →L[ℂ] H i := m • (1 : H i →L[ℂ] H i)
  let Y := positiveSpectralLowerStep (positiveSpectralReflection X m) δ n i
  have hr : C - X i ≤ Y + D := hy
  calc
    C - Y = (C - (Y + D)) + D := by abel
    _ ≤ (C - (C - X i)) + D := add_le_add (sub_le_sub_left hr C) le_rfl
    _ = X i + D := by rw [sub_sub_cancel]

/-- The endpoint-sensitive pair has gap at most twice its scalar mesh.
Taking mesh `ε/2` gives an arbitrary requested error `ε`. -/
theorem positiveSpectralUpperStep_sub_lower_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ)) :
    ∀ i, positiveSpectralUpperStep X δ n i - positiveSpectralLowerStep X δ n i ≤
      (2 * δ) • (1 : H i →L[ℂ] H i) := by
  intro i
  have hu := positiveSpectralUpperStep_le_add_mesh X hX hδ n hheight i
  have hl := le_positiveSpectralLowerStep_add_mesh X hX hδ n hheight i
  calc
    positiveSpectralUpperStep X δ n i - positiveSpectralLowerStep X δ n i ≤
        ((positiveSpectralLowerStep X δ n i + δ • (1 : H i →L[ℂ] H i)) +
          δ • (1 : H i →L[ℂ] H i)) - positiveSpectralLowerStep X δ n i :=
      sub_le_sub_right (hu.trans (add_le_add hl le_rfl)) _
    _ = (2 * δ) • (1 : H i →L[ℂ] H i) := by rw [two_mul, add_smul]; abel

theorem norm_positiveSpectralUpperStep_sub_lower_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ)) :
    ‖positiveSpectralUpperStep X δ n - positiveSpectralLowerStep X δ n‖ ≤ 2 * δ := by
  have hδ2 : 0 ≤ 2 * δ := mul_nonneg (by norm_num) hδ
  apply (norm_le_iff _ hδ2).mpr
  intro i
  apply (_root_.CStarAlgebra.norm_le_iff_le_algebraMap
    (positiveSpectralUpperStep X δ n i - positiveSpectralLowerStep X δ n i) hδ2
    (sub_nonneg.mpr (positiveSpectralLowerStep_le_upper X
      (fun j => (hX j).isSelfAdjoint) hδ n i))).mpr
  simpa only [Algebra.algebraMap_eq_smul_one] using
    positiveSpectralUpperStep_sub_lower_le X hX hδ n hheight i

/-- An arbitrary requested error has actual open lower and closed upper
finite sums around the same positive family, with an explicit norm gap. -/
theorem exists_positiveSpectralStepPair
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ) ∧
      (∀ i, positiveSpectralLowerStep X δ n i ≤ X i ∧
        X i ≤ positiveSpectralUpperStep X δ n i ∧
        0 ≤ positiveSpectralUpperStep X δ n i - positiveSpectralLowerStep X δ n i ∧
        positiveSpectralUpperStep X δ n i - positiveSpectralLowerStep X δ n i ≤
          ε • (1 : H i →L[ℂ] H i)) ∧
      ‖positiveSpectralUpperStep X δ n - positiveSpectralLowerStep X δ n‖ ≤ ε := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨n, hn⟩ := exists_nat_gt (‖X‖ / δ)
  have hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ) := by
    have hmul : ‖X‖ < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith
  have he : 2 * δ = ε := by dsimp [δ]; ring
  refine ⟨δ, n, hδ, hheight, ?_, ?_⟩
  · intro i
    refine ⟨positiveSpectralLowerStep_le X hX hδ.le n hheight i,
      le_positiveSpectralUpperStep X hX hδ.le n hheight i,
      sub_nonneg.mpr (positiveSpectralLowerStep_le_upper X
        (fun j => (hX j).isSelfAdjoint) hδ.le n i), ?_⟩
    simpa only [he] using positiveSpectralUpperStep_sub_lower_le X hX hδ.le n hheight i
  · simpa only [he] using norm_positiveSpectralUpperStep_sub_lower_le X hX hδ.le n hheight

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
