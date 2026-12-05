import MathlibAnnex.Analysis.Distribution.WeakGradient.Lipschitz
import MathlibAnnex.LinearAlgebra.Matrix.MaximalMinorFactorization
import MathlibAnnex.LinearAlgebra.Matrix.VolumeScaledMaximalMinor
import MathlibAnnex.Analysis.Normed.Operator.FiniteSup
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Derivative range and image range

The first theorem is the continuous-linear-map adapter to the existing
algebraic chart factorization. The second theorem applies the weak-gradient
bridge to the coordinates of `(id - A ∘ π) ∘ F`. A boundary point fixes the
constant. In particular, no assertion that `fderiv ℝ F` is constant is made.

Source candidate only: elaboration, build, and compiled audits are NOT_RUN.
-/

open scoped NNReal

noncomputable section

open Set MeasureTheory
open scoped Topology Matrix BigOperators

namespace MathlibAnnex

/-- A nonzero maximal-minor scale recovers an invertible right factor, its
determinant, the same source chart, and equality of the two ranges. -/
theorem ContinuousLinearMap.exists_linearEquiv_of_maximalMinors_eq_smul
    {n k : ℕ}
    (A P : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ))
    {c : ℝ} (hc : c ≠ 0)
    (hminor : MathlibAnnex.Matrix.maximalMinors (LinearMap.toMatrix' P.toLinearMap) =
      c • MathlibAnnex.Matrix.maximalMinors (LinearMap.toMatrix' A.toLinearMap))
    (rows : Fin n → Fin k)
    (hchart : MathlibAnnex.Matrix.orientedMaximalMinor
      (LinearMap.toMatrix' A.toLinearMap) rows ≠ 0) :
    ∃ L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      (∀ x, P x = A (L x)) ∧
      (LinearMap.toMatrix' L.toLinearMap).det = c ∧
      MathlibAnnex.Matrix.orientedMaximalMinor
        (LinearMap.toMatrix' P.toLinearMap) rows ≠ 0 ∧
      Set.range P = Set.range A := by
  classical
  let PA := LinearMap.toMatrix' P.toLinearMap
  let AA := LinearMap.toMatrix' A.toLinearMap
  have hprop : Matrix.MaximalMinorsProportional PA AA c := by
    intro s
    simpa [PA, AA, Matrix.maximalMinors, Pi.smul_apply, smul_eq_mul] using
      congrFun hminor s
  have horiented : Matrix.OrientedMaximalMinorsProportional PA AA c :=
    Matrix.orientedMaximalMinorsProportional_of_maximalMinorsProportional
      PA AA c hprop
  let B := Matrix.chartFactor AA PA rows
  have hBdet : B.det = c :=
    Matrix.det_chartFactor AA PA rows c hchart (horiented rows)
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    rw [hBdet]
    exact hc)
  have hproduct : AA * B = PA :=
    Matrix.mul_chartFactor_eq_of_maximalMinorsProportional PA AA c hc hprop rows hchart
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { _root_.Matrix.toLin' B with
      invFun := fun x => B⁻¹.mulVec x
      left_inv := by
        intro x
        change B⁻¹.mulVec (B.mulVec x) = x
        rw [_root_.Matrix.mulVec_mulVec, _root_.Matrix.nonsing_inv_mul B hBunit,
          _root_.Matrix.one_mulVec]
      right_inv := by
        intro x
        change B.mulVec (B⁻¹.mulVec x) = x
        rw [_root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_nonsing_inv B hBunit,
          _root_.Matrix.one_mulVec] }
  have hfactor : ∀ x, P x = A (L x) := by
    intro x
    calc
      P x = PA.mulVec x := (LinearMap.toMatrix'_mulVec P.toLinearMap x).symm
      _ = (AA * B).mulVec x := by rw [hproduct]
      _ = AA.mulVec (B.mulVec x) := by rw [_root_.Matrix.mulVec_mulVec]
      _ = A (L x) := LinearMap.toMatrix'_mulVec A.toLinearMap (L x)
  refine ⟨L, hfactor, ?_, ?_, ?_⟩
  · change (LinearMap.toMatrix' (_root_.Matrix.toLin' B)).det = c
    rw [LinearMap.toMatrix'_toLin']
    exact hBdet
  · change Matrix.orientedMaximalMinor PA rows ≠ 0
    rw [horiented rows]
    exact mul_ne_zero hc hchart
  · apply Set.Subset.antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨L x, (hfactor x).symm⟩
    · rintro y ⟨x, rfl⟩
      refine ⟨L.symm x, ?_⟩
      rw [hfactor, L.apply_symm_apply]

/-- A common signed, ball-volume-normalized maximal-minor vector recovers an
invertible factor and its exact volume identity. The statement needs neither
contraction assumptions nor an almost-isometric estimate. It retains the
specified maps and the specified nonzero chart. -/
theorem ContinuousLinearMap.exists_linearEquiv_with_volume_of_signed_ballVolumeScaledMaximalMinors_eq
    {n k : ℕ}
    (M N : MathlibAnnex.EquivalentSeminorm (Fin n → ℝ))
    (T A : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ))
    {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hcommon : σ • MathlibAnnex.Matrix.ballVolumeScaledMaximalMinors M T =
      τ • MathlibAnnex.Matrix.ballVolumeScaledMaximalMinors N A)
    (rows : Fin n → Fin k)
    (hchart : MathlibAnnex.Matrix.orientedMaximalMinor
      (LinearMap.toMatrix' A.toLinearMap) rows ≠ 0) :
    ∃ L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      (∀ x, T x = A (L x)) ∧
      (LinearMap.toMatrix' L.toLinearMap).det =
        (τ * N.closedUnitBallVolume) / (σ * M.closedUnitBallVolume) ∧
      M.closedUnitBallVolume * |(LinearMap.toMatrix' L.toLinearMap).det| =
        N.closedUnitBallVolume ∧
      MathlibAnnex.Matrix.orientedMaximalMinor
        (LinearMap.toMatrix' T.toLinearMap) rows ≠ 0 ∧
      Set.range T = Set.range A := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτabs : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hden : σ * M.closedUnitBallVolume ≠ 0 :=
    mul_ne_zero hσ0 M.closedUnitBallVolume_pos.ne'
  let c : ℝ := (τ * N.closedUnitBallVolume) / (σ * M.closedUnitBallVolume)
  have hc : c ≠ 0 := div_ne_zero
    (mul_ne_zero hτ0 N.closedUnitBallVolume_pos.ne') hden
  have hscaled :
      (σ * M.closedUnitBallVolume) •
          Matrix.maximalMinors (LinearMap.toMatrix' T.toLinearMap) =
        (τ * N.closedUnitBallVolume) •
          Matrix.maximalMinors (LinearMap.toMatrix' A.toLinearMap) := by
    simpa only [Matrix.ballVolumeScaledMaximalMinors, smul_smul] using hcommon
  have hminor : Matrix.maximalMinors (LinearMap.toMatrix' T.toLinearMap) =
      c • Matrix.maximalMinors (LinearMap.toMatrix' A.toLinearMap) := by
    have hcancel := congrArg
      (fun z : Matrix.MaximalMinorIndex n (Fin k) → ℝ =>
        (σ * M.closedUnitBallVolume)⁻¹ • z) hscaled
    simp only [smul_smul, inv_mul_cancel₀ hden, one_smul] at hcancel
    simpa only [c, div_eq_mul_inv, mul_comm] using hcancel
  obtain ⟨L, hfactor, hdet, hTchart, hrange⟩ :=
    ContinuousLinearMap.exists_linearEquiv_of_maximalMinors_eq_smul
      A T hc hminor rows hchart
  have habsc : |c| = N.closedUnitBallVolume / M.closedUnitBallVolume := by
    dsimp [c]
    rw [abs_div, abs_mul, abs_mul, hτabs, hσabs,
      abs_of_pos N.closedUnitBallVolume_pos,
      abs_of_pos M.closedUnitBallVolume_pos, one_mul, one_mul]
  have hvol : M.closedUnitBallVolume * |(LinearMap.toMatrix' L.toLinearMap).det| =
      N.closedUnitBallVolume := by
    rw [hdet, habsc]
    field_simp [M.closedUnitBallVolume_pos.ne'] <;> ring
  exact ⟨L, hfactor, hdet, hvol, hTchart, hrange⟩

/-- A common signed, ball-volume-normalized maximal-minor vector recovers the
same invertible factor together with its volume identity and almost bound.
This is an algebraic adapter; it has no boundary-isometry hypothesis.
The two contractions and the strict sphere estimate are ordinary hypotheses,
and the selected chart belongs to the displayed map `A` throughout. -/
theorem ContinuousLinearMap.exists_linearEquiv_of_signed_ballVolumeScaledMaximalMinors_eq
    {n k : ℕ}
    (M N : MathlibAnnex.EquivalentSeminorm (Fin n → ℝ))
    (T A : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ))
    {σ τ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hT : M.IsContraction T) (hA : N.IsContraction A)
    (hcommon : σ • MathlibAnnex.Matrix.ballVolumeScaledMaximalMinors M T =
      τ • MathlibAnnex.Matrix.ballVolumeScaledMaximalMinors N A)
    (rows : Fin n → Fin k)
    (hchart : MathlibAnnex.Matrix.orientedMaximalMinor
      (LinearMap.toMatrix' A.toLinearMap) rows ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hLower : ∀ y : Fin n → ℝ, N.p y = 1 → 1 - ε < ‖A y‖) :
    ∃ L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      (∀ x, T x = A (L x)) ∧
      (LinearMap.toMatrix' L.toLinearMap).det =
        (τ * N.closedUnitBallVolume) / (σ * M.closedUnitBallVolume) ∧
      M.closedUnitBallVolume * |(LinearMap.toMatrix' L.toLinearMap).det| =
        N.closedUnitBallVolume ∧
      (∀ x : Fin n → ℝ, (1 - ε) * N.p (L x) ≤ M.p x) ∧
      MathlibAnnex.Matrix.orientedMaximalMinor
        (LinearMap.toMatrix' T.toLinearMap) rows ≠ 0 ∧
      Set.range T = Set.range A := by
  obtain ⟨L, hfactor, hdet, hvol, hTchart, hrange⟩ :=
    ContinuousLinearMap.exists_linearEquiv_with_volume_of_signed_ballVolumeScaledMaximalMinors_eq
      M N T A hσ hτ hcommon rows hchart
  have hAlmost : FiniteSup.FinMapAlmostIsometric N ε A := hLower
  refine ⟨L, hfactor, hdet, hvol, ?_, hTchart, hrange⟩
  intro x
  by_cases hx : L x = 0
  · simpa [hx] using (apply_nonneg M.p x)
  · calc
      (1 - ε) * N.p (L x) ≤ ‖A (L x)‖ := (hAlmost.lower_of_ne_zero hx).le
      _ = ‖T x‖ := by rw [hfactor x]
      _ ≤ M.p x := hT x

/-- The derivative-range argument with a displayed continuous linear left
inverse. This intermediate theorem retains the original `F` and the boundary
anchor; the left inverse is constructed internally by the next theorem. -/
theorem image_subset_range_of_ae_fderiv_range_subset_of_leftInverse
    {m k : ℕ} {Q : Set (Fin (m + 1) → ℝ)}
    (hQc : IsCompact Q) (hQv : Convex ℝ Q) (hQi : (interior Q).Nonempty)
    {F : (Fin (m + 1) → ℝ) → (Fin k → ℝ)} {L : ℝ≥0}
    (hF : LipschitzWith L F)
    (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin k → ℝ))
    (π : (Fin k → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))
    (hπ : ∀ x, π (A x) = x)
    (hderiv : ∀ᵐ x ∂volume.restrict (interior Q),
      Set.range (fderiv ℝ F x) ⊆ Set.range A)
    (hboundary : Set.MapsTo F (frontier Q) (Set.range A)) :
    F '' Q ⊆ Set.range A := by
  classical
  let R : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.id ℝ (Fin k → ℝ) - A.comp π
  have hRA : ∀ x, R (A x) = 0 := by
    intro x
    simp [R, hπ x]
  let q (i : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp R
  let g (i : Fin k) : (Fin (m + 1) → ℝ) → ℝ := fun x => q i (F x)
  have hglip : ∀ i, LipschitzWith (‖q i‖₊ * L) (g i) := fun i =>
    (q i).lipschitzWith.comp hF
  have hgzero : ∀ i, ∀ᵐ x ∂volume.restrict (interior Q),
      fderiv ℝ (g i) x = 0 := by
    intro i
    filter_upwards [hderiv, ae_restrict_of_ae (hF.ae_differentiableAt (μ := volume))]
      with x hx hxd
    have hchain : fderiv ℝ (g i) x = (q i).comp (fderiv ℝ F x) :=
      ((q i).hasFDerivAt.comp x hxd.hasFDerivAt).fderiv
    rw [hchain]
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨z, hz⟩ := hx ⟨y, rfl⟩
    change (R (fderiv ℝ F x y)) i = 0
    rw [← hz, hRA]
    rfl
  have hclosure : closure (interior Q) = Q :=
    (hQv.closure_interior_eq_closure_of_nonempty_interior hQi).trans hQc.isClosed.closure_eq
  obtain ⟨x₀, hx₀⟩ := hQi
  obtain ⟨a, ha, _⟩ := hQc.exists_mem_frontier_infDist_compl_eq_dist (interior_subset hx₀)
  have haQ : a ∈ Q := hQc.isClosed.frontier_subset ha
  obtain ⟨a', ha'⟩ := hboundary ha
  have hga : ∀ i, g i a = 0 := by
    intro i
    change (R (F a)) i = 0
    rw [← ha', hRA]
    rfl
  have hgQ : ∀ i, ∀ x ∈ Q, g i x = 0 := by
    intro i
    obtain ⟨c, hc⟩ := exists_eqOn_const_of_lipschitzWith_of_ae_fderiv_eq_zero
      isOpen_interior hQv.interior.isPreconnected (hglip i) (hgzero i)
    have hcQ : ∀ x ∈ Q, g i x = c := by
      intro x hx
      have hsub : interior Q ⊆ {x | g i x = c} := fun y hy => hc hy
      have hclosed : IsClosed {x | g i x = c} :=
        isClosed_eq (hglip i).continuous continuous_const
      apply closure_minimal hsub hclosed
      simpa only [hclosure] using hx
    have hc0 : c = 0 := (hcQ a haQ).symm.trans (hga i)
    intro x hx
    exact (hcQ x hx).trans hc0
  rintro y ⟨x, hx, rfl⟩
  have hRzero : R (F x) = 0 := by
    funext i
    exact hgQ i x hx
  have hsame : F x = A (π (F x)) := by
    apply sub_eq_zero.mp
    exact hRzero
  exact ⟨π (F x), hsame.symm⟩

/-- A derivative constraint and the boundary values place the image of the
same Lipschitz map in the prescribed linear range. -/
theorem image_subset_range_of_ae_fderiv_range_subset
    {m k : ℕ} {Q : Set (Fin (m + 1) → ℝ)}
    (hQc : IsCompact Q) (hQv : Convex ℝ Q) (hQi : (interior Q).Nonempty)
    {F : (Fin (m + 1) → ℝ) → (Fin k → ℝ)} {L : ℝ≥0}
    (hF : LipschitzWith L F)
    (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin k → ℝ))
    (hA : Function.Injective A)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume.restrict (interior Q),
      Set.range (fderiv ℝ F x) ⊆ Set.range A)
    (hboundary : Set.MapsTo F (frontier Q) (Set.range A)) :
    F '' Q ⊆ Set.range A := by
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
    (f := A.toLinearMap) (LinearMap.ker_eq_bot.mpr hA)
  let π : (Fin k → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    π₀.toContinuousLinearMap
  have hπ : ∀ x, π (A x) = x := by
    intro x
    exact congrArg (fun T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) => T x) hπ₀
  exact image_subset_range_of_ae_fderiv_range_subset_of_leftInverse
    hQc hQv hQi hF A π hπ hderiv hboundary

end MathlibAnnex
