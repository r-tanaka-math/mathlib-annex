/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralBounds
import MathlibAnnex.Analysis.CStarAlgebra.Projection.ChainApproximation
import MathlibAnnex.Analysis.CStarAlgebra.Projection.SpectralIntegral
import MathlibAnnex.Analysis.VonNeumannAlgebra.Generated
import MathlibAnnex.Analysis.VonNeumannAlgebra.Projection.SpectralLowerCut
import Mathlib.Tactic.Ring

/-!
# Actual finite spectral steps approximate arbitrary operator families

The half-line projections here are the original distance-kernel projections.
Their compression bounds follow by identifying them with the actual
support-based cuts in the full operator algebra of each coordinate.
We generate this concrete von Neumann algebra from the top star subalgebra.
Its inclusion of every operator follows from `subset_generated`, with no
change to the operator obtained by coercing the resulting subtype element.
Uniform finite step approximation follows for every bounded self-adjoint
family. No coordinate spectrum is assumed finite; zero fibers and an
empty coordinate family are retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
noncomputable section
open Set Filter Topology
open scoped BigOperators ENNReal

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- The given distance-kernel projection is the represented actual
lower cutoff in the whole operator algebra of the same coordinate. -/
theorem closedSpectralProjection_Iic_eq_spectralLowerCut
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) (t : ℝ) (i : ι) :
    closedSpectralProjection X (Iic t) i =
      (VonNeumannAlgebra.spectralLowerCut
        (VonNeumannAlgebra.generated (⊤ : StarSubalgebra ℂ (H i →L[ℂ] H i)))
        ⟨X i, VonNeumannAlgebra.subset_generated (⊤ : StarSubalgebra ℂ (H i →L[ℂ] H i))
          (show X i ∈ (⊤ : StarSubalgebra ℂ (H i →L[ℂ] H i)) from Set.mem_univ (X i))⟩
        t : H i →L[ℂ] H i) := by
  let S : StarSubalgebra ℂ (H i →L[ℂ] H i) := ⊤
  let M : VonNeumannAlgebra (H i) := VonNeumannAlgebra.generated S
  have hmem : X i ∈ S := Set.mem_univ (X i)
  let a : M.toStarSubalgebra := ⟨X i, VonNeumannAlgebra.subset_generated S hmem⟩
  have hcoe : (a : H i →L[ℂ] H i) = X i := rfl
  have ha : IsSelfAdjoint a := by
    apply Subtype.ext
    change star (a : H i →L[ℂ] H i) = (a : H i →L[ℂ] H i)
    rw [hcoe]
    exact (hX i).star_eq
  rw [closedSpectralProjection_eq_functionalKernelProjection X (F := Iic t)
    ⟨t, Set.mem_Iic.mpr le_rfl⟩]
  exact (VonNeumannAlgebra.coe_spectralLowerCut_eq_infDistKernel M a ha t).symm

theorem commute_closedSpectralProjection_Iic
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) (t : ℝ) (i : ι) :
    Commute (closedSpectralProjection X (Iic t) i) (X i) := by
  let S : StarSubalgebra ℂ (H i →L[ℂ] H i) := ⊤
  let M : VonNeumannAlgebra (H i) := VonNeumannAlgebra.generated S
  have hmem : X i ∈ S := Set.mem_univ (X i)
  let a : M.toStarSubalgebra := ⟨X i, VonNeumannAlgebra.subset_generated S hmem⟩
  have ha : IsSelfAdjoint a := by
    apply Subtype.ext
    exact (hX i).star_eq
  rw [closedSpectralProjection_Iic_eq_spectralLowerCut X hX t i]
  exact (VonNeumannAlgebra.commute_spectralLowerCut M a ha t).map M.toStarSubalgebra.subtype

/-- Actual upper compression on the lower half-line projection. -/
theorem closedSpectralProjection_Iic_mul_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) (t : ℝ) (i : ι) :
    closedSpectralProjection X (Iic t) i * X i ≤ t • closedSpectralProjection X (Iic t) i := by
  let S : StarSubalgebra ℂ (H i →L[ℂ] H i) := ⊤
  let M : VonNeumannAlgebra (H i) := VonNeumannAlgebra.generated S
  have hmem : X i ∈ S := Set.mem_univ (X i)
  let a : M.toStarSubalgebra := ⟨X i, VonNeumannAlgebra.subset_generated S hmem⟩
  have ha : IsSelfAdjoint a := by
    apply Subtype.ext
    exact (hX i).star_eq
  have h := VonNeumannAlgebra.spectralLowerCut_mul_le M a ha t
  change (VonNeumannAlgebra.spectralLowerCut M a t : H i →L[ℂ] H i) * X i ≤
    t • (VonNeumannAlgebra.spectralLowerCut M a t : H i →L[ℂ] H i) at h
  rw [closedSpectralProjection_Iic_eq_spectralLowerCut X hX t i]
  exact h

/-- Actual lower compression on the complement of the same projection. -/
theorem smul_one_sub_closedSpectralProjection_Iic_le_mul
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) (t : ℝ) (i : ι) :
    t • (1 - closedSpectralProjection X (Iic t) i) ≤
      (1 - closedSpectralProjection X (Iic t) i) * X i := by
  let S : StarSubalgebra ℂ (H i →L[ℂ] H i) := ⊤
  let M : VonNeumannAlgebra (H i) := VonNeumannAlgebra.generated S
  have hmem : X i ∈ S := Set.mem_univ (X i)
  let a : M.toStarSubalgebra := ⟨X i, VonNeumannAlgebra.subset_generated S hmem⟩
  have ha : IsSelfAdjoint a := by
    apply Subtype.ext
    exact (hX i).star_eq
  have h := VonNeumannAlgebra.smul_one_sub_spectralLowerCut_le_mul M a ha t
  change t • (1 - (VonNeumannAlgebra.spectralLowerCut M a t : H i →L[ℂ] H i)) ≤
    (1 - (VonNeumannAlgebra.spectralLowerCut M a t : H i →L[ℂ] H i)) * X i at h
  rw [closedSpectralProjection_Iic_eq_spectralLowerCut X hX t i]
  exact h

/-- For a positive actual family, the initial lower cut at zero is a
kernel projection and annihilates the source itself. It need not be zero. -/
theorem closedSpectralProjection_Iic_zero_mul_of_nonneg
    (X : OperatorBoundedProduct H) (hX : ∀ i, 0 ≤ X i) (i : ι) :
    closedSpectralProjection X (Iic 0) i * X i = 0 := by
  let S : StarSubalgebra ℂ (H i →L[ℂ] H i) := ⊤
  let M : VonNeumannAlgebra (H i) := VonNeumannAlgebra.generated S
  have hmem : X i ∈ S := Set.mem_univ (X i)
  let a : M.toStarSubalgebra := ⟨X i, VonNeumannAlgebra.subset_generated S hmem⟩
  have ha : 0 ≤ a := by
    change 0 ≤ X i
    exact hX i
  have hn : a⁻ = 0 := (CFC.negPart_eq_zero_iff a ha.isSelfAdjoint).mpr ha
  have hz : VonNeumannAlgebra.spectralLowerCut M a 0 * a = 0 := by
    simpa only [zero_smul, sub_zero, hn, sub_self] using
      VonNeumannAlgebra.spectralLowerCut_mul M a ha.isSelfAdjoint 0
  rw [closedSpectralProjection_Iic_eq_spectralLowerCut X (fun j => (hX j).isSelfAdjoint) 0 i]
  exact congrArg (fun z : M.toStarSubalgebra => (z : H i →L[ℂ] H i)) hz

/-- The actual finite lower-endpoint spectral sum in the bounded family. -/
def spectralStep (X : OperatorBoundedProduct H) (t : ℕ → ℝ) (n : ℕ) :
    OperatorBoundedProduct H :=
  ∑ j ∈ Finset.range n, t j •
    (closedSpectralProjection X (Iic (t (j + 1))) - closedSpectralProjection X (Iic (t j)))

@[simp]
theorem spectralStep_apply (X : OperatorBoundedProduct H) (t : ℕ → ℝ) (n : ℕ) (i : ι) :
    spectralStep X t n i = _root_.CStarAlgebra.projectionChainStep
      (fun j => closedSpectralProjection X (Iic (t j)) i) t n := by
  simp only [spectralStep, _root_.CStarAlgebra.projectionChainStep,
    _root_.CStarAlgebra.projectionChainIncrement, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply]

/-- Uniform operator-norm error from an actual partition covering the
whole norm interval. This covers arbitrary infinite spectra. -/
theorem norm_sub_spectralStep_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    (hleft : t 0 < -‖X‖) (hright : ‖X‖ ≤ t n)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j < n, t (j + 1) - t j ≤ ε) :
    ‖X - spectralStep X t n‖ ≤ ε := by
  apply (norm_le_iff _ hε).mpr
  intro i
  change ‖X i - spectralStep X t n i‖ ≤ ε
  rw [spectralStep_apply]
  let P : ℕ → (H i →L[ℂ] H i) := fun j => closedSpectralProjection X (Iic (t j)) i
  have hP : ∀ j, IsStarProjection (P j) := fun j =>
    (isStarProjection_closedSpectralProjection X (Iic (t j))).map (coordinateEvaluation i)
  have hmono : Monotone P := by
    intro j k hjk
    exact closedSpectralProjection_mono X (F := Iic (t j)) (G := Iic (t k))
      (fun _ hx => Set.mem_Iic.mpr ((Set.mem_Iic.mp hx).trans (ht hjk))) i
  have hzero : P 0 = 0 := congrArg (fun Y : OperatorBoundedProduct H => Y i)
    (closedSpectralProjection_Iic_eq_zero X hX hleft)
  have hone : P n = 1 := congrArg (fun Y : OperatorBoundedProduct H => Y i)
    (closedSpectralProjection_Iic_eq_identity X hright)
  exact _root_.CStarAlgebra.norm_sub_projectionChainStep_le_mesh P hP hmono
    (X i) (hX i) (fun j => commute_closedSpectralProjection_Iic X hX (t j) i)
    t n hzero hone
    (fun j => smul_one_sub_closedSpectralProjection_Iic_le_mul X hX (t j) i)
    (fun j => closedSpectralProjection_Iic_mul_le X hX (t j) i) hε hmesh

/-- Actual arbitrary-spectrum finite approximation: a positive requested
error supplies an explicit affine grid and a sufficiently long finite run. -/
theorem exists_spectralStep_norm_sub_le
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ → ℝ) (n : ℕ), Monotone t ∧ t 0 < -‖X‖ ∧ ‖X‖ ≤ t n ∧
      (∀ j < n, t (j + 1) - t j = ε) ∧ ‖X - spectralStep X t n‖ ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * ‖X‖ + 1) / ε)
  let t : ℕ → ℝ := fun j => -‖X‖ - 1 + (j : ℝ) * ε
  have ht : Monotone t := by
    intro j k hjk
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hε.le) _
  have hleft : t 0 < -‖X‖ := by dsimp [t]; simp only [Nat.cast_zero, zero_mul, add_zero]; linarith
  have hright : ‖X‖ ≤ t n := by
    have hmul : 2 * ‖X‖ + 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    dsimp [t]
    linarith
  have hmesh : ∀ j : ℕ, t (j + 1) - t j = ε := by
    intro j
    dsimp [t]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨t, n, ht, hleft, hright, fun j _ => hmesh j, ?_⟩
  exact norm_sub_spectralStep_le X hX t ht n hleft hright hε.le
    (fun j _ => (hmesh j).le)

/-- One specified nested family of finite steps converges in the actual
bounded-product norm to the original arbitrary-spectrum family. -/
theorem tendsto_spectralStep_dyadic
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) :
    Tendsto (fun n : ℕ => spectralStep X
      (_root_.CStarAlgebra.projectionDyadicGrid (-‖X‖ - 1) (2 * (‖X‖ + 1)) n) (2 ^ n))
      atTop (𝓝 X) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (g := fun n : ℕ => 2 * (‖X‖ + 1) / (2 : ℝ) ^ n)
  · exact Filter.Eventually.of_forall fun n => norm_nonneg _
  · apply Filter.Eventually.of_forall
    intro n
    rw [norm_sub_rev]
    apply norm_sub_spectralStep_le X hX
      (_root_.CStarAlgebra.projectionDyadicGrid (-‖X‖ - 1) (2 * (‖X‖ + 1)) n)
      (_root_.CStarAlgebra.monotone_projectionDyadicGrid _ _ (by positivity) n) (2 ^ n)
      (ε := 2 * (‖X‖ + 1) / (2 : ℝ) ^ n)
    · rw [_root_.CStarAlgebra.projectionDyadicGrid_zero]
      linarith
    · rw [_root_.CStarAlgebra.projectionDyadicGrid_last]
      linarith
    · positivity
    · intro j hj
      exact (_root_.CStarAlgebra.projectionDyadicGrid_succ_sub _ _ n j).le
  · exact _root_.CStarAlgebra.tendsto_projectionDyadicMesh_zero (2 * (‖X‖ + 1))

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
