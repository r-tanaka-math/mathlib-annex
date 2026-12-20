/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.FiniteSpectrumKernel
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralOrder

/-!
# Actual closed-set projections when the coordinate spectra share a finite bound

The finite set is a common containing set for the actual real spectra.
The closed-set kernel projection is identified with the ordinary continuous
calculus indicator on each finite spectrum. This proves both the real
spectral expansion and the literal finite-sum complement equations.

Finiteness concerns the spectral set only. The coordinate index family and
the Hilbert spaces may be arbitrary; zero fibers and an empty index set
are allowed. These results are a finite-spectrum subcase, not the general
spectral recognition theorem.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal BigOperators Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- The actual functional-kernel projection is the finite-spectrum zero
indicator, rather than a newly chosen projection with the same dimension. -/
theorem functionalKernelProjection_apply_eq_cfc_zeroIndicator
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (f : ℝ → ℝ) (i : ι) :
    functionalKernelProjection f X i =
      cfc (fun t : ℝ => if f t = 0 then 1 else 0) (X i) := by
  classical
  apply ContinuousLinearMap.IsStarProjection.ext
    ((isStarProjection_functionalKernelProjection f X).map (coordinateEvaluation i))
    (ContinuousLinearMap.isStarProjection_cfc_indicator_of_spectrum_subset_finset
      (X i) s (hs i) {t : ℝ | f t = 0})
  change (functionalKernelProjection f X i).toLinearMap.range =
    (cfc (fun t : ℝ => if f t = 0 then 1 else 0) (X i)).toLinearMap.range
  rw [range_functionalKernelProjection_apply,
    ContinuousLinearMap.range_cfc_zeroIndicator_of_spectrum_subset_finset
      (X i) (hX i) s (hs i) f]

/-- The distance-CFC definition, including its empty branch, agrees with
the actual finite-spectrum indicator calculus. -/
theorem closedSpectralProjection_apply_eq_cfc_indicator
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    {F : Set ℝ} (hF : IsClosed F) (i : ι) :
    closedSpectralProjection X F i =
      cfc (fun t : ℝ => if t ∈ F then 1 else 0) (X i) := by
  classical
  by_cases hne : F.Nonempty
  · rw [closedSpectralProjection_eq_functionalKernelProjection X hne,
      functionalKernelProjection_apply_eq_cfc_zeroIndicator X hX s hs]
    apply cfc_congr
    intro t ht
    simp only [← hF.mem_iff_infDist_zero hne]
  · have hFe : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst F
    simp only [closedSpectralProjection_empty, lp.coeFn_zero, Pi.zero_apply,
      Set.mem_empty_iff_false, if_false, cfc_const_zero]

/-- On the common finite spectrum, the complementary closed spectral
set is the actual identity minus the given closed spectral projection. -/
theorem closedSpectralProjection_finset_diff
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    {F : Set ℝ} (hF : IsClosed F) :
    closedSpectralProjection X ((s : Set ℝ) \ F) = identity H - closedSpectralProjection X F := by
  classical
  have hfinite : ((s : Set ℝ) \ F).Finite :=
    s.finite_toSet.subset fun _ ht => ht.1
  have hG : IsClosed ((s : Set ℝ) \ F) := hfinite.isClosed
  apply lp.ext
  funext i
  change closedSpectralProjection X ((s : Set ℝ) \ F) i =
    1 - closedSpectralProjection X F i
  rw [closedSpectralProjection_apply_eq_cfc_indicator X hX s hs hG,
    closedSpectralProjection_apply_eq_cfc_indicator X hX s hs hF,
    ← cfc_const_one ℝ (X i) (hX i),
    ← cfc_sub (fun _ : ℝ => 1) (fun t : ℝ => if t ∈ F then 1 else 0) (X i)
      continuousOn_const (ContinuousLinearMap.continuousOn_spectrum_of_subset_finset
        (X i) s (hs i) _)]
  apply cfc_congr
  intro t ht
  have hts : t ∈ (s : Set ℝ) := hs i ht
  by_cases htF : t ∈ F <;> simp only [Set.mem_diff, hts, htF, not_true_eq_false,
    not_false_eq_true, true_and, if_true, if_false, sub_self, sub_zero]

/-- The finite weighted sum computes the actual calculus value at every
coordinate, for an arbitrary real scalar function on the finite spectrum. -/
theorem sum_smul_closedSpectralProjection_singleton_apply
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (f : ℝ → ℝ) (i : ι) :
    (∑ r ∈ s, f r • closedSpectralProjection X {r}) i = cfc f (X i) := by
  classical
  change coordinateEvaluation i (∑ r ∈ s, f r • closedSpectralProjection X {r}) = _
  rw [map_sum]
  change (∑ r ∈ s, f r • closedSpectralProjection X {r} i) = cfc f (X i)
  rw [ContinuousLinearMap.cfc_eq_sum_smul_singletonIndicator_of_spectrum_subset_finset
    (X i) s (hs i) f]
  apply Finset.sum_congr rfl
  intro r hr
  rw [closedSpectralProjection_apply_eq_cfc_indicator X hX s hs isClosed_singleton]
  rfl

/-- All singleton spectral projections add to the actual identity. -/
theorem sum_closedSpectralProjection_singleton_eq_identity
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ)) :
    (∑ r ∈ s, closedSpectralProjection X {r}) = identity H := by
  classical
  apply lp.ext
  funext i
  have he := sum_smul_closedSpectralProjection_singleton_apply X hX s hs (fun _ => 1) i
  simpa only [one_smul, cfc_const_one ℝ (X i) (hX i)] using! he

/-- The source operator is the actual finite real spectral sum. -/
theorem eq_sum_smul_closedSpectralProjection_singleton
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ)) :
    X = ∑ r ∈ s, r • closedSpectralProjection X {r} := by
  classical
  apply lp.ext
  funext i
  rw [sum_smul_closedSpectralProjection_singleton_apply X hX s hs (fun r => r) i,
    cfc_id' ℝ (X i) (hX i)]

/-- The complementary projection is the actual finite sum over all other
nodes. The membership premise concerns a node in the displayed finite set. -/
theorem identity_sub_closedSpectralProjection_singleton_eq_sum_erase
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    {r : ℝ} (hr : r ∈ s) :
    identity H - closedSpectralProjection X {r} =
      ∑ t ∈ s.erase r, closedSpectralProjection X {t} := by
  classical
  have he := Finset.sum_erase_add s (fun t => closedSpectralProjection X {t}) hr
  rw [sum_closedSpectralProjection_singleton_eq_identity X hX s hs] at he
  exact (eq_sub_iff_add_eq.mpr he).symm

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
