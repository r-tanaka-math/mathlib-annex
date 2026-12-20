/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proof for the weakly compact case of Bruck (1974), Theorem 1.
DOI 10.2140/pjm.1974.53.59. See also the FPP article v1, §8.3.
-/
import MathlibAnnex.Analysis.Nonexpansive.BruckAverage
import MathlibAnnex.Analysis.Nonexpansive.BruckFinite
import MathlibAnnex.Analysis.Nonexpansive.BruckReduction

/-!
# Bruck's theorem on a weakly compact convex set

This file proves the weakly compact case of R. E. Bruck Jr., *A common
fixed point theorem for a commuting family of nonexpansive mappings*,
Pacific J. Math. 53 (1974), Theorem 1. For an arbitrary index set we apply
a countable reduction directly inside an orbit of maps fixing the common
fixed points. An average of finite-family retractions then has a fixed
point in this orbit.

No convexity or weak closedness of fixed point sets is used. The maps act
on the original norm subtype, and the index type can be empty.
-/

namespace MathlibAnnex.Nonexpansive

universe u v
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {C : Set X} {ι : Type v}

/-- A common invariant closed convex subset of the domain of all the finite
retractions contains a common fixed point for the entire family. -/
theorem exists_common_fixedPoint_of_finite_retractions
    (hw : WeaklyCompact C) (hcv : Convex ℝ C)
    (hfpp : ∀ f : C → C, LipschitzWith 1 f → ∃ x, f x = x)
    (hcfpp : ∀ f : C → C, LipschitzWith 1 f → (∃ x, f x = x) →
      ∀ D : Set X, D ⊆ C → D.Nonempty → IsClosed D → Convex ℝ D →
        InvariantSubset C f D → ∃ x : C, ↑x ∈ D ∧ f x = x)
    (T : ι → C → C) (hT : ∀ i, LipschitzWith 1 (T i)) (r : Finset ι → C → C)
    (hr : ∀ F, LipschitzWith 1 (r F))
    (hfix : ∀ F x, (∀ i ∈ F, T i x = x) → r F x = x)
    (hrange : ∀ F x i, i ∈ F → T i (r F x) = r F x)
    {K : Set X} (hK : K ⊆ C) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (hinv : ∀ F, InvariantSubset C (r F) K) :
    ∃ x : C, (x : X) ∈ K ∧ ∀ i, T i x = x := by
  obtain ⟨L, J, hLK, hLne, hLcl, hLcv, hJ, hLinv, htest⟩ :=
    exists_countable_fixedPoint_tests T hT r hr hK hne hcl hconv hinv
  obtain ⟨F, hm, hF, hcover⟩ := exists_monotone_finset_cover hJ
  have hcomp (n m : ℕ) (h : n ≤ m) (x : C) : r (F n) (r (F m) x) = r (F m) x :=
    hfix _ _ fun i hi => hrange _ x i (hm h hi)
  obtain ⟨f, hf, hiff, hfInv⟩ :=
    exists_average_of_antitone hw.isClosed hw.isBounded hcv
      (fun n => r (F n)) (fun n => hr (F n)) hcomp
  obtain ⟨x, hx, hfx⟩ := hcfpp f hf (hfpp f hf) L (hLK.trans hK) hLne hLcl hLcv
    (hfInv L hLcl hLcv fun n => hLinv (F n) (hF n))
  refine ⟨x, hLK hx, htest x hx ?_⟩
  intro i hi
  obtain ⟨n, hn⟩ := hcover i hi
  have he := hrange (F n) x i hn
  rwa [(hiff x).mp hfx n] at he

/-- **Bruck's commuting family theorem**, weakly compact case. The fixed point
property and the conditional fixed point property on `C` suffice for the common
fixed points of an arbitrary commuting family of nonexpansive selfmaps to form
a nonempty nonexpansive retract of `C`. -/
theorem exists_retraction_common_fixedPoints
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hcv : Convex ℝ C)
    (hfpp : ∀ f : C → C, LipschitzWith 1 f → ∃ x, f x = x)
    (hcfpp : ∀ f : C → C, LipschitzWith 1 f → (∃ x, f x = x) →
      ∀ D : Set X, D ⊆ C → D.Nonempty → IsClosed D → Convex ℝ D →
        InvariantSubset C f D → ∃ x : C, ↑x ∈ D ∧ f x = x)
    (T : ι → C → C) (hT : ∀ i, LipschitzWith 1 (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ r : C → C, LipschitzWith 1 r ∧ (∀ x i, T i (r x) = r x) ∧
      (∀ x, (∀ i, T i x = x) → r x = x) ∧ ∃ x, ∀ i, T i x = x := by
  choose r hr hfix hrange using
    exists_retraction_finite_fixedPoints hw hcv hfpp hcfpp T hT hcomm
  let H := {y : C | ∀ i, T i y = y}
  have horb (x : C) : ∃ f : C → C, LipschitzWith 1 f ∧
      (∀ y ∈ H, f y = y) ∧ f x ∈ H := by
    have hinv (F : Finset ι) : InvariantSubset C (r F) (fixingOrbit H x) :=
      invariantSubset_fixingOrbit x (hr F) (fun y hy => hfix F y (fun i _ => hy i))
    obtain ⟨y, ⟨g, hg, hgfix, he⟩, hy⟩ :=
      exists_common_fixedPoint_of_finite_retractions hw hcv hfpp hcfpp T hT r hr hfix hrange
        (fixingOrbit_subset H x) ⟨x, mem_fixingOrbit H x⟩ (weaklyCompact_fixingOrbit hw H x).isClosed
        (convex_fixingOrbit hcv H x) hinv
    exact ⟨g, hg, hgfix, by rw [show g x = y from Subtype.ext he]; exact hy⟩
  obtain ⟨R, hR, hRfix, hRH⟩ := exists_retraction_of_orbits hw H horb
  obtain ⟨a, ha⟩ := hne
  exact ⟨R, hR, hRH, hRfix, R ⟨a, ha⟩, hRH ⟨a, ha⟩⟩

end MathlibAnnex.Nonexpansive
