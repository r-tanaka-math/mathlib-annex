/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proof for the weakly compact case of Bruck (1974), Theorem 1.
DOI 10.2140/pjm.1974.53.59. See also the FPP article v1, §8.3.
-/
import MathlibAnnex.Analysis.Nonexpansive.BruckPrinciple

/-!
# Retractions for finite commuting families

Finite part of the weakly compact case of Bruck, Pacific J. Math. 53 (1974).
The conditional fixed point hypothesis is applied to the orbit of a point,
which is convex, even though the fixed point set itself need not be convex.
-/

open Set
namespace MathlibAnnex.Nonexpansive

universe u v
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- A nonexpansive map having a fixed point admits a nonexpansive retraction
onto its fixed point set under the conditional fixed point property. -/
theorem exists_retraction_fixedPoints (hw : WeaklyCompact C) (hcv : Convex ℝ C)
    (hcfpp : ∀ f : C → C, LipschitzWith 1 f → (∃ x, f x = x) →
      ∀ D : Set X, D ⊆ C → D.Nonempty → IsClosed D → Convex ℝ D →
        InvariantSubset C f D → ∃ x : C, ↑x ∈ D ∧ f x = x)
    (f : C → C) (hf : LipschitzWith 1 f) (hex : ∃ x, f x = x) :
    ∃ r : C → C, LipschitzWith 1 r ∧ (∀ y, f y = y → r y = y) ∧ ∀ x, f (r x) = r x := by
  let H := {y : C | f y = y}
  apply exists_retraction_of_orbits hw H
  intro x
  obtain ⟨y, ⟨g, hg, hfix, he⟩, hy⟩ := hcfpp f hf hex (fixingOrbit H x)
    (fixingOrbit_subset H x) ⟨x, mem_fixingOrbit H x⟩
    (weaklyCompact_fixingOrbit hw H x).isClosed (convex_fixingOrbit hcv H x)
    (invariantSubset_fixingOrbit x hf (fun _ h => h))
  exact ⟨g, hg, hfix, by rw [show g x = y from Subtype.ext he]; exact hy⟩

/-- Given one finite-family retraction `r`, a map `T i` commuting with
that family preserves its common fixed points. The fixed points of
`T i ∘ r` are therefore exactly the common fixed points of the larger family. -/
theorem exists_retraction_finite_fixedPoints (hw : WeaklyCompact C) (hcv : Convex ℝ C)
    (hfpp : ∀ f : C → C, LipschitzWith 1 f → ∃ x, f x = x)
    (hcfpp : ∀ f : C → C, LipschitzWith 1 f → (∃ x, f x = x) →
      ∀ D : Set X, D ⊆ C → D.Nonempty → IsClosed D → Convex ℝ D →
        InvariantSubset C f D → ∃ x : C, ↑x ∈ D ∧ f x = x)
    {ι : Type v} (T : ι → C → C) (hT : ∀ i, LipschitzWith 1 (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (F : Finset ι) :
    ∃ r : C → C, LipschitzWith 1 r ∧ (∀ x, (∀ i ∈ F, T i x = x) → r x = x) ∧
      ∀ x i, i ∈ F → T i (r x) = r x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨id, LipschitzWith.id, fun _ _ => rfl, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨r, hr, hfix, hrange⟩ := ih
    have hcomp : LipschitzWith 1 (T i ∘ r) := by simpa using (hT i).comp hr
    obtain ⟨s, hs, hsfix, hsrange⟩ := exists_retraction_fixedPoints hw hcv hcfpp
      (T i ∘ r) hcomp (hfpp _ hcomp)
    refine ⟨s, hs, ?_, ?_⟩
    · intro x hx
      apply hsfix
      rw [Function.comp_apply, hfix x (fun j hj => hx j (Finset.mem_insert_of_mem hj))]
      exact hx i (Finset.mem_insert_self _ _)
    · intro x j hj
      have he : T i (r (s x)) = s x := hsrange x
      have hF (k : ι) (hk : k ∈ F) : T k (s x) = s x := by
        calc
          T k (s x) = T k (T i (r (s x))) := congrArg (T k) he.symm
          _ = T i (T k (r (s x))) := hcomm k i _
          _ = s x := by rw [hrange (s x) k hk, he]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [hfix _ hF] at he
      · exact hF j hj

end MathlibAnnex.Nonexpansive
