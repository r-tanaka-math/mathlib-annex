/-
New Lean proofs for the Exact Mathematics with AI FPP note, version 1,
§8.3, Corollary 8.2. Apache-2.0, see LICENSE.
-/
import MathlibAnnex.Analysis.Nonexpansive.GeometricFixedPoint
import MathlibAnnex.Analysis.Nonexpansive.Bruck

/-!
# Common fixed points of commuting families

Apply the geometric fixed-point theorem to a nonempty closed convex invariant
section of the original domain. This gives Bruck's conditional fixed-point
hypothesis even without requiring a prior fixed point. The family can have
arbitrary cardinality, including zero.
-/

namespace MathlibAnnex.Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- On a weakly compact domain in a space with the small-slice property, every
nonempty closed convex invariant subset contains a fixed point. The equation
holds in the original domain. -/
theorem exists_fixedPoint_mem_of_hasSmallSliceProperty (hX : HasSmallSliceProperty X)
    {C : Set X} (hw : WeaklyCompact C) (f : C → C) (hf : LipschitzWith 1 f)
    {D : Set X} (hDC : D ⊆ C) (hne : D.Nonempty) (hcl : IsClosed D) (hcv : Convex ℝ D)
    (hinv : InvariantSubset C f D) : ∃ x : C, (x : X) ∈ D ∧ f x = x := by
  let e : D → C := fun x => ⟨x.val, hDC x.property⟩
  let g : D → D := fun x => ⟨f (e x), hinv (e x) x.property⟩
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.mk_one
    intro x y
    change dist (f (e x)) (f (e y)) ≤ dist (e x) (e y)
    simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul (e x) (e y)
  obtain ⟨x, hx⟩ := exists_fixedPoint_of_hasSmallSliceProperty hX D hne
    (hw.of_isClosed_convex_subset hcl hcv hDC) hcv g hg
  exact ⟨e x, x.property, Subtype.ext (congrArg (Subtype.val : D → X) hx)⟩

/-- Corollary 8.2. In a Banach space with the geometric small-slice property,
the common fixed points of any commuting family of nonexpansive selfmaps of a
nonempty weakly compact convex set form a nonempty nonexpansive retract. -/
theorem exists_retraction_common_fixedPoints_of_hasSmallSliceProperty
    (hX : HasSmallSliceProperty X) (C : Set X) (hne : C.Nonempty)
    (hw : WeaklyCompact C) (hcv : Convex ℝ C) {ι : Type*} (T : ι → C → C)
    (hT : ∀ i, LipschitzWith 1 (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ r : C → C, LipschitzWith 1 r ∧ (∀ x i, T i (r x) = r x) ∧
      (∀ x, (∀ i, T i x = x) → r x = x) ∧ ∃ x, ∀ i, T i x = x :=
  exists_retraction_common_fixedPoints hne hw hcv
    (exists_fixedPoint_of_hasSmallSliceProperty hX C hne hw hcv)
    (fun f hf _ _ => exists_fixedPoint_mem_of_hasSmallSliceProperty hX hw f hf)
    T hT hcomm

end MathlibAnnex.Nonexpansive
