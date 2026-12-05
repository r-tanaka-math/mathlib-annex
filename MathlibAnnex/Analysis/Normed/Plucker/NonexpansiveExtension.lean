import MathlibAnnex.Analysis.Normed.Plucker.AlmostExtension
import MathlibAnnex.Analysis.Normed.Module.EquivalentSeminorm.BodyTransport
import MathlibAnnex.Analysis.Convex.BoundaryChord
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# A nonexpansive limit in a fixed target

The independent compactness step keeps its quantified almost-extension
hypothesis explicit. The concrete endpoint below instantiates it with the
received almost-extension source. Every compactness argument takes place in
the single space
`EquivalentSeminorm.Space MY`, after the varying auxiliary targets are discarded.
-/

open scoped NNReal

open Set Filter
open scoped Topology BoundedContinuousFunction

universe u v

namespace MathlibAnnex

/-- An anchored uniformly Lipschitz family on a compact source has a uniformly
convergent subsequence in a fixed proper metric target.  Pointwise convergence
is returned for the very same strictly increasing index map. -/
theorem exists_tendsto_subseq_of_lipschitzWith_of_eq_at
    {K : Type u} {Y : Type v} [MetricSpace K] [CompactSpace K]
    [MetricSpace Y] [ProperSpace Y]
    (f : ℕ → K →ᵇ Y) (L : ℝ≥0)
    (hf : ∀ j, LipschitzWith L (f j))
    (a : K) (b : Y) (ha : ∀ j, f j a = b) :
    ∃ (g : K →ᵇ Y) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 g) ∧
      ∀ x : K, Tendsto (fun j => f (φ j) x) atTop (𝓝 (g x)) := by
  classical
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall a).mp
    (isCompact_univ : IsCompact (Set.univ : Set K)).isBounded
  let S : Set Y := Metric.closedBall b ((L : ℝ) * R)
  let A : Set (K →ᵇ Y) := Set.range f
  have hS : IsCompact S := isCompact_closedBall _ _
  have hRange : ∀ (g : K →ᵇ Y) (x : K), g ∈ A → g x ∈ S := by
    intro g x hg
    rcases hg with ⟨j, rfl⟩
    change dist (f j x) b ≤ (L : ℝ) * R
    rw [← ha j]
    exact (hf j).dist_le_mul x a |>.trans
      (mul_le_mul_of_nonneg_left (hR (Set.mem_univ x)) L.coe_nonneg)
  have hEqui : Equicontinuous ((↑) : A → K → Y) := by
    apply (LipschitzWith.uniformEquicontinuous _ L ?_).equicontinuous
    intro g
    rcases g.property with ⟨j, hj⟩
    simpa only [← hj] using hf j
  have hCompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli S hS A hRange hEqui
  obtain ⟨g, _, φ, hφ, hconv⟩ := hCompact.tendsto_subseq
    (fun j => subset_closure (show f j ∈ A from ⟨j, rfl⟩))
  refine ⟨g, φ, hφ, hconv, ?_⟩
  intro x
  have heval : LipschitzWith 1 (fun q : K →ᵇ Y => q x) := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    simpa using (BoundedContinuousFunction.dist_coe_le_dist (f := q) (g := r) x)
  exact heval.continuous.continuousAt.tendsto.comp hconv

namespace Plucker

private noncomputable def extensionEpsilon (j : ℕ) : ℝ := 1 / ((j + 2 : ℕ) : ℝ)

private theorem extensionEpsilon_pos (j : ℕ) : 0 < extensionEpsilon j := by
  apply one_div_pos.mpr
  exact_mod_cast (by omega : 0 < j + 2)

private theorem extensionEpsilon_le_half (j : ℕ) : extensionEpsilon j ≤ (1 / 2 : ℝ) := by
  have hden : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ j + 2)
  exact one_div_le_one_div_of_le (by norm_num) hden

private theorem extensionEpsilon_lt_one (j : ℕ) : extensionEpsilon j < 1 :=
  lt_of_le_of_lt (extensionEpsilon_le_half j) (by norm_num)

private theorem inv_one_sub_extensionEpsilon_le_two (j : ℕ) :
    (1 - extensionEpsilon j)⁻¹ ≤ 2 := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 - extensionEpsilon j := by
    linarith [extensionEpsilon_le_half j]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
  norm_num [one_div] at h ⊢
  exact h

private theorem tendsto_extensionEpsilon_zero :
    Tendsto extensionEpsilon atTop (𝓝 0) := by
  have hden : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
  change Tendsto (fun j : ℕ => 1 / ((j + 2 : ℕ) : ℝ)) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def, Nat.cast_add, Nat.cast_ofNat]
    using (tendsto_inv_atTop_zero.comp hden)

/-- The independent fixed-target limit step.  The boundary anchor and the
almost extensions are ordinary inputs. The concrete endpoint below supplies
these inputs with the received analytic provider.  Convexity is unnecessary for this
compactness step once a boundary anchor is given. -/
theorem exists_nonexpansive_extension_of_almost
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (MX MY : EquivalentSeminorm E)
    {C : Set E} (hCc : IsCompact C)
    (δ : frontier C → E) (a₀ : frontier C)
    (halmost : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ h : C → E,
        (∀ a : frontier C, h (Set.inclusion hCc.isClosed.frontier_subset a) = δ a) ∧
        (∀ x y : C, MY.p (h x - h y) ≤
          (1 - ε)⁻¹ * MX.p ((x : E) - (y : E)))) :
    ∃ h : C → E,
      (∀ a : frontier C, h (Set.inclusion hCc.isClosed.frontier_subset a) = δ a) ∧
      (∀ x y : C, MY.p (h x - h y) ≤ MX.p ((x : E) - (y : E))) := by
  classical
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hCc
  choose g hg using fun j : ℕ =>
    halmost (extensionEpsilon j) (extensionEpsilon_pos j) (extensionEpsilon_lt_one j)
  let L : ℝ≥0 := (2 * MX.upper).toNNReal
  have hL : (L : ℝ) = 2 * MX.upper :=
    Real.coe_toNNReal _ (mul_nonneg (by norm_num) MX.upper_pos.le)
  have hLip : ∀ j, LipschitzWith L
      (fun x : C => (show EquivalentSeminorm.Space MY from g j x)) := by
    intro j
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [EquivalentSeminorm.dist_space_eq, hL]
    calc
      MY.p (g j x - g j y) ≤
          (1 - extensionEpsilon j)⁻¹ * MX.p ((x : E) - (y : E)) := (hg j).2 x y
      _ ≤ 2 * MX.p ((x : E) - (y : E)) :=
        mul_le_mul_of_nonneg_right (inv_one_sub_extensionEpsilon_le_two j)
          (apply_nonneg MX.p _)
      _ ≤ 2 * (MX.upper * ‖(x : E) - (y : E)‖) :=
        mul_le_mul_of_nonneg_left (MX.le_upper _) (by norm_num)
      _ = (2 * MX.upper) * dist x y := by
        rw [Subtype.dist_eq, dist_eq_norm, mul_assoc]
  let G : ℕ → C →ᵇ EquivalentSeminorm.Space MY := fun j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => (show EquivalentSeminorm.Space MY from g j x), (hLip j).continuous⟩
  let aC : C := Set.inclusion hCc.isClosed.frontier_subset a₀
  have hanchor : ∀ j, G j aC = (show EquivalentSeminorm.Space MY from δ a₀) := by
    intro j
    exact (hg j).1 a₀
  obtain ⟨H, φ, hφ, hUniform, hPoint⟩ :=
    exists_tendsto_subseq_of_lipschitzWith_of_eq_at G L hLip aC
      (show EquivalentSeminorm.Space MY from δ a₀) hanchor
  let h : C → E := fun x => (EquivalentSeminorm.toSpaceContinuousLinearEquiv MY).symm (H x)
  refine ⟨h, ?_, ?_⟩
  · intro a
    have heq : H (Set.inclusion hCc.isClosed.frontier_subset a) =
        (show EquivalentSeminorm.Space MY from δ a) := by
      apply tendsto_nhds_unique (hPoint (Set.inclusion hCc.isClosed.frontier_subset a))
      convert (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => (show EquivalentSeminorm.Space MY from δ a)) atTop
        (𝓝 (show EquivalentSeminorm.Space MY from δ a))) using 1
      funext j
      exact (hg (φ j)).1 a
    exact congrArg (EquivalentSeminorm.toSpaceContinuousLinearEquiv MY).symm heq
  · intro x y
    have hε : Tendsto (fun j => extensionEpsilon (φ j)) atTop (𝓝 0) :=
      tendsto_extensionEpsilon_zero.comp hφ.tendsto_atTop
    have hdist : Tendsto (fun j => dist (G (φ j) x) (G (φ j) y))
        atTop (𝓝 (dist (H x) (H y))) := (hPoint x).dist (hPoint y)
    have hlim : Tendsto
        (fun j => (1 - extensionEpsilon (φ j)) * dist (G (φ j) x) (G (φ j) y))
        atTop (𝓝 (dist (H x) (H y))) := by
      convert (tendsto_const_nhds.sub hε).mul hdist using 1 <;> simp
    have hbound : ∀ j,
        (1 - extensionEpsilon (φ j)) * dist (G (φ j) x) (G (φ j) y) ≤
          MX.p ((x : E) - (y : E)) := by
      intro j
      have hp : 0 < 1 - extensionEpsilon (φ j) :=
        sub_pos.mpr (extensionEpsilon_lt_one _)
      have hb := mul_le_mul_of_nonneg_left ((hg (φ j)).2 x y) hp.le
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hb
      rw [EquivalentSeminorm.dist_space_eq]
      exact hb
    have := le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
    simpa only [h, EquivalentSeminorm.toSpaceContinuousLinearEquiv_symm_apply,
      EquivalentSeminorm.dist_space_eq] using this

/-- All geometric side conditions of the concrete coordinate endpoint, with
the almost-extension statement left as an ordinary input.
The boundary anchor is constructed here; it is not an extra final hypothesis. -/
theorem exists_nonexpansive_extension_of_almost_of_zero_mem_interior
    {m : ℕ}
    (MX MY : EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ u v : frontier C,
      MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) =
        MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)))
    (halmost : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ h : C → (Fin (m + 1) → ℝ),
        (∀ a : frontier C,
          h (Set.inclusion hCc.isClosed.frontier_subset a) = (δ a : Fin (m + 1) → ℝ)) ∧
        (∀ x y : C, MY.p (h x - h y) ≤
          (1 - ε)⁻¹ * MX.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)))) :
    ∃ h : C → (Fin (m + 1) → ℝ),
      (∀ a : frontier C,
        h (Set.inclusion hCc.isClosed.frontier_subset a) = (δ a : Fin (m + 1) → ℝ)) ∧
      (∀ x y : C, MY.p (h x - h y) ≤
        MX.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ))) := by
  classical
  obtain ⟨a, ha⟩ := ConvexBoundary.frontier_nonempty hCc hCv ⟨0, hC0⟩
  exact exists_nonexpansive_extension_of_almost MX MY hCc
    (fun a => (δ a : Fin (m + 1) → ℝ)) ⟨a, ha⟩ halmost

end Plucker
end MathlibAnnex

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.Plucker.exists_nonexpansive_extension
    {m : ℕ}
    (MX MY : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ u v : frontier C,
      MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) =
        MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ))) :
    ∃ h : C → (Fin (m + 1) → ℝ),
      (∀ a : frontier C, h (Set.inclusion hCc.isClosed.frontier_subset a) =
        (δ a : Fin (m + 1) → ℝ)) ∧
      (∀ x y : C, MY.p (h x - h y) ≤
        MX.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ))) := by
  apply MathlibAnnex.Plucker.exists_nonexpansive_extension_of_almost_of_zero_mem_interior
    MX MY hCc hCv hC0 hDc hDv hD0 δ hδ
  intro ε hε0 hε1
  exact MathlibAnnex.Plucker.exists_almost_nonexpansive_extension
    MX MY hCc hCv hC0 hDc hDv hD0 δ hδ hε0 hε1
