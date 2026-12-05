import MathlibAnnex.Analysis.Normed.Plucker.Weighted
import Mathlib.Analysis.Convex.Extreme

/-!
# Independently weighted Plücker bodies

The shared definitions are imported without alteration.  A real homothety with
factor `w / M.closedUnitBallVolume` identifies the new family with the old
family, including zero and negative weights.  Invertibility is used only in
lemmas that explicitly assume a nonzero weight.

Source candidate only; elaboration, compilation and compiled axiom audit have
not been run in the Chat source-construction stage.
-/

noncomputable section
set_option autoImplicit false

open Set
open scoped Pointwise BigOperators

namespace MathlibAnnex


/-- A convex set containing a signed multiple of each coordinate vector contains
an explicit ball around zero.  The empty coordinate type is handled separately. -/
theorem zero_mem_interior_of_signed_coordinate_mem
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)}
    (hK : Convex ℝ K) (hzero : (0 : ι → ℝ) ∈ K)
    {a : ℝ} (ha : 0 < a)
    (hpos : ∀ i : ι, a • Pi.single i (1 : ℝ) ∈ K)
    (hneg : ∀ i : ι, -(a • Pi.single i (1 : ℝ)) ∈ K) :
    (0 : ι → ℝ) ∈ interior K := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    letI : IsEmpty ι := hι
    have heq : K = Set.univ := Set.eq_univ_of_forall fun x =>
      (Subsingleton.elim (0 : ι → ℝ) x) ▸ hzero
    simp [heq]
  | inr hι =>
    letI : Nonempty ι := hι
    let d : ℝ := Fintype.card ι
    have hd : 0 < d := by
      dsimp [d]
      exact_mod_cast (Fintype.card_pos_iff.mpr hι)
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨a / d, div_pos ha hd, ?_⟩
    intro x hx
    have hxnorm : ‖x‖ < a / d := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hdx : d * ‖x‖ < a := by
      have := (lt_div_iff₀ hd).mp hxnorm
      simpa only [mul_comm] using this
    have hcoord : ∀ i : ι, Pi.single i (d * x i) ∈ K := by
      intro i
      let t : ℝ := d * x i
      have ht : |t| ≤ a := by
        calc
          |t| = d * |x i| := by simp [t, abs_mul, abs_of_pos hd]
          _ ≤ d * ‖x‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) hd.le
          _ ≤ a := hdx.le
      have htlo : -a ≤ t := (abs_le.mp ht).1
      have hthi : t ≤ a := (abs_le.mp ht).2
      let r : ℝ := (t + a) / (2 * a)
      let s : ℝ := (a - t) / (2 * a)
      have hr : 0 ≤ r := div_nonneg (by linarith) (by positivity)
      have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hthi) (by positivity)
      have hrs : r + s = 1 := by dsimp [r, s]; field_simp [ha.ne']; ring
      have hcoef : r * a - s * a = t := by dsimp [r, s]; field_simp [ha.ne']; ring
      have hmem := hK (hpos i) (hneg i) hr hs hrs
      have heq : r • (a • Pi.single i (1 : ℝ)) +
          s • (-(a • Pi.single i (1 : ℝ))) = Pi.single i t := by
        calc
          _ = (r * a - s * a) • Pi.single i (1 : ℝ) := by module
          _ = t • Pi.single i (1 : ℝ) := by rw [hcoef]
          _ = Pi.single i t := by
            ext j
            by_cases hij : i = j <;> simp [Pi.single_apply, hij]
      exact heq ▸ hmem
    have hweights : ∑ i : ι, d⁻¹ = (1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change d * d⁻¹ = 1
      exact mul_inv_cancel₀ hd.ne'
    have hmem := hK.sum_mem (t := Finset.univ) (w := fun _ : ι => d⁻¹)
      (z := fun i => Pi.single i (d * x i))
      (fun _ _ => inv_nonneg.mpr hd.le) hweights (fun i _ => hcoord i)
    have heq : (∑ i : ι, d⁻¹ • Pi.single i (d * x i)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, ← mul_assoc, hd.ne']
    exact heq ▸ hmem

namespace Matrix

/-- The old normalization and an independent weight are related by a real homothety. -/
theorem volumeScaledMaximalMinors_eq_smul_ballVolumeScaledMaximalMinors
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) :
    volumeScaledMaximalMinors w A =
      (w / M.closedUnitBallVolume) • ballVolumeScaledMaximalMinors M A := by
  have hv : M.closedUnitBallVolume ≠ 0 := M.closedUnitBallVolume_pos.ne'
  simp only [volumeScaledMaximalMinors, ballVolumeScaledMaximalMinors,
    smul_smul, div_mul_cancel₀ w hv]

end Matrix

namespace PluckerBody

/-- Homothety of raw sets; no positivity hypothesis is needed. -/
theorem weightedGenerators_eq_image_generators
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) :
    weightedGenerators M w k =
      (fun z : Matrix.MaximalMinorIndex n (Fin k) → ℝ =>
        (w / M.closedUnitBallVolume) • z) '' generators M k := by
  ext z
  constructor
  · rintro ⟨A, hA, rfl | rfl⟩
    · refine ⟨Matrix.ballVolumeScaledMaximalMinors M A, ⟨A, hA, Or.inl rfl⟩, ?_⟩
      exact (Matrix.volumeScaledMaximalMinors_eq_smul_ballVolumeScaledMaximalMinors M w A).symm
    · refine ⟨-Matrix.ballVolumeScaledMaximalMinors M A, ⟨A, hA, Or.inr rfl⟩, ?_⟩
      dsimp only
      rw [smul_neg, ← Matrix.volumeScaledMaximalMinors_eq_smul_ballVolumeScaledMaximalMinors M w A]
  · rintro ⟨z, ⟨A, hA, rfl | rfl⟩, rfl⟩
    · exact ⟨A, hA, Or.inl
        (Matrix.volumeScaledMaximalMinors_eq_smul_ballVolumeScaledMaximalMinors M w A).symm⟩
    · refine ⟨A, hA, Or.inr ?_⟩
      dsimp only
      rw [smul_neg, ← Matrix.volumeScaledMaximalMinors_eq_smul_ballVolumeScaledMaximalMinors M w A]

/-- Convexity follows from the ordinary convex hull used in the shared seed. -/
theorem convex_weightedBody
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) :
    Convex ℝ (weightedBody M w k) :=
  convex_convexHull ℝ _

/-- Every raw generator belongs to the body. -/
theorem weightedGenerators_subset_weightedBody
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) :
    weightedGenerators M w k ⊆ weightedBody M w k :=
  subset_convexHull ℝ _

/-- Homothety commutes with the ordinary convex hull, even at scalar zero. -/
theorem weightedBody_eq_image_body
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) :
    weightedBody M w k =
      (fun z : Matrix.MaximalMinorIndex n (Fin k) → ℝ =>
        (w / M.closedUnitBallVolume) • z) '' body M k := by
  let c : ℝ := w / M.closedUnitBallVolume
  have hconv : Convex ℝ ((fun z : Matrix.MaximalMinorIndex n (Fin k) → ℝ =>
      c • z) '' body M k) := by
    rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ a b ha hb hab
    refine ⟨a • x' + b • y', (convex_convexHull ℝ _) hx' hy' ha hb hab, ?_⟩
    module
  have hsub : weightedGenerators M w k ⊆
      (fun z : Matrix.MaximalMinorIndex n (Fin k) → ℝ => c • z) '' body M k := by
    rw [weightedGenerators_eq_image_generators]
    exact image_mono (subset_convexHull ℝ _)
  refine Set.Subset.antisymm (convexHull_min hsub hconv) ?_
  have hpre : Convex ℝ {z : Matrix.MaximalMinorIndex n (Fin k) → ℝ |
      c • z ∈ weightedBody M w k} := by
    intro x hx y hy a b ha hb hab
    change c • (a • x + b • y) ∈ weightedBody M w k
    have heq : c • (a • x + b • y) = a • (c • x) + b • (c • y) := by module
    rw [heq]
    exact (convex_weightedBody M w) hx hy ha hb hab
  have hraw : generators M k ⊆ {z : Matrix.MaximalMinorIndex n (Fin k) → ℝ |
      c • z ∈ weightedBody M w k} := by
    intro z hz
    apply weightedGenerators_subset_weightedBody M w
    rw [weightedGenerators_eq_image_generators]
    exact ⟨z, hz, rfl⟩
  rintro z ⟨x, hx, rfl⟩
  exact convexHull_min hraw hpre hx

/-- Raw nonemptiness does not use a positive source dimension. -/
theorem weightedGenerators_nonempty
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) :
    (weightedGenerators M w k).Nonempty :=
  ⟨Matrix.volumeScaledMaximalMinors w 0, 0, M.isContraction_zero, Or.inl rfl⟩

/-- Raw compactness is inherited by a continuous scalar homothety. -/
theorem isCompact_weightedGenerators
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) :
    IsCompact (weightedGenerators M w k) := by
  rw [weightedGenerators_eq_image_generators]
  exact (isCompact_generators M).image (by fun_prop)

/-- Compactness of the ordinary convex hull in the finite minor-coordinate space. -/
theorem isCompact_weightedBody
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) :
    IsCompact (weightedBody M w k) :=
  MathlibAnnex.isCompact_convexHull_pi _ (isCompact_weightedGenerators M w)

/-- Both signs are present at every real weight. -/
theorem weightedGenerators_neg
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ)
    {z : Matrix.MaximalMinorIndex n (Fin k) → ℝ}
    (hz : z ∈ weightedGenerators M w k) :
    -z ∈ weightedGenerators M w k := by
  rcases hz with ⟨A, hA, hpos | hneg⟩
  · exact ⟨A, hA, Or.inr (by simp [hpos])⟩
  · exact ⟨A, hA, Or.inl (by simp [hneg])⟩

/-- The weighted body is centrally symmetric. -/
theorem weightedBody_neg
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ)
    {z : Matrix.MaximalMinorIndex n (Fin k) → ℝ}
    (hz : z ∈ weightedBody M w k) :
    -z ∈ weightedBody M w k := by
  have hsub : weightedGenerators M w k ⊆ -weightedBody M w k := by
    intro z hz
    exact Set.mem_neg.mpr
      (weightedGenerators_subset_weightedBody M w (weightedGenerators_neg M w hz))
  exact Set.mem_neg.mp
    (convexHull_min hsub (convex_weightedBody M w).neg hz)

/-- Central symmetry preserves extreme points; no strict convexity is used. -/
theorem neg_mem_extremePoints_weightedBody
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ)
    {z : Matrix.MaximalMinorIndex n (Fin k) → ℝ}
    (hz : z ∈ (weightedBody M w k).extremePoints ℝ) :
    -z ∈ (weightedBody M w k).extremePoints ℝ := by
  refine ⟨weightedBody_neg M w hz.1, ?_⟩
  intro x hx y hy hseg
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hseg' : z ∈ openSegment ℝ (-x) (-y) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    simpa only [neg_add, neg_smul, smul_neg, neg_neg] using congrArg Neg.neg heq
  have hleft : -x = z := hz.2 (weightedBody_neg M w hx) (weightedBody_neg M w hy) hseg'
  simpa only [neg_neg] using congrArg Neg.neg hleft

/-- A useful sign form for the two signs occurring in the average argument. -/
theorem smul_mem_extremePoints_weightedBody_of_eq_one_or_neg_one
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ)
    {z : Matrix.MaximalMinorIndex n (Fin k) → ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hz : z ∈ (weightedBody M w k).extremePoints ℝ) :
    s • z ∈ (weightedBody M w k).extremePoints ℝ := by
  rcases hs with rfl | rfl
  · simpa using hz
  · simpa using neg_mem_extremePoints_weightedBody M w hz


/-! ## A coordinate cross-polytope inside the body -/

private theorem strictMono_fin_self_eq_id {n : ℕ} {f : Fin n → Fin n}
    (hf : StrictMono f) : f = id := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hle : ∀ j : Fin (n + 1), j.val ≤ (f j).val := by
      intro j
      induction j using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : (f j.castSucc).val < (f j.succ).val :=
          hf (Fin.castSucc_lt_succ (i := j))
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        omega
    let e : Equiv.Perm (Fin (n + 1)) :=
      Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf.injective)
    have hsum : (∑ j : Fin (n + 1), (f j).val) = ∑ j : Fin (n + 1), j.val :=
      Equiv.sum_comp e Fin.val
    apply Fin.ext
    by_contra hne
    have hlt : i.val < (f i).val := lt_of_le_of_ne (hle i) (Ne.symm hne)
    have hsumlt : (∑ j : Fin (n + 1), j.val) < ∑ j : Fin (n + 1), (f j).val :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
    omega

/-- Distinct ordered row sets of the same cardinality cannot contain each other. -/
private theorem exists_ordered_row_notMem_range {n k : ℕ}
    {s t : Matrix.MaximalMinorIndex n (Fin k)} (hts : t ≠ s) :
    ∃ i : Fin n, t.orderedRows i ∉ Set.range s.orderedRows := by
  classical
  by_contra h
  have hin : ∀ i : Fin n, ∃ j : Fin n, s.orderedRows j = t.orderedRows i := by
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  let f : Fin n → Fin n := fun i => Classical.choose (hin i)
  have hf : ∀ i, s.orderedRows (f i) = t.orderedRows i :=
    fun i => Classical.choose_spec (hin i)
  have hmono : StrictMono f := by
    intro i j hij
    apply s.orderedRows.lt_iff_lt.mp
    rw [hf i, hf j]
    exact t.orderedRows.strictMono hij
  have hfid : f = id := strictMono_fin_self_eq_id hmono
  have hemb : t.orderedRows = s.orderedRows := by
    ext i : 1
    simpa only [hfid, id_eq] using (hf i).symm
  exact hts (Set.powersetCard.ofFinEmbEquiv.symm.injective hemb)

/-- Insert coordinate values at the selected rows and put zero elsewhere. -/
private def coordinateInsertion {n k : ℕ}
    (s : Matrix.MaximalMinorIndex n (Fin k)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun x i := if h : ∃ j : Fin n, s.orderedRows j = i then x (Classical.choose h) else 0
  map_add' x y := by
    funext i
    dsimp
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    dsimp
    split_ifs <;> simp

private theorem coordinateInsertion_apply_row {n k : ℕ}
    (s : Matrix.MaximalMinorIndex n (Fin k)) (x : Fin n → ℝ) (j : Fin n) :
    coordinateInsertion s x (s.orderedRows j) = x j := by
  classical
  have h : ∃ l : Fin n, s.orderedRows l = s.orderedRows j := ⟨j, rfl⟩
  have hchoose : Classical.choose h = j :=
    s.orderedRows.injective (Classical.choose_spec h)
  simp only [coordinateInsertion, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h, hchoose]

private theorem coordinateInsertion_apply_of_notMem_range {n k : ℕ}
    (s : Matrix.MaximalMinorIndex n (Fin k)) (x : Fin n → ℝ) {i : Fin k}
    (hi : i ∉ Set.range s.orderedRows) : coordinateInsertion s x i = 0 := by
  classical
  change (if h : ∃ j : Fin n, s.orderedRows j = i then x (Classical.choose h) else 0) = 0
  exact dif_neg hi

private theorem norm_coordinateInsertion_le {n k : ℕ}
    (s : Matrix.MaximalMinorIndex n (Fin k)) (x : Fin n → ℝ) :
    ‖coordinateInsertion s x‖ ≤ ‖x‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  by_cases hi : i ∈ Set.range s.orderedRows
  · obtain ⟨j, rfl⟩ := hi
    rw [coordinateInsertion_apply_row]
    exact norm_le_pi_norm x j
  · rw [coordinateInsertion_apply_of_notMem_range s x hi, norm_zero]
    exact norm_nonneg x

private def coordinateContraction {n k : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) (s : Matrix.MaximalMinorIndex n (Fin k)) :
    (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
  M.lower • LinearMap.toContinuousLinearMap (coordinateInsertion s)

private theorem coordinateContraction_isContraction {n k : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) (s : Matrix.MaximalMinorIndex n (Fin k)) :
    M.IsContraction (coordinateContraction M s) := by
  intro x
  calc
    ‖coordinateContraction M s x‖ = M.lower * ‖coordinateInsertion s x‖ := by
      change ‖M.lower • coordinateInsertion s x‖ = M.lower * ‖coordinateInsertion s x‖
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos M.lower_pos]
    _ ≤ M.lower * ‖x‖ := mul_le_mul_of_nonneg_left
      (norm_coordinateInsertion_le s x) M.lower_pos.le
    _ ≤ M.p x := M.lower_le x

private theorem coordinateContraction_maximalSubmatrix {n k : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) (s : Matrix.MaximalMinorIndex n (Fin k)) :
    Matrix.maximalSubmatrix (LinearMap.toMatrix' (coordinateContraction M s).toLinearMap) s =
      M.lower • (1 : _root_.Matrix (Fin n) (Fin n) ℝ) := by
  classical
  ext i j
  change M.lower * coordinateInsertion s (Pi.single j (1 : ℝ)) (s.orderedRows i) = _
  rw [coordinateInsertion_apply_row]
  simp [Pi.single_apply, _root_.Matrix.one_apply, eq_comm]

private theorem det_eq_zero_of_zero_row {n : ℕ}
    (B : _root_.Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (hi : ∀ j, B i j = 0) : B.det = 0 := by
  classical
  rw [_root_.Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hp : (∏ j : Fin n, B (σ j) j) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm i))
    simpa only [Equiv.apply_symm_apply] using hi (σ.symm i)
  simp [hp]

private theorem coordinateContraction_maximalMinor_eq_zero {n k : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ))
    {s t : Matrix.MaximalMinorIndex n (Fin k)} (hts : t ≠ s) :
    Matrix.maximalMinor (LinearMap.toMatrix' (coordinateContraction M s).toLinearMap) t = 0 := by
  obtain ⟨i, hi⟩ := exists_ordered_row_notMem_range hts
  apply det_eq_zero_of_zero_row _ i
  intro j
  change M.lower * coordinateInsertion s (Pi.single j (1 : ℝ)) (t.orderedRows i) = 0
  rw [coordinateInsertion_apply_of_notMem_range s _ hi, mul_zero]

/-- Each scaled coordinate vector is a genuine raw generator, using one fixed
positive scale simultaneously for all minor indices. -/
theorem smul_single_mem_weightedGenerators
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ)
    (s : Matrix.MaximalMinorIndex n (Fin k)) :
    (w * M.lower ^ n) • Pi.single s (1 : ℝ) ∈ weightedGenerators M w k := by
  classical
  refine ⟨coordinateContraction M s, coordinateContraction_isContraction M s, Or.inl ?_⟩
  ext t
  by_cases hts : t = s
  · subst t
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Matrix.volumeScaledMaximalMinors, Matrix.maximalMinors, Matrix.maximalMinor]
    rw [coordinateContraction_maximalSubmatrix]
    simp
  · have hst : s ≠ t := Ne.symm hts
    change (w * M.lower ^ n) * (Pi.single s (1 : ℝ) : Matrix.MaximalMinorIndex n (Fin k) → ℝ) t =
      w * Matrix.maximalMinor (LinearMap.toMatrix' (coordinateContraction M s).toLinearMap) t
    rw [coordinateContraction_maximalMinor_eq_zero M hts]
    simp [Pi.single_apply, hst, hts]

/-- The positive-weight body contains a coordinate cross-polytope around zero. -/
theorem zero_mem_interior_weightedBody
    {m k : ℕ} (M : EquivalentSeminorm (Fin (m + 1) → ℝ))
    {w : ℝ} (hw : 0 < w) :
    (0 : Matrix.MaximalMinorIndex (m + 1) (Fin k) → ℝ) ∈
      interior (weightedBody M w k) := by
  classical
  have hzero : (0 : Matrix.MaximalMinorIndex (m + 1) (Fin k) → ℝ) ∈
      weightedBody M w k := by
    apply weightedGenerators_subset_weightedBody M w
    refine ⟨0, M.isContraction_zero, Or.inl ?_⟩
    simp [Matrix.volumeScaledMaximalMinors, Matrix.maximalMinors_zero_of_pos (by omega : 0 < m + 1)]
  apply MathlibAnnex.zero_mem_interior_of_signed_coordinate_mem
    (convex_weightedBody M w) hzero (mul_pos hw (pow_pos M.lower_pos _))
  · intro s
    exact weightedGenerators_subset_weightedBody M w (smul_single_mem_weightedGenerators M w s)
  · intro s
    exact weightedBody_neg M w
      (weightedGenerators_subset_weightedBody M w (smul_single_mem_weightedGenerators M w s))

end PluckerBody
end MathlibAnnex
