/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka, OpenAI
-/
import MathlibAnnex.Topology.MetricSpace.CompactIsometry
import MathlibAnnex.Analysis.Convex.BoundaryChord
import MathlibAnnex.Analysis.Normed.Affine.IsometryExtension.OpenConnected
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Affine extension from a nonexpansive extension of a convex boundary

This is the direct geometric proof of the nonexpansive-extension criterion.
One derivative gives one ambient linear isometry equivalence. Compact self
isometries then identify small closed-ball images, so the image of the open
interior is open. The existing open-connected Mankiewicz theorem applies.

The full-space function used with Rademacher is an arbitrary extension of the
body map; no regularity is asserted outside the interior. In particular this
argument does not differentiate the subtype of a convex body.

Source candidate for the pinned Annex baseline. Elaboration and compilation
have not been run. No invariance-of-domain theorem is assumed.
-/

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

universe u v

/-- At an interior differentiability point of a map which is isometric on a
set, its derivative preserves the norm of every vector. The scalar parameter
in the difference quotient tends to positive infinity. -/
theorem MathlibAnnex.ConvexBoundary.norm_apply_eq_of_hasFDerivAt_of_isometry_on
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} (hs : IsOpen s) {a : X} (ha : a ∈ s)
    {f : X → Y} (hf : Isometry (fun x : s => f (x : X)))
    {L : X →L[ℝ] Y} (hL : HasFDerivAt f L a) (v : X) :
    ‖L v‖ = ‖v‖ := by
  have hpath : Tendsto (fun c : ℝ => a + c⁻¹ • v) atTop (𝓝 a) := by
    have ha' : Tendsto (fun _ : ℝ => a) atTop (𝓝 a) := tendsto_const_nhds
    have hv' : Tendsto (fun _ : ℝ => v) atTop (𝓝 v) := tendsto_const_nhds
    have hinv : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero
    simpa using ha'.add (hinv.smul hv')
  have heq : (fun c : ℝ => ‖c • (f (a + c⁻¹ • v) - f a)‖) =ᶠ[atTop]
      (fun _ : ℝ => ‖v‖) := by
    filter_upwards [hpath.eventually (hs.mem_nhds ha),
      eventually_gt_atTop (0 : ℝ)] with c hc hcpos
    have hdist : ‖f (a + c⁻¹ • v) - f a‖ = ‖c⁻¹ • v‖ := by
      have hd := hf.dist_eq ⟨a + c⁻¹ • v, hc⟩ ⟨a, ha⟩
      change dist (f (a + c⁻¹ • v)) (f a) = dist (a + c⁻¹ • v) a at hd
      simpa only [dist_eq_norm, add_sub_cancel_left] using hd
    rw [norm_smul, hdist, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_pos hcpos,
      abs_of_pos (inv_pos.mpr hcpos)]
    rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
  exact tendsto_nhds_unique (hL.lim_real v).norm
    (tendsto_const_nhds.congr' heq.symm)

/-- An isometry on a nonempty open subset supplies an ambient linear isometry
equivalence when the finite dimensions agree. The chosen equivalence is used
only to compare balls; it is not claimed to extend the original map. -/
theorem MathlibAnnex.ConvexBoundary.nonempty_linearIsometryEquiv_of_isometry_on_open
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ Y)
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty)
    {f : X → Y} (hf : Isometry (fun x : s => f (x : X))) :
    Nonempty (X ≃ₗᵢ[ℝ] Y) := by
  classical
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  letI : Measure.IsAddHaarMeasure μ := by
    dsimp [μ]
    infer_instance
  have hLip : LipschitzOnWith 1 f s :=
    LipschitzOnWith.mk_one fun x hx y hy => by
      exact le_of_eq (hf.dist_eq ⟨x, hx⟩ ⟨y, hy⟩)
  have hμ : μ s ≠ 0 := hs.measure_ne_zero μ hne
  obtain ⟨a, ha, hda⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ
    (hLip.ae_differentiableWithinAt (μ := μ) hs.measurableSet)
  have hd : DifferentiableAt ℝ f a := hda.differentiableAt (hs.mem_nhds ha)
  let L : X →ₗᵢ[ℝ] Y :=
    { (fderiv ℝ f a).toLinearMap with
      norm_map' := fun v =>
        MathlibAnnex.ConvexBoundary.norm_apply_eq_of_hasFDerivAt_of_isometry_on
          hs ha hf hd.hasFDerivAt v }
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hdim).mp L.injective
  exact ⟨LinearIsometryEquiv.ofSurjective L hsurj⟩

/-- A local isometry between linearly isometric finite-dimensional spaces maps
a closed ball contained in its domain onto the corresponding closed ball.
The proof applies compact self-isometry surjectivity to this same source ball. -/
theorem MathlibAnnex.ConvexBoundary.image_closedBall_of_isometry_on
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X]
    (L : X ≃ₗᵢ[ℝ] Y)
    {s : Set X} {f : X → Y}
    (hf : Isometry (fun x : s => f (x : X)))
    {x : X} {r : ℝ} (hr : 0 ≤ r) (hball : closedBall x r ⊆ s) :
    f '' closedBall x r = closedBall (f x) r := by
  classical
  have hx : x ∈ s := hball (mem_closedBall_self hr)
  letI : CompactSpace (closedBall x r) := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  let q : closedBall x r → closedBall x r := fun z =>
    ⟨x + L.symm (f (z : X) - f x), by
      change dist (x + L.symm (f (z : X) - f x)) x ≤ r
      rw [dist_eq_norm, add_sub_cancel_left, L.symm.norm_map]
      have hd := hf.dist_eq ⟨(z : X), hball z.property⟩ ⟨x, hx⟩
      change dist (f (z : X)) (f x) = dist (z : X) x at hd
      rw [← dist_eq_norm, hd]
      exact z.property⟩
  have hq : Isometry q := by
    apply Isometry.of_dist_eq
    intro z w
    change dist (x + L.symm (f (z : X) - f x))
      (x + L.symm (f (w : X) - f x)) = dist (z : X) (w : X)
    rw [dist_eq_norm, dist_eq_norm]
    calc
      _ = ‖L.symm (f (z : X) - f (w : X))‖ := by
        congr 1
        simp only [map_sub]
        abel
      _ = ‖f (z : X) - f (w : X)‖ := L.symm.norm_map _
      _ = ‖(z : X) - (w : X)‖ := by
        simpa only [dist_eq_norm, Subtype.dist_eq] using
          hf.dist_eq ⟨(z : X), hball z.property⟩ ⟨(w : X), hball w.property⟩
  have hqsurj : Function.Surjective q :=
    MathlibAnnex.Isometry.surjective_of_compactSpace hq
  apply subset_antisymm
  · rintro y ⟨z, hz, rfl⟩
    change dist (f z) (f x) ≤ r
    have hd := hf.dist_eq ⟨z, hball hz⟩ ⟨x, hx⟩
    change dist (f z) (f x) = dist z x at hd
    rw [hd]
    exact hz
  · intro y hy
    let w : closedBall x r :=
      ⟨x + L.symm (y - f x), by
        change dist (x + L.symm (y - f x)) x ≤ r
        rw [dist_eq_norm, add_sub_cancel_left, L.symm.norm_map]
        simpa only [mem_closedBall, dist_eq_norm] using hy⟩
    obtain ⟨z, hz⟩ := hqsurj w
    refine ⟨(z : X), z.property, ?_⟩
    have he : f (z : X) - f x = y - f x := by
      have h := congrArg (fun z : closedBall x r => L ((z : X) - x)) hz
      simpa only [q, w, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply] using h
    have h := congrArg (fun t : Y => t + f x) he
    simpa only [sub_add_cancel] using h

/-- The image of an open set under a map isometric on that set is open when
one ambient linear isometry equivalence is available. -/
theorem MathlibAnnex.ConvexBoundary.isOpen_image_of_isometry_on
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X]
    (L : X ≃ₗᵢ[ℝ] Y)
    {s : Set X} (hs : IsOpen s) {f : X → Y}
    (hf : Isometry (fun x : s => f (x : X))) :
    IsOpen (f '' s) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨R, hR, hRball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  have hRhalf : 0 < R / 2 := half_pos hR
  have hclosed : closedBall x (R / 2) ⊆ s := by
    intro z hz
    apply hRball
    change dist z x < R
    have hz' : dist z x ≤ R / 2 := hz
    linarith
  refine ⟨R / 2, hRhalf, ?_⟩
  intro z hz
  have hz' : z ∈ closedBall (f x) (R / 2) := ball_subset_closedBall hz
  rw [← MathlibAnnex.ConvexBoundary.image_closedBall_of_isometry_on
    L hf hRhalf.le hclosed] at hz'
  rcases hz' with ⟨w, hw, hfw⟩
  exact ⟨w, hclosed hw, hfw⟩

/-- An affine isometry preserves an affine combination whose two coefficients
sum to one. No sign assumptions on those coefficients are needed. -/
theorem MathlibAnnex.ConvexBoundary.map_smul_add_of_add_eq_one
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X ≃ᵃⁱ[ℝ] Y) (x y : X) {a b : ℝ} (hab : a + b = 1) :
    T (a • x + b • y) = a • T x + b • T y := by
  have ha : a = 1 - b := by linarith
  rw [ha]
  simpa only [AffineMap.lineMap_apply_module, AffineEquiv.coe_coe, AffineIsometryEquiv.coe_toAffineEquiv] using
    T.toAffineEquiv.toAffineMap.apply_lineMap x y b

/-- A nonexpansive extension of the prescribed boundary isometry extends to
one ambient affine isometry equivalence. It agrees with the same body map,
maps the same body onto the target body, and is unique among all ambient
affine isometry equivalences agreeing on the prescribed boundary. -/
theorem MathlibAnnex.IsometryEquiv.exists_affine_extension_of_nonexpansive
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ Y)
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (Δ : frontier C ≃ᵢ frontier D)
    (h : C → Y) (hh : LipschitzWith 1 h)
    (hboundary : ∀ a : frontier C,
      h (Set.inclusion hCc.isClosed.frontier_subset a) = (Δ a : Y)) :
    ∃ T : X ≃ᵃⁱ[ℝ] Y,
      (∀ a : frontier C, T (a : X) = (Δ a : Y)) ∧
      (∀ x : C, T (x : X) = h x) ∧ T '' C = D ∧
      ∀ S : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, S (a : X) = (Δ a : Y)) → S = T := by
  classical
  have hdist : ∀ a b : frontier C,
      dist (h (Set.inclusion hCc.isClosed.frontier_subset a))
        (h (Set.inclusion hCc.isClosed.frontier_subset b)) = dist a b := by
    intro a b
    rw [hboundary a, hboundary b]
    simpa only [Subtype.dist_eq] using Δ.dist_eq a b
  have hiso : Isometry h :=
    MathlibAnnex.ConvexBoundary.isometry_of_nonexpansive_of_frontier
      hCc hCv hCi h hh hdist
  -- H is used only on the open interior when taking a derivative.
  let H : X → Y := fun x => if hx : x ∈ C then h ⟨x, hx⟩ else 0
  have hHC (x : X) (hx : x ∈ C) : H x = h ⟨x, hx⟩ := by
    simp only [H, dif_pos hx]
  have hHU : Isometry (fun x : interior C => H (x : X)) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [hHC (x : X) (interior_subset x.property),
      hHC (y : X) (interior_subset y.property)]
    exact hiso.dist_eq ⟨(x : X), interior_subset x.property⟩
      ⟨(y : X), interior_subset y.property⟩
  obtain ⟨L⟩ :=
    MathlibAnnex.ConvexBoundary.nonempty_linearIsometryEquiv_of_isometry_on_open
      hdim isOpen_interior hCi hHU
  have hHopen : IsOpen (H '' interior C) :=
    MathlibAnnex.ConvexBoundary.isOpen_image_of_isometry_on L isOpen_interior hHU
  let fU : interior C → Y := fun x => H (x : X)
  let e : interior C ≃ᵢ Set.range fU := hHU.isometryEquivOnRange
  have hrange : Set.range fU = H '' interior C := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x : X), x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hropen : IsOpen (Set.range fU) := by
    rw [hrange]
    exact hHopen
  obtain ⟨T, hTe, hTunique⟩ :=
    MathlibAnnex.IsometryEquiv.existsUnique_affineExtension e isOpen_interior
      (hCv.interior.isConnected hCi) hropen
  have hTi (x : interior C) : T (x : X) = H (x : X) := hTe x
  -- The interior is dense in C, and both maps on the subtype C are continuous.
  let u : Set C := {x | (x : X) ∈ interior C}
  have hu_image : Subtype.val '' u = interior C := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x, interior_subset hx⟩, hx, rfl⟩
  have hu_dense : Dense u := by
    rw [Subtype.dense_iff, hu_image,
      hCv.closure_interior_eq_closure_of_nonempty_interior hCi]
    exact subset_closure
  have hTbody : ∀ x : C, T (x : X) = h x := by
    have hcontT : Continuous (fun x : C => T (x : X)) :=
      T.continuous.comp continuous_subtype_val
    have hagree : u.EqOn (fun x : C => T (x : X)) h := by
      intro x hx
      exact (hTi ⟨(x : X), hx⟩).trans (hHC (x : X) x.property)
    exact fun x => congrFun
      (Continuous.ext_on hu_dense hcontT hiso.continuous hagree) x
  have hTfrontier : ∀ a : frontier C, T (a : X) = (Δ a : Y) := by
    intro a
    exact (hTbody (Set.inclusion hCc.isClosed.frontier_subset a)).trans
      (hboundary a)
  have hHullC : convexHull ℝ (frontier C) = C :=
    MathlibAnnex.ConvexBoundary.convexHull_frontier hCc hCv hCi
  have hHullD : convexHull ℝ (frontier D) = D :=
    MathlibAnnex.ConvexBoundary.convexHull_frontier hDc hDv hDi
  have hTpre : Convex ℝ (T ⁻¹' D) := by
    intro x hx y hy a b ha hb hab
    change T (a • x + b • y) ∈ D
    rw [MathlibAnnex.ConvexBoundary.map_smul_add_of_add_eq_one T x y hab]
    exact hDv hx hy ha hb hab
  have hTmaps : C ⊆ T ⁻¹' D := by
    rw [← hHullC]
    refine convexHull_min ?_ hTpre
    intro x hx
    change T x ∈ D
    rw [hTfrontier ⟨x, hx⟩]
    exact hDc.isClosed.frontier_subset (Δ ⟨x, hx⟩).property
  have hTimageConvex : Convex ℝ (T '' C) := by
    rintro x ⟨x₀, hx₀, rfl⟩ y ⟨y₀, hy₀, rfl⟩ a b ha hb hab
    exact ⟨a • x₀ + b • y₀, hCv hx₀ hy₀ ha hb hab,
      MathlibAnnex.ConvexBoundary.map_smul_add_of_add_eq_one T x₀ y₀ hab⟩
  have hDsub : D ⊆ T '' C := by
    rw [← hHullD]
    refine convexHull_min ?_ hTimageConvex
    intro y hy
    let b : frontier D := ⟨y, hy⟩
    refine ⟨(Δ.symm b : X), hCc.isClosed.frontier_subset (Δ.symm b).property, ?_⟩
    calc
      T (Δ.symm b : X) = (Δ (Δ.symm b) : Y) := hTfrontier (Δ.symm b)
      _ = y := by rw [Δ.apply_symm_apply]
  have hTimage : T '' C = D := by
    apply subset_antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hTmaps hx
    · exact hDsub
  refine ⟨T, hTfrontier, hTbody, hTimage, ?_⟩
  intro S hS
  have heqConvex : Convex ℝ {x : X | S x = T x} := by
    intro x hx y hy a b ha hb hab
    change S (a • x + b • y) = T (a • x + b • y)
    rw [MathlibAnnex.ConvexBoundary.map_smul_add_of_add_eq_one S x y hab,
      MathlibAnnex.ConvexBoundary.map_smul_add_of_add_eq_one T x y hab, hx, hy]
  have hSTbody : C ⊆ {x : X | S x = T x} := by
    rw [← hHullC]
    refine convexHull_min ?_ heqConvex
    intro x hx
    exact (hS ⟨x, hx⟩).trans (hTfrontier ⟨x, hx⟩).symm
  apply hTunique
  intro x
  exact (hSTbody (interior_subset x.property)).trans (hTe x)

