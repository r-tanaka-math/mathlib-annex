/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka, OpenAI
-/
import MathlibAnnex.Analysis.Normed.Module.EquivalentSeminorm.BodyTransport
import MathlibAnnex.Analysis.Normed.Affine.IsometryExtension.ConvexBoundaryGeometry
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# Independent translations, coordinates, and recovery of the prescribed map

Reference coordinates use their original topology. The model-space norm is
introduced only through the proved continuous linear equivalence in
`EquivalentSeminorm.BodyTransport`. The last assembly theorem takes the two
upstream results as ordinary universally quantified hypotheses. The concrete
main theorem instantiates them with the received source providers.
It does not implement the unconditional boundary extension endpoint.
-/

open Set

universe u v w z

namespace MathlibAnnex.Homeomorph

/-- A homeomorphism identifies the frontier of a preimage with the original
frontier, with the given map as its forward function. -/
noncomputable def frontierPreimageEquiv
    {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (e : E ≃ₜ X) (C : Set X) : frontier (e ⁻¹' C) ≃ frontier C where
  toFun a := ⟨e a, by
    have ha : (a : E) ∈ e ⁻¹' frontier C := by
      rw [e.preimage_frontier]
      exact a.property
    exact ha⟩
  invFun a := ⟨e.symm a, by
    rw [← e.preimage_frontier]
    change e (e.symm (a : X)) ∈ frontier C
    simpa only [e.apply_symm_apply] using a.property⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply _
  right_inv a := by
    apply Subtype.ext
    exact e.apply_symm_apply _

@[simp] theorem frontierPreimageEquiv_apply
    {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (e : E ≃ₜ X) (C : Set X) (a : frontier (e ⁻¹' C)) :
    (frontierPreimageEquiv e C a : X) = e (a : E) := rfl

@[simp] theorem frontierPreimageEquiv_symm_apply
    {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (e : E ≃ₜ X) (C : Set X) (a : frontier C) :
    ((frontierPreimageEquiv e C).symm a : E) = e.symm (a : X) := rfl

end MathlibAnnex.Homeomorph

namespace MathlibAnnex.AffineIsometryEquiv

/-- The frontier-preimage equivalence is an isometry when its ambient map is. -/
noncomputable def frontierPreimageIsometryEquiv
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃ᵃⁱ[ℝ] X) (C : Set X) :
    frontier (e ⁻¹' C) ≃ᵢ frontier C where
  toEquiv := MathlibAnnex.Homeomorph.frontierPreimageEquiv e.toHomeomorph C
  isometry_toFun := by
    intro a b
    exact e.isometry a b

@[simp] theorem frontierPreimageIsometryEquiv_apply
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃ᵃⁱ[ℝ] X) (C : Set X) (a : frontier (e ⁻¹' C)) :
    (frontierPreimageIsometryEquiv e C a : X) = e (a : E) := rfl

end MathlibAnnex.AffineIsometryEquiv

namespace MathlibAnnex.ConvexBoundary

/-- Reference coordinate chart followed by an independently chosen translation. -/
noncomputable def coordinateHomeomorph
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ : X) : E ≃ₜ X :=
  e.toHomeomorph.trans (_root_.AffineIsometryEquiv.constVAdd ℝ X x₀).toHomeomorph

@[simp] theorem coordinateHomeomorph_apply
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ : X) (x : E) :
    coordinateHomeomorph e x₀ x = x₀ + e x := rfl

@[simp] theorem coordinateHomeomorph_symm_apply
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ x : X) :
    (coordinateHomeomorph e x₀).symm x = e.symm (x - x₀) := by
  apply (coordinateHomeomorph e x₀).injective
  rw [(coordinateHomeomorph e x₀).apply_symm_apply, coordinateHomeomorph_apply,
    e.apply_symm_apply]
  module

theorem dist_coordinateHomeomorph_eq
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ : X) (x y : E) :
    dist (coordinateHomeomorph e x₀ x) (coordinateHomeomorph e x₀ y) =
      (EquivalentSeminorm.ofContinuousLinearEquiv e).p (x - y) := by
  rw [coordinateHomeomorph_apply, coordinateHomeomorph_apply, dist_eq_norm]
  have hsub : x₀ + e x - (x₀ + e y) = e x - e y := by module
  rw [hsub, ← map_sub]
  exact (EquivalentSeminorm.ofContinuousLinearEquiv_p_apply e _).symm

theorem convex_preimage_coordinateHomeomorph
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ : X) {C : Set X} (hC : Convex ℝ C) :
    Convex ℝ (coordinateHomeomorph e x₀ ⁻¹' C) := by
  intro x hx y hy a b ha hb hab
  change x₀ + e (a • x + b • y) ∈ C
  have heq : x₀ + e (a • x + b • y) =
      a • (x₀ + e x) + b • (x₀ + e y) := by
    rw [map_add, map_smul, map_smul]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    module
  rw [heq]
  exact hC hx hy ha hb hab

theorem zero_mem_interior_preimage_coordinateHomeomorph
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) {C : Set X} {x₀ : X} (hx₀ : x₀ ∈ interior C) :
    (0 : E) ∈ interior (coordinateHomeomorph e x₀ ⁻¹' C) := by
  rw [← (coordinateHomeomorph e x₀).preimage_interior]
  change x₀ + e 0 ∈ interior C
  simpa only [map_zero, add_zero] using hx₀

/-- The corresponding chart for the separate equivalent-seminorm model. -/
noncomputable def coordinateModelChart
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ : X) :
    EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv e) ≃ᵃⁱ[ℝ] X :=
  (EquivalentSeminorm.linearIsometryEquivOfContinuousLinearEquiv e).toAffineIsometryEquiv.trans
    (_root_.AffineIsometryEquiv.constVAdd ℝ X x₀)

@[simp] theorem coordinateModelChart_apply
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ : X)
    (x : EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv e)) :
    coordinateModelChart e x₀ x = x₀ + e (show E from x) := rfl

@[simp] theorem coordinateModelChart_symm_apply
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) (x₀ x : X) :
    (coordinateModelChart e x₀).symm x =
      (show EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv e)
        from e.symm (x - x₀)) := by
  apply (coordinateModelChart e x₀).injective
  rw [(coordinateModelChart e x₀).apply_symm_apply, coordinateModelChart_apply,
    e.apply_symm_apply]
  module

/-- Transport a model affine isometry back to the original independently
translated spaces. -/
noncomputable def transportAffineIsometryEquiv
    {E : Type u} {X : Type v} {Y : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : E ≃L[ℝ] X) (eY : E ≃L[ℝ] Y) (x₀ : X) (y₀ : Y)
    (T₀ : EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv eX) ≃ᵃⁱ[ℝ]
      EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv eY)) :
    X ≃ᵃⁱ[ℝ] Y :=
  (coordinateModelChart eX x₀).symm.trans (T₀.trans (coordinateModelChart eY y₀))

theorem transportAffineIsometryEquiv_apply
    {E : Type u} {X : Type v} {Y : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : E ≃L[ℝ] X) (eY : E ≃L[ℝ] Y) (x₀ : X) (y₀ : Y)
    (T₀ : EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv eX) ≃ᵃⁱ[ℝ]
      EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv eY))
    (x : X) :
    transportAffineIsometryEquiv eX eY x₀ y₀ T₀ x =
      y₀ + eY (show E from T₀
        (show EquivalentSeminorm.Space (EquivalentSeminorm.ofContinuousLinearEquiv eX)
          from eX.symm (x - x₀))) := by
  change coordinateModelChart eY y₀ (T₀ ((coordinateModelChart eX x₀).symm x)) = _
  rw [coordinateModelChart_symm_apply, coordinateModelChart_apply]

theorem transportAffineIsometryEquiv_conjugate
    {E : Type u} {X : Type v} {Y : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : E ≃L[ℝ] X) (eY : E ≃L[ℝ] Y) (x₀ : X) (y₀ : Y)
    (S : X ≃ᵃⁱ[ℝ] Y) :
    transportAffineIsometryEquiv eX eY x₀ y₀
      ((coordinateModelChart eX x₀).trans (S.trans (coordinateModelChart eY y₀).symm)) = S := by
  apply _root_.AffineIsometryEquiv.ext
  intro x
  change coordinateModelChart eY y₀
    ((coordinateModelChart eY y₀).symm
      (S (coordinateModelChart eX x₀ ((coordinateModelChart eX x₀).symm x)))) = S x
  rw [(coordinateModelChart eX x₀).apply_symm_apply,
    (coordinateModelChart eY y₀).apply_symm_apply]

end MathlibAnnex.ConvexBoundary

namespace MathlibAnnex.ConvexBoundary

/-- Recover a nonexpansive map on the original body from a reference-coordinate
provider. The provider is an ordinary hypothesis and retains the prescribed
boundary equivalence throughout the construction. -/
theorem exists_nonexpansive_on_body_of_coordinate_extension
    {m : ℕ} {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin (m + 1) → ℝ) ≃L[ℝ] X)
    (eY : (Fin (m + 1) → ℝ) ≃L[ℝ] Y)
    (hext : ∀
      (MX MY : EquivalentSeminorm (Fin (m + 1) → ℝ))
      {C₀ D₀ : Set (Fin (m + 1) → ℝ)}
      (hCc₀ : IsCompact C₀) (hCv₀ : Convex ℝ C₀)
      (hC₀ : (0 : Fin (m + 1) → ℝ) ∈ interior C₀)
      (hDc₀ : IsCompact D₀) (hDv₀ : Convex ℝ D₀)
      (hD₀ : (0 : Fin (m + 1) → ℝ) ∈ interior D₀)
      (δ : frontier C₀ ≃ frontier D₀),
      (∀ a b : frontier C₀,
        MY.p ((δ a : Fin (m + 1) → ℝ) - (δ b : Fin (m + 1) → ℝ)) =
          MX.p ((a : Fin (m + 1) → ℝ) - (b : Fin (m + 1) → ℝ))) →
      ∃ h : C₀ → (Fin (m + 1) → ℝ),
        (∀ a : frontier C₀,
          h (Set.inclusion hCc₀.isClosed.frontier_subset a) = (δ a : Fin (m + 1) → ℝ)) ∧
        ∀ x y : C₀, MY.p (h x - h y) ≤
          MX.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)))
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    {x₀ : X} (hx₀ : x₀ ∈ interior C) {y₀ : Y} (hy₀ : y₀ ∈ interior D)
    (Δ : frontier C ≃ᵢ frontier D) :
    ∃ g : C → Y, LipschitzWith 1 g ∧
      ∀ a : frontier C,
        g (Set.inclusion hCc.isClosed.frontier_subset a) = (Δ a : Y) := by
  let MX := EquivalentSeminorm.ofContinuousLinearEquiv eX
  let MY := EquivalentSeminorm.ofContinuousLinearEquiv eY
  let cX := coordinateHomeomorph eX x₀
  let cY := coordinateHomeomorph eY y₀
  let C₀ : Set (Fin (m + 1) → ℝ) := cX ⁻¹' C
  let D₀ : Set (Fin (m + 1) → ℝ) := cY ⁻¹' D
  have hCc₀ : IsCompact C₀ := cX.isCompact_preimage.mpr hCc
  have hCv₀ : Convex ℝ C₀ := convex_preimage_coordinateHomeomorph eX x₀ hCv
  have hC₀ : (0 : Fin (m + 1) → ℝ) ∈ interior C₀ :=
    zero_mem_interior_preimage_coordinateHomeomorph eX hx₀
  have hDc₀ : IsCompact D₀ := cY.isCompact_preimage.mpr hDc
  have hDv₀ : Convex ℝ D₀ := convex_preimage_coordinateHomeomorph eY y₀ hDv
  have hD₀ : (0 : Fin (m + 1) → ℝ) ∈ interior D₀ :=
    zero_mem_interior_preimage_coordinateHomeomorph eY hy₀
  let qX : frontier C₀ ≃ frontier C :=
    MathlibAnnex.Homeomorph.frontierPreimageEquiv cX C
  let qY : frontier D₀ ≃ frontier D :=
    MathlibAnnex.Homeomorph.frontierPreimageEquiv cY D
  let δ : frontier C₀ ≃ frontier D₀ := qX.trans (Δ.toEquiv.trans qY.symm)
  have hδeval (a : frontier C₀) :
      cY (δ a : Fin (m + 1) → ℝ) = (Δ (qX a) : Y) := by
    change cY (cY.symm (Δ (qX a) : Y)) = (Δ (qX a) : Y)
    exact cY.apply_symm_apply _
  have hδ : ∀ a b : frontier C₀,
      MY.p ((δ a : Fin (m + 1) → ℝ) - (δ b : Fin (m + 1) → ℝ)) =
        MX.p ((a : Fin (m + 1) → ℝ) - (b : Fin (m + 1) → ℝ)) := by
    intro a b
    calc
      MY.p ((δ a : Fin (m + 1) → ℝ) - (δ b : Fin (m + 1) → ℝ)) =
          dist (cY (δ a)) (cY (δ b)) :=
        (dist_coordinateHomeomorph_eq eY y₀ _ _).symm
      _ = dist (Δ (qX a)) (Δ (qX b)) := by rw [hδeval, hδeval, Subtype.dist_eq]
      _ = dist (qX a) (qX b) := Δ.dist_eq _ _
      _ = MX.p ((a : Fin (m + 1) → ℝ) - (b : Fin (m + 1) → ℝ)) :=
        dist_coordinateHomeomorph_eq eX x₀ _ _
  obtain ⟨h, htrace, hbound⟩ :=
    hext MX MY hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ hδ
  let pull : C → C₀ := fun x => ⟨cX.symm (x : X), by
    change cX (cX.symm (x : X)) ∈ C
    simpa only [cX.apply_symm_apply] using x.property⟩
  let g : C → Y := fun x => cY (h (pull x))
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.mk_one
    intro x y
    calc
      dist (g x) (g y) = MY.p (h (pull x) - h (pull y)) :=
        dist_coordinateHomeomorph_eq eY y₀ _ _
      _ ≤ MX.p ((pull x : Fin (m + 1) → ℝ) - (pull y : Fin (m + 1) → ℝ)) :=
        hbound (pull x) (pull y)
      _ = dist (cX (pull x : Fin (m + 1) → ℝ))
          (cX (pull y : Fin (m + 1) → ℝ)) :=
        (dist_coordinateHomeomorph_eq eX x₀ _ _).symm
      _ = dist x y := by
        change dist (cX (cX.symm (x : X))) (cX (cX.symm (y : X))) = dist x y
        rw [cX.apply_symm_apply, cX.apply_symm_apply, Subtype.dist_eq]
  refine ⟨g, hg, ?_⟩
  intro a
  let a₀ : frontier C₀ := qX.symm a
  have hpull : pull (Set.inclusion hCc.isClosed.frontier_subset a) =
      Set.inclusion hCc₀.isClosed.frontier_subset a₀ := by
    apply Subtype.ext
    rfl
  change cY (h (pull (Set.inclusion hCc.isClosed.frontier_subset a))) = (Δ a : Y)
  rw [hpull, htrace a₀, hδeval]
  dsimp only [a₀]
  rw [qX.apply_symm_apply]

/-- The centered dimension theorem is applied only after translating the two
bodies independently. No prescribed correspondence between the centers is used. -/
theorem finrank_eq_of_centered_frontier_dimension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    (hdimension : ∀ {C₀ : Set X} {D₀ : Set Y},
      IsCompact C₀ → Convex ℝ C₀ → (0 : X) ∈ interior C₀ →
      IsCompact D₀ → Convex ℝ D₀ → (0 : Y) ∈ interior D₀ →
      (frontier C₀ ≃ᵢ frontier D₀) → Module.finrank ℝ X = Module.finrank ℝ Y)
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C) (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hDi : (interior D).Nonempty)
    (Δ : frontier C ≃ᵢ frontier D) :
    Module.finrank ℝ X = Module.finrank ℝ Y := by
  obtain ⟨x₀, hx₀⟩ := hCi
  obtain ⟨y₀, hy₀⟩ := hDi
  let cX := _root_.AffineIsometryEquiv.constVAdd ℝ X x₀
  let cY := _root_.AffineIsometryEquiv.constVAdd ℝ Y y₀
  let C₀ : Set X := cX ⁻¹' C
  let D₀ : Set Y := cY ⁻¹' D
  have hCc₀ : IsCompact C₀ := cX.toHomeomorph.isCompact_preimage.mpr hCc
  have hDc₀ : IsCompact D₀ := cY.toHomeomorph.isCompact_preimage.mpr hDc
  have hCv₀ : Convex ℝ C₀ := hCv.affine_preimage cX.toAffineEquiv.toAffineMap
  have hDv₀ : Convex ℝ D₀ := hDv.affine_preimage cY.toAffineEquiv.toAffineMap
  have hC₀ : (0 : X) ∈ interior C₀ := by
    change (0 : X) ∈ interior (cX.toHomeomorph ⁻¹' C)
    rw [← cX.toHomeomorph.preimage_interior]
    change x₀ + 0 ∈ interior C
    simpa only [add_zero] using hx₀
  have hD₀ : (0 : Y) ∈ interior D₀ := by
    change (0 : Y) ∈ interior (cY.toHomeomorph ⁻¹' D)
    rw [← cY.toHomeomorph.preimage_interior]
    change y₀ + 0 ∈ interior D
    simpa only [add_zero] using hy₀
  let Δ₀ : frontier C₀ ≃ᵢ frontier D₀ :=
    (MathlibAnnex.AffineIsometryEquiv.frontierPreimageIsometryEquiv cX C).trans
      (Δ.trans (MathlibAnnex.AffineIsometryEquiv.frontierPreimageIsometryEquiv cY D).symm)
  exact hdimension hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ Δ₀

end MathlibAnnex.ConvexBoundary

/-- Assemble the prescribed boundary extension from the two genuine upstream
mathematical statements, supplied here as ordinary hypotheses. The final map
is the transported model map. The unconditional theorem remains unimplemented
until its actual upstream declarations have been received and connected. -/
theorem MathlibAnnex.IsometryEquiv.exists_affine_extension_of_centered_dimension_and_coordinate_extension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    (hdimension : ∀ {C₀ : Set X} {D₀ : Set Y},
      IsCompact C₀ → Convex ℝ C₀ → (0 : X) ∈ interior C₀ →
      IsCompact D₀ → Convex ℝ D₀ → (0 : Y) ∈ interior D₀ →
      (frontier C₀ ≃ᵢ frontier D₀) → Module.finrank ℝ X = Module.finrank ℝ Y)
    (hext : ∀ {m : ℕ}
      (MX MY : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
      {C₀ D₀ : Set (Fin (m + 1) → ℝ)}
      (hCc₀ : IsCompact C₀) (hCv₀ : Convex ℝ C₀)
      (hC₀ : (0 : Fin (m + 1) → ℝ) ∈ interior C₀)
      (hDc₀ : IsCompact D₀) (hDv₀ : Convex ℝ D₀)
      (hD₀ : (0 : Fin (m + 1) → ℝ) ∈ interior D₀)
      (δ : frontier C₀ ≃ frontier D₀),
      (∀ a b : frontier C₀,
        MY.p ((δ a : Fin (m + 1) → ℝ) - (δ b : Fin (m + 1) → ℝ)) =
          MX.p ((a : Fin (m + 1) → ℝ) - (b : Fin (m + 1) → ℝ))) →
      ∃ h : C₀ → (Fin (m + 1) → ℝ),
        (∀ a : frontier C₀,
          h (Set.inclusion hCc₀.isClosed.frontier_subset a) = (δ a : Fin (m + 1) → ℝ)) ∧
        ∀ x y : C₀, MY.p (h x - h y) ≤
          MX.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)))
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (Δ : frontier C ≃ᵢ frontier D) :
    ∃ T : X ≃ᵃⁱ[ℝ] Y,
      (∀ a : frontier C, T (a : X) = (Δ a : Y)) ∧
      T '' C = D ∧
      ∀ S : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, S (a : X) = (Δ a : Y)) → S = T := by
  classical
  have hdim : Module.finrank ℝ X = Module.finrank ℝ Y :=
    MathlibAnnex.ConvexBoundary.finrank_eq_of_centered_frontier_dimension
      hdimension hCc hCv hCi hDc hDv hDi Δ
  have hpos : 0 < Module.finrank ℝ X :=
    (Module.finrank_pos_iff (R := ℝ)).2 inferInstance
  let m : ℕ := Module.finrank ℝ X - 1
  have hmX : m + 1 = Module.finrank ℝ X := by dsimp [m]; omega
  have hmY : m + 1 = Module.finrank ℝ Y := hmX.trans hdim
  let eX : (Fin (m + 1) → ℝ) ≃L[ℝ] X :=
    ContinuousLinearEquiv.ofFinrankEq (by
      calc
        Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := Module.finrank_fin_fun ℝ
        _ = Module.finrank ℝ X := hmX)
  let eY : (Fin (m + 1) → ℝ) ≃L[ℝ] Y :=
    ContinuousLinearEquiv.ofFinrankEq (by
      calc
        Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := Module.finrank_fin_fun ℝ
        _ = Module.finrank ℝ Y := hmY)
  obtain ⟨x₀, hx₀⟩ := hCi
  obtain ⟨y₀, hy₀⟩ := hDi
  obtain ⟨g, hg, hgtrace⟩ :=
    MathlibAnnex.ConvexBoundary.exists_nonexpansive_on_body_of_coordinate_extension
      eX eY (hext (m := m)) hCc hCv hDc hDv hx₀ hy₀ Δ
  obtain ⟨S, hStrace, hSbody, hSimage, hSunique⟩ :=
    MathlibAnnex.IsometryEquiv.exists_affine_extension_of_nonexpansive
      hdim hCc hCv ⟨x₀, hx₀⟩ hDc hDv ⟨y₀, hy₀⟩ Δ g hg hgtrace
  let cX := MathlibAnnex.ConvexBoundary.coordinateModelChart eX x₀
  let cY := MathlibAnnex.ConvexBoundary.coordinateModelChart eY y₀
  let T₀ := cX.trans (S.trans cY.symm)
  let T : X ≃ᵃⁱ[ℝ] Y :=
    MathlibAnnex.ConvexBoundary.transportAffineIsometryEquiv eX eY x₀ y₀ T₀
  have hT : T = S :=
    MathlibAnnex.ConvexBoundary.transportAffineIsometryEquiv_conjugate eX eY x₀ y₀ S
  refine ⟨T, ?_, ?_, ?_⟩
  · intro a
    rw [hT]
    exact hStrace a
  · rw [hT]
    exact hSimage
  · intro U hU
    exact (hSunique U hU).trans hT.symm
