/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.PlaneGraphCharts

/-!
# The ordinary analytic oriented Grassmannian and its sphere coordinates

The carrier is the literal quotient of orthonormal two-frames by SO(2), and
its topology was independently constructed as that quotient topology. Its
atlas is now the ordinary positive graph atlas: a chart records the two
columns of the graph over the first two vectors of a real orthonormal basis.
The compatibility calculation in `PlaneGraphCharts`, together with its
ordered orthonormal-basis extension cover, proves this atlas is analytic.

The quaternion sphere coordinates and the same inverse therefore form an
actual analytic diffeomorphism to this ordinary Grassmannian manifold. Every
ordinary graph chart belongs to its maximal analytic atlas. The natural
real-linear action, with the same linear inverse, is analytic for this atlas.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion Manifold ContDiff Topology

namespace Quaternion

open Projectivization.BlochSphere IsManifold
set_option maxHeartbeats 1200000

theorem orientedPlaneGraphChart_transition (B C : OrthonormalBasis (Fin 4) ℝ ℍ) :
    (orientedPlaneGraphChart B).symm.trans (orientedPlaneGraphChart C) =
      (nativePlaneGraphChart B).symm.trans (nativePlaneGraphChart C) := by
  simpa only [orientedPlaneGraphChart,
    Homeomorph.transOpenPartialHomeomorph_eq_trans] using
    (Homeomorph.transOpenPartialHomeomorph_symm_trans
      (e := nativePlaneGraphChart B) (e' := nativePlaneGraphChart C)
      nativeOrientedPlaneHomeomorph.symm)

/-- The ordinary positive graph charts on the independent oriented-frame
quotient topology, covering by extension of each ordered orthonormal frame. -/
instance instChartedSpaceOrientedTwoPlane :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      OrientedTwoPlane where
  atlas := Set.range orientedPlaneGraphChart
  chartAt P := orientedPlaneGraphChart
    (exists_mem_orientedPlaneGraphChart_source P).choose
  mem_chart_source P := (exists_mem_orientedPlaneGraphChart_source P).choose_spec
  chart_mem_atlas P := Set.mem_range_self _

instance instIsManifoldOrientedTwoPlane :
    IsManifold ((𝓡 2).prod (𝓡 2)) ω OrientedTwoPlane where
  compatible := by
    rintro _ _ ⟨B, rfl⟩ ⟨C, rfl⟩
    rw [orientedPlaneGraphChart_transition]
    exact compatible_of_mem_maximalAtlas
      (nativePlaneGraphChart_mem_maximalAtlas B)
      (nativePlaneGraphChart_mem_maximalAtlas C)

/-- Every ordinary graph chart, not only the selected `chartAt`, is in the
maximal analytic atlas of the actual oriented Grassmannian. -/
theorem orientedPlaneGraphChart_mem_maximalAtlas (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    orientedPlaneGraphChart B ∈
      maximalAtlas ((𝓡 2).prod (𝓡 2)) ω OrientedTwoPlane :=
  (subset_maximalAtlas (I := (𝓡 2).prod (𝓡 2)) (n := ω) (M := OrientedTwoPlane))
    (Set.mem_range_self B)

@[simp] theorem mem_orientedPlaneGraphChart_source
    (B : OrthonormalBasis (Fin 4) ℝ ℍ) (P : OrientedTwoPlane) :
    P ∈ (orientedPlaneGraphChart B).source ↔
      nativeOrientedPlaneEquiv.symm P ∈ (nativePlaneGraphChart B).source := by
  change (P ∈ Set.univ ∧ _) ↔ _
  simp only [Set.mem_univ, true_and]
  rfl

@[simp] theorem orientedPlaneGraphChart_target (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    (orientedPlaneGraphChart B).target = Set.univ := by
  ext a
  change (a ∈ Set.univ ∧ nativePlaneGraph B a ∈ Set.univ) ↔ a ∈ Set.univ
  simp only [Set.mem_univ, and_self]

theorem orientedPlaneGraphChart_symm_nativePlaneGraphChart
    (B : OrthonormalBasis (Fin 4) ℝ ℍ) (p : NativeSpherePair)
    (hp : p ∈ (nativePlaneGraphChart B).source) :
    (orientedPlaneGraphChart B).symm (nativePlaneGraphChart B p) =
      nativeOrientedPlaneHomeomorph p := by
  change nativeOrientedPlaneEquiv
    (nativePlaneGraph B (nativePlaneGraphCoordinate B p)) = nativeOrientedPlaneEquiv p
  rw [nativePlaneGraph_coordinate B p hp]

theorem nativePlaneGraphChart_symm_orientedPlaneGraphChart
    (B : OrthonormalBasis (Fin 4) ℝ ℍ) (P : OrientedTwoPlane)
    (hP : P ∈ (orientedPlaneGraphChart B).source) :
    (nativePlaneGraphChart B).symm (orientedPlaneGraphChart B P) =
      nativeOrientedPlaneHomeomorph.symm P := by
  change nativePlaneGraph B
    (nativePlaneGraphCoordinate B (nativeOrientedPlaneEquiv.symm P)) =
      nativeOrientedPlaneEquiv.symm P
  exact nativePlaneGraph_coordinate B (nativeOrientedPlaneEquiv.symm P)
    ((mem_orientedPlaneGraphChart_source B P).mp hP)

/-- Analyticity is proved on the actual ordinary graph patches. -/
theorem contMDiff_nativeOrientedPlaneHomeomorph :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω
      nativeOrientedPlaneHomeomorph := by
  intro p
  obtain ⟨B, hB⟩ := exists_mem_nativePlaneGraphChart_source p
  have hcoord := contMDiffAt_of_mem_maximalAtlas
    (nativePlaneGraphChart_mem_maximalAtlas B) hB
  have hinv := contMDiffAt_symm_of_mem_maximalAtlas (I := (𝓡 2).prod (𝓡 2))
    (x := nativePlaneGraphChart B p) (orientedPlaneGraphChart_mem_maximalAtlas B)
    (by rw [orientedPlaneGraphChart_target]; exact Set.mem_univ _)
  apply (hinv.comp p hcoord).congr_of_eventuallyEq
  filter_upwards [(nativePlaneGraphChart B).open_source.mem_nhds hB] with q hq
  exact (orientedPlaneGraphChart_symm_nativePlaneGraphChart B q hq).symm

/-- The inverse is the same quaternion coordinate map, proved analytic in
the ordinary graph atlas rather than replaced by an unrelated inverse. -/
theorem contMDiff_nativeOrientedPlaneHomeomorph_symm :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω
      nativeOrientedPlaneHomeomorph.symm := by
  intro P
  obtain ⟨B, hB⟩ := exists_mem_orientedPlaneGraphChart_source P
  have hcoord := contMDiffAt_of_mem_maximalAtlas
    (orientedPlaneGraphChart_mem_maximalAtlas B) hB
  have hinv := contMDiffAt_symm_of_mem_maximalAtlas (I := (𝓡 2).prod (𝓡 2))
    (x := orientedPlaneGraphChart B P) (nativePlaneGraphChart_mem_maximalAtlas B)
    (Set.mem_univ _)
  apply (hinv.comp P hcoord).congr_of_eventuallyEq
  filter_upwards [(orientedPlaneGraphChart B).open_source.mem_nhds hB] with Q hQ
  exact (nativePlaneGraphChart_symm_orientedPlaneGraphChart B Q hQ).symm

/-- The ordinary oriented Grassmannian of real two-planes in the quaternions
is analytically diffeomorphic to the product of the two native unit spheres. -/
def nativeOrientedPlaneDiffeomorph :
    NativeSpherePair ≃ₘ^ω⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ OrientedTwoPlane where
  toEquiv := nativeOrientedPlaneEquiv
  contMDiff_toFun := contMDiff_nativeOrientedPlaneHomeomorph
  contMDiff_invFun := contMDiff_nativeOrientedPlaneHomeomorph_symm

@[simp] theorem nativeOrientedPlaneDiffeomorph_apply (p : NativeSpherePair) :
    nativeOrientedPlaneDiffeomorph p = nativeOrientedPlaneEquiv p := rfl

@[simp] theorem nativeOrientedPlaneDiffeomorph_symm_apply (P : OrientedTwoPlane) :
    nativeOrientedPlaneDiffeomorph.symm P = nativeOrientedPlaneEquiv.symm P := rfl

@[simp] theorem nativeOrientedPlaneDiffeomorph_symm_mk (e : OrthonormalTwoFrame) :
    nativeOrientedPlaneDiffeomorph.symm (OrientedTwoPlane.mk e) = e.nativeCoordinates := rfl

/-- The same natural real-linear action is an analytic diffeomorphism of the
ordinary oriented Grassmannian; its inverse uses exactly `U.symm`. -/
def OrientedTwoPlane.mapLinearDiffeomorph (U : ℍ ≃ₗ[ℝ] ℍ) :
    OrientedTwoPlane ≃ₘ^ω⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ OrientedTwoPlane :=
  (nativeOrientedPlaneDiffeomorph.symm.trans (nativePlaneLinearDiffeomorph U)).trans
    nativeOrientedPlaneDiffeomorph

@[simp] theorem OrientedTwoPlane.mapLinearDiffeomorph_apply
    (U : ℍ ≃ₗ[ℝ] ℍ) (P : OrientedTwoPlane) :
    OrientedTwoPlane.mapLinearDiffeomorph U P = OrientedTwoPlane.mapLinear U P := by
  change nativeOrientedPlaneEquiv
    (nativePlaneLinearEquiv U (nativeOrientedPlaneEquiv.symm P)) = _
  rw [nativeOrientedPlaneEquiv_nativePlaneLinearEquiv, Equiv.apply_symm_apply]

@[simp] theorem OrientedTwoPlane.mapLinearDiffeomorph_symm_apply
    (U : ℍ ≃ₗ[ℝ] ℍ) (P : OrientedTwoPlane) :
    (OrientedTwoPlane.mapLinearDiffeomorph U).symm P = OrientedTwoPlane.mapLinear U.symm P := by
  change nativeOrientedPlaneEquiv
    ((nativePlaneLinearEquiv U).symm (nativeOrientedPlaneEquiv.symm P)) = _
  rw [nativePlaneLinearEquiv_symm,
    nativeOrientedPlaneEquiv_nativePlaneLinearEquiv, Equiv.apply_symm_apply]

/-- Native analytic coordinates, ordinary graph-atlas compatibility, and the
prescribed natural action/inverse occur on the same oriented-plane carrier. -/
theorem ordinary_oriented_grassmannian_analytic_coordinates :
    (∀ B : OrthonormalBasis (Fin 4) ℝ ℍ,
      orientedPlaneGraphChart B ∈
        maximalAtlas ((𝓡 2).prod (𝓡 2)) ω OrientedTwoPlane) ∧
    (∀ e : OrthonormalTwoFrame,
      nativeOrientedPlaneDiffeomorph.symm (OrientedTwoPlane.mk e) = e.nativeCoordinates) ∧
    (∀ (U : ℍ ≃ₗ[ℝ] ℍ) (P : OrientedTwoPlane),
      OrientedTwoPlane.mapLinearDiffeomorph U P = OrientedTwoPlane.mapLinear U P ∧
      (OrientedTwoPlane.mapLinearDiffeomorph U).symm P = OrientedTwoPlane.mapLinear U.symm P) :=
  ⟨orientedPlaneGraphChart_mem_maximalAtlas, nativeOrientedPlaneDiffeomorph_symm_mk,
    fun U P => ⟨OrientedTwoPlane.mapLinearDiffeomorph_apply U P,
      OrientedTwoPlane.mapLinearDiffeomorph_symm_apply U P⟩⟩

end Quaternion
