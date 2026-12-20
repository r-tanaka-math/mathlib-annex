/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2QuaternionGraphs
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2HomogeneousFilterLift
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.QuaternionUnitaryGraphs
import MathlibAnnex.Analysis.Quaternion.RealProjectiveThree

/-!
# Actual RP³ points, unitary-graph stars, and the same meet automorphism

The forward map is literal incidence with actual quaternion two-planes.
Surjectivity uses the proved unit-quaternion supplier for every SO(3) rotation.
Injectivity uses the quaternion centralizer calculation. Thus transporting the
already constructed graph-index equivalence gives an actual projective-point
equivalence for the specified meet automorphism, with its own inverse.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization Quaternion

theorem quaternionStar_eq_coordinate_unitaryGraph
    (q : ℍ) (hq : ‖q‖ = 1) (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2)
    (hU : conjugationRotation q hq = BlochSphere.unitaryRotation U) :
    quaternionStar q = coordinateEquiv 2 '' unitaryGraph U := by
  ext F
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective F
  rw [Set.mem_image_equiv, Equiv.symm_apply_apply]
  change q ∈ (filterQuaternionPlaneEquiv (coordinateEquiv 2 p)).toSubmodule ↔ _
  rw [filterQuaternionPlaneEquiv_coordinate, OrientedTwoPlane.toSubmodule_ofImaginaryPair,
    mem_intertwiningPlane_iff_sphereGraph q hq, hU]
  simp only [ImaginaryUnit.toBlochSphere_ofBlochSphere]
  exact blochPairEquiv_mem_sphereGraph_iff U p

theorem conjugationRotation_eq_of_quaternionStar_eq
    (q r : ℍ) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h : quaternionStar q = quaternionStar r) :
    conjugationRotation q hq = conjugationRotation r hr := by
  apply BlochSphere.orthogonalEquiv_injective
  apply Equiv.ext
  intro p
  apply BlochSphere.toEuclidean_injective
  rw [BlochSphere.toEuclidean_orthogonalEquiv, BlochSphere.toEuclidean_orthogonalEquiv]
  let x : ImaginaryUnit := ImaginaryUnit.ofBlochSphere p
  let y : ImaginaryUnit := conjugationImaginaryEquiv q hq x
  let P : OrientedTwoPlane := OrientedTwoPlane.ofImaginaryPair (x, y)
  let F := filterQuaternionPlaneEquiv.symm P
  have hFq : F ∈ quaternionStar q := by
    change q ∈ (filterQuaternionPlaneEquiv F).toSubmodule
    rw [show filterQuaternionPlaneEquiv F = P from
      filterQuaternionPlaneEquiv.apply_symm_apply P,
      OrientedTwoPlane.toSubmodule_ofImaginaryPair,
      mem_intertwiningPlane_iff_sphereGraph q hq]
    change conjugationRotation q hq x.toBlochSphere.toEuclidean = y.toBlochSphere.toEuclidean
    exact conjugationRotation_toBlochSphere q hq x
  have hFr : F ∈ quaternionStar r := h ▸ hFq
  change r ∈ (filterQuaternionPlaneEquiv F).toSubmodule at hFr
  rw [show filterQuaternionPlaneEquiv F = P from
    filterQuaternionPlaneEquiv.apply_symm_apply P,
    OrientedTwoPlane.toSubmodule_ofImaginaryPair,
    mem_intertwiningPlane_iff_sphereGraph r hr] at hFr
  change conjugationRotation r hr x.toBlochSphere.toEuclidean = y.toBlochSphere.toEuclidean at hFr
  have hx : x.toBlochSphere = p := ImaginaryUnit.toBlochSphere_ofBlochSphere p
  have hq' := conjugationRotation_toBlochSphere q hq x
  rw [hx] at hq' hFr
  exact hq'.trans hFr.symm

/-- The incidence star remembers the actual real projective point. -/
theorem realProjectiveQuaternionStar_injective : Function.Injective realProjectiveQuaternionStar := by
  intro p r h
  let q := (normalizeNonzero p.rep p.rep_nonzero).val
  let s := (normalizeNonzero r.rep r.rep_nonzero).val
  have hq : ‖q‖ = 1 := norm_unitSphere _
  have hs : ‖s‖ = 1 := norm_unitSphere _
  have hq0 : q ≠ 0 := unitSphere_ne_zero _
  have hs0 : s ≠ 0 := unitSphere_ne_zero _
  have hpmk : mk ℝ q hq0 = p := (realProjective_mk_normalizeNonzero p.rep p.rep_nonzero).trans p.mk_rep
  have hrmk : mk ℝ s hs0 = r := (realProjective_mk_normalizeNonzero r.rep r.rep_nonzero).trans r.mk_rep
  have hstar : quaternionStar q = quaternionStar s := by
    rw [← hpmk, ← hrmk] at h
    exact h
  obtain ⟨c, hc⟩ := exists_real_smul_of_conjugationRotation_eq q s hq hs
    (conjugationRotation_eq_of_quaternionStar_eq q s hq hs hstar)
  rw [← hpmk, ← hrmk]
  symm
  exact (mk_eq_mk_iff' ℝ s q hs0 hq0).mpr ⟨c, hc.symm⟩

/-- This is the actual inverse-coordinate image of the whole incidence star. -/
def realProjectiveQuaternionGraph (p : ℙ ℝ ℍ) : UnitaryGraphIndex :=
  ⟨(coordinateEquiv 2) ⁻¹' realProjectiveQuaternionStar p, by
    obtain ⟨U, hU⟩ := exists_unitaryGraph_realProjectiveQuaternionStar p
    refine ⟨U, ?_⟩
    rw [hU]
    ext r
    simp⟩

theorem image_realProjectiveQuaternionGraph (p : ℙ ℝ ℍ) :
    coordinateEquiv 2 '' (realProjectiveQuaternionGraph p).val = realProjectiveQuaternionStar p :=
  (coordinateEquiv 2).image_preimage _

theorem realProjectiveQuaternionGraph_injective : Function.Injective realProjectiveQuaternionGraph := by
  intro p q h
  apply realProjectiveQuaternionStar_injective
  rw [← image_realProjectiveQuaternionGraph, ← image_realProjectiveQuaternionGraph, h]

theorem realProjectiveQuaternionGraph_surjective : Function.Surjective realProjectiveQuaternionGraph := by
  intro G
  let U := graphRepresentative G
  obtain ⟨q, hq, hR⟩ := exists_unitQuaternion_conjugationRotation
    (BlochSphere.unitaryRotation U) (BlochSphere.det_unitaryRotation U)
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hq
    exact zero_ne_one hq
  refine ⟨mk ℝ q hq0, ?_⟩
  apply Subtype.ext
  change (coordinateEquiv 2) ⁻¹' quaternionStar q = G.val
  rw [quaternionStar_eq_coordinate_unitaryGraph q hq U hR,
    Equiv.preimage_image, unitaryGraph_graphRepresentative]

/-- Full bijection with the existing actual graph-index carrier. -/
def realProjectiveQuaternionGraphEquiv : (ℙ ℝ ℍ) ≃ UnitaryGraphIndex :=
  Equiv.ofBijective realProjectiveQuaternionGraph
    ⟨realProjectiveQuaternionGraph_injective, realProjectiveQuaternionGraph_surjective⟩

@[simp] theorem realProjectiveQuaternionGraphEquiv_apply (p : ℙ ℝ ℍ) :
    realProjectiveQuaternionGraphEquiv p = realProjectiveQuaternionGraph p := rfl

theorem realProjectiveQuaternionStar_graphEquiv_symm (G : UnitaryGraphIndex) :
    realProjectiveQuaternionStar (realProjectiveQuaternionGraphEquiv.symm G) =
      coordinateEquiv 2 '' G.val := by
  rw [← image_realProjectiveQuaternionGraph]
  exact congrArg (fun K : UnitaryGraphIndex => coordinateEquiv 2 '' K.val)
    (realProjectiveQuaternionGraphEquiv.apply_symm_apply G)

/-- The projective-point action of the specified raw-meet equivalence. -/
def realProjectiveMeetEquiv (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h) :
    (ℙ ℝ ℍ) ≃ (ℙ ℝ ℍ) :=
  (realProjectiveQuaternionGraphEquiv.trans (graphIndexEquiv h hh)).trans
    realProjectiveQuaternionGraphEquiv.symm

@[simp] theorem realProjectiveMeetEquiv_symm (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h) :
    (realProjectiveMeetEquiv h hh).symm = realProjectiveMeetEquiv h.symm hh.symm := by
  ext p
  rfl

/-- Equality of whole actual incidence stars, for this `h` and this point map. -/
theorem realProjectiveQuaternionStar_realProjectiveMeetEquiv
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (p : ℙ ℝ ℍ) :
    realProjectiveQuaternionStar (realProjectiveMeetEquiv h hh p) =
      coordinateFilterMap 2 h '' realProjectiveQuaternionStar p := by
  rw [realProjectiveMeetEquiv, Equiv.trans_apply, Equiv.trans_apply,
    realProjectiveQuaternionStar_graphEquiv_symm]
  change coordinateEquiv 2 '' (h '' (realProjectiveQuaternionGraph p).val) = _
  rw [← image_realProjectiveQuaternionGraph p, Set.image_image, Set.image_image]
  congr 1
  funext r
  exact (coordinateFilterMap_apply 2 h r).symm

/-- Plane incidence is transported for every real projective point. Both
orientations are retained as elements of the actual filter carrier. -/
theorem realProjectiveMeetEquiv_plane_incidence
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (p : ℙ ℝ ℍ) (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    (realProjectiveMeetEquiv h hh p).submodule ≤
        (filterQuaternionPlaneEquiv (coordinateFilterMap 2 h F)).toSubmodule ↔
      p.submodule ≤ (filterQuaternionPlaneEquiv F).toSubmodule := by
  rw [← mem_realProjectiveQuaternionStar_iff, ← mem_realProjectiveQuaternionStar_iff,
    realProjectiveQuaternionStar_realProjectiveMeetEquiv]
  simp only [Set.mem_image_equiv, Equiv.symm_apply_apply]

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
