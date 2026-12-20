/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.PlaneGraphCoordinates
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Compatibility with the ordinary oriented-Grassmannian graph charts

The charts here are the ordinary two-by-two graph coordinates relative to
real orthonormal bases, with the positive determinant choosing orientation.
Their maps and inverse maps are intrinsically analytic in the existing
native S² × S² manifold. They are therefore actual members of its maximal
analytic atlas. The same charts on the independently defined ON-frame/SO(2)
quotient have the literal graph-plane inverse. This is the compatibility
certificate beyond merely transporting a manifold structure by an Equiv.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion Manifold ContDiff Topology

namespace Quaternion

open Projectivization.BlochSphere IsManifold
set_option maxHeartbeats 1200000

def basisCoordinateCLM (B : OrthonormalBasis (Fin 4) ℝ ℍ) (i : Fin 4) : ℍ →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).comp
    B.repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem contDiff_vectorMinor (B : OrthonormalBasis (Fin 4) ℝ ℍ) (i j : Fin 4) :
    ContDiff ℝ ω (fun z : ℍ × ℍ => vectorMinor B i j z.1 z.2) :=
  (((basisCoordinateCLM B i).contDiff.comp contDiff_fst).mul
    ((basisCoordinateCLM B j).contDiff.comp contDiff_snd)).sub
    (((basisCoordinateCLM B j).contDiff.comp contDiff_fst).mul
      ((basisCoordinateCLM B i).contDiff.comp contDiff_snd))

theorem contMDiff_nativePlaneMinor (B : OrthonormalBasis (Fin 4) ℝ ℍ) (i j : Fin 4) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ω (nativePlaneMinor B i j) := by
  intro p
  obtain ⟨k, hk⟩ := exists_mem_nativePlaneFrameSource p
  have h := (contDiff_vectorMinor B i j).contDiffAt.comp_contMDiffAt
    ((contMDiffAt_nativePlaneFirstVector k p hk).prodMk_space
      (contMDiffAt_nativePlaneSecondVector k p hk))
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_nativePlaneFrameSource k).mem_nhds hk] with q hq
  change planeMinor B i j (nativeOrientedPlaneEquiv q) =
    vectorMinor B i j (nativePlaneFirstVector k q) (nativePlaneSecondVector k q)
  rw [← nativePlaneFrame_mk k q hq, planeMinor_mk]
  rfl

theorem contDiff_graphFirst (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    ContDiff ℝ ω (graphFirst B) := by
  have h0 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff.comp (contDiff_fst : ContDiff ℝ ω (fun a : PlaneGraphParameter => a.1))).smul_const (B 2)
  have h1 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff.comp (contDiff_fst : ContDiff ℝ ω (fun a : PlaneGraphParameter => a.1))).smul_const (B 3)
  exact ((contDiff_const (c := B 0)).add h0).add h1

theorem contDiff_graphSecond (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    ContDiff ℝ ω (graphSecond B) := by
  have h0 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff.comp (contDiff_snd : ContDiff ℝ ω (fun a : PlaneGraphParameter => a.2))).smul_const (B 2)
  have h1 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff.comp (contDiff_snd : ContDiff ℝ ω (fun a : PlaneGraphParameter => a.2))).smul_const (B 3)
  exact ((contDiff_const (c := B 1)).add h0).add h1

theorem contMDiff_nativePlaneGraph (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    ContMDiff 𝓘(ℝ, PlaneGraphParameter) ((𝓡 2).prod (𝓡 2)) ω (nativePlaneGraph B) := by
  have hvec : ContDiff ℝ ω (fun a : PlaneGraphParameter => nativePairEmbedding (nativePlaneGraph B a)) := by
    rw [contDiff_iff_contDiffAt]
    intro a
    have hu := (linearIndependent_graph_vectors B a).ne_zero 0
    have hr := planeGramResidual_ne_zero _ _ (linearIndependent_graph_vectors B a)
    exact (contDiffAt_gramSchmidtCoordinateVector (graphFirst B a) (graphSecond B a) hu hr).comp a
      ((contDiff_graphFirst B).contDiffAt.prodMk (contDiff_graphSecond B).contDiffAt)
  have hm := hvec.contMDiff
  have h0 : ContMDiff 𝓘(ℝ, PlaneGraphParameter) 𝓘(ℝ, AmbientSpace) ω
      (fun a => (nativePlaneGraph B a).1.val) := contDiff_fst.contMDiff.comp hm
  have h1 : ContMDiff 𝓘(ℝ, PlaneGraphParameter) 𝓘(ℝ, AmbientSpace) ω
      (fun a => (nativePlaneGraph B a).2.val) := contDiff_snd.contMDiff.comp hm
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (h0.codRestrict_sphere (n := 2) (fun a => (nativePlaneGraph B a).1.property)).prodMk
    (h1.codRestrict_sphere (n := 2) (fun a => (nativePlaneGraph B a).2.property))

private theorem contDiff_realPairVector :
    ContDiff ℝ ω (fun z : ℝ × ℝ => (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))) := by
  apply PiLp.contDiff_toLp.comp
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

theorem contMDiffAt_nativePlaneGraphCoordinate (B : OrthonormalBasis (Fin 4) ℝ ℍ)
    (p : NativeSpherePair) (hp : 0 < nativePlaneMinor B 0 1 p) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, PlaneGraphParameter) ω
      (nativePlaneGraphCoordinate B) p := by
  have hr (i j : Fin 4) :
      ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ω
        (fun q => nativePlaneMinor B i j q / nativePlaneMinor B 0 1 q) p := by
    have hd : ContDiffAt ℝ ω (fun z : ℝ × ℝ => z.1 / z.2)
        (nativePlaneMinor B i j p, nativePlaneMinor B 0 1 p) :=
      contDiffAt_fst.div contDiffAt_snd (ne_of_gt hp)
    exact hd.comp_contMDiffAt (f := fun q => (nativePlaneMinor B i j q, nativePlaneMinor B 0 1 q))
      (x := p) ((contMDiff_nativePlaneMinor B i j p).prodMk_space
      (contMDiff_nativePlaneMinor B 0 1 p))
  exact (contDiff_realPairVector.contDiffAt.comp_contMDiffAt ((hr 2 1).prodMk_space (hr 3 1))).prodMk_space
    (contDiff_realPairVector.contDiffAt.comp_contMDiffAt ((hr 0 2).prodMk_space (hr 0 3)))

def nativePlaneGraphChart (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    OpenPartialHomeomorph NativeSpherePair PlaneGraphParameter where
  toFun := nativePlaneGraphCoordinate B
  invFun := nativePlaneGraph B
  source := {p | 0 < nativePlaneMinor B 0 1 p}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' a _ := nativePlaneMinor_graph_pos B a
  left_inv' p hp := nativePlaneGraph_coordinate B p hp
  right_inv' a _ := nativePlaneGraphCoordinate_graph B a
  open_source := isOpen_Ioi.preimage (contMDiff_nativePlaneMinor B 0 1).continuous
  open_target := isOpen_univ
  continuousOn_toFun := fun p hp =>
    (contMDiffAt_nativePlaneGraphCoordinate B p hp).continuousAt.continuousWithinAt
  continuousOn_invFun := (contMDiff_nativePlaneGraph B).continuous.continuousOn

theorem exists_mem_nativePlaneGraphChart_source (p : NativeSpherePair) :
    ∃ B : OrthonormalBasis (Fin 4) ℝ ℍ, p ∈ (nativePlaneGraphChart B).source :=
  exists_nativePlaneMinor_pos p

/-- Both directions of every ordinary positive graph patch are compatible
with the existing native analytic sphere-product manifold. -/
theorem nativePlaneGraphChart_mem_maximalAtlas (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    nativePlaneGraphChart B ∈ maximalAtlas ((𝓡 2).prod (𝓡 2)) ω NativeSpherePair := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro p hp
    simpa only [PlaneGraphParameter, modelWithCornersSelf_prod] using!
      (contMDiffAt_nativePlaneGraphCoordinate B p hp).contMDiffWithinAt
  · simpa only [PlaneGraphParameter, modelWithCornersSelf_prod] using!
      (contMDiff_nativePlaneGraph B).contMDiffOn

/-- These same ordinary graph charts live on the literal oriented-frame
quotient with its independently proved quotient topology. -/
def orientedPlaneGraphChart (B : OrthonormalBasis (Fin 4) ℝ ℍ) :
    OpenPartialHomeomorph OrientedTwoPlane PlaneGraphParameter :=
  nativeOrientedPlaneHomeomorph.symm.toOpenPartialHomeomorph.trans (nativePlaneGraphChart B)

theorem orientedPlaneGraphChart_apply (B : OrthonormalBasis (Fin 4) ℝ ℍ) (P : OrientedTwoPlane) :
    orientedPlaneGraphChart B P = planeGraphCoordinate B P := by
  change planeGraphCoordinate B (nativeOrientedPlaneEquiv (nativeOrientedPlaneEquiv.symm P)) = _
  rw [Equiv.apply_symm_apply]

theorem orientedPlaneGraphChart_symm_apply (B : OrthonormalBasis (Fin 4) ℝ ℍ)
    (a : PlaneGraphParameter) :
    (orientedPlaneGraphChart B).symm a = OrientedTwoPlane.mk (planeGraphFrame B a) :=
  nativeOrientedPlaneEquiv_nativePlaneGraph B a

theorem exists_mem_orientedPlaneGraphChart_source (P : OrientedTwoPlane) :
    ∃ B : OrthonormalBasis (Fin 4) ℝ ℍ, P ∈ (orientedPlaneGraphChart B).source := by
  obtain ⟨B, hB⟩ := exists_mem_nativePlaneGraphChart_source (nativeOrientedPlaneEquiv.symm P)
  exact ⟨B, Set.mem_univ P, hB⟩

/-- A concrete compatibility certificate with the usual oriented-Grassmannian
graph atlas. The independently defined quotient topology, actual graph
inverse, covering, and analytic native atlas membership all occur together. -/
theorem usual_orientedPlane_graph_atlas_compatibility :
    (∀ P : OrientedTwoPlane, ∃ B : OrthonormalBasis (Fin 4) ℝ ℍ,
      P ∈ (orientedPlaneGraphChart B).source) ∧
    (∀ B : OrthonormalBasis (Fin 4) ℝ ℍ,
      nativePlaneGraphChart B ∈ maximalAtlas ((𝓡 2).prod (𝓡 2)) ω NativeSpherePair) ∧
    (∀ (B : OrthonormalBasis (Fin 4) ℝ ℍ) (P : OrientedTwoPlane),
      orientedPlaneGraphChart B P = planeGraphCoordinate B P) ∧
    (∀ (B : OrthonormalBasis (Fin 4) ℝ ℍ) (a : PlaneGraphParameter),
      (orientedPlaneGraphChart B).symm a = OrientedTwoPlane.mk (planeGraphFrame B a)) :=
  ⟨exists_mem_orientedPlaneGraphChart_source,
    nativePlaneGraphChart_mem_maximalAtlas, orientedPlaneGraphChart_apply,
    orientedPlaneGraphChart_symm_apply⟩

end Quaternion
