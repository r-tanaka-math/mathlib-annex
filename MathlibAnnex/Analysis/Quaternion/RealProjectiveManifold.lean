/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.RealProjectiveThree
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The analytic manifold of ordinary RP³

The topology is the independently defined quotient topology of nonzero real
four-vectors. The atlas consists exactly of the four ordinary affine charts
constructed in `RealProjectiveThree`. All chart changes were proved rational
on their actual overlap; they now supply the native `IsManifold` instance.
The normalized affine quaternion is an analytic local section, and it maps
to the prescribed actual PU(2) class.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization Manifold ContDiff

open IsManifold
namespace Quaternion

abbrev RealProjectiveModel := Fin 3 → ℝ

instance instChartedSpaceRealProjective : ChartedSpace RealProjectiveModel (ℙ ℝ ℍ) where
  atlas := Set.range realProjectiveAffineChart
  chartAt p := realProjectiveAffineChart (exists_mem_realProjectiveAffineChart_source p).choose
  mem_chart_source p := (exists_mem_realProjectiveAffineChart_source p).choose_spec
  chart_mem_atlas p := Set.mem_range_self _

instance instIsManifoldRealProjective :
    IsManifold 𝓘(ℝ, RealProjectiveModel) ω (ℙ ℝ ℍ) :=
  isManifold_of_contDiffOn 𝓘(ℝ, RealProjectiveModel) ω (ℙ ℝ ℍ) (by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, Set.inter_univ, Set.preimage_id, Function.id_comp, Function.comp_id,
      OpenPartialHomeomorph.trans_toPartialEquiv,
      OpenPartialHomeomorph.symm_toPartialEquiv, PartialEquiv.trans_source,
      PartialEquiv.symm_source, realProjectiveAffineChart,
      Set.univ_inter]
    convert contDiffOn_realProjectiveAffine_transition i j using 1 <;> try rfl
    apply Set.ext
    intro x
    exact mk_mem_realProjectiveAffineSource_iff j (affineQuaternion i x)
      (affineQuaternion_ne_zero i x))

theorem realProjectiveAffineChart_mem_maximalAtlas (i : Fin 4) :
    realProjectiveAffineChart i ∈ maximalAtlas 𝓘(ℝ, RealProjectiveModel) ω (ℙ ℝ ℍ) :=
  (subset_maximalAtlas (I := 𝓘(ℝ, RealProjectiveModel)) (n := ω) (M := ℙ ℝ ℍ))
    (Set.mem_range_self i)

theorem contMDiffAt_realProjectiveAffineCoordinate (i : Fin 4) (p : ℙ ℝ ℍ)
    (hp : p ∈ realProjectiveAffineSource i) :
    ContMDiffAt 𝓘(ℝ, RealProjectiveModel) 𝓘(ℝ, RealProjectiveModel) ω
      (realProjectiveAffineCoordinate i) p :=
  contMDiffAt_of_mem_maximalAtlas (realProjectiveAffineChart_mem_maximalAtlas i) hp

theorem contMDiff_realProjectiveAffineRay (i : Fin 4) :
    ContMDiff 𝓘(ℝ, RealProjectiveModel) 𝓘(ℝ, RealProjectiveModel) ω
      (realProjectiveAffineRay i) := by
  intro x
  exact contMDiffAt_symm_of_mem_maximalAtlas
    (realProjectiveAffineChart_mem_maximalAtlas i) (Set.mem_univ x)

def affineUnitQuaternion (i : Fin 4) (x : RealProjectiveModel) : UnitSphere :=
  normalizeNonzero (affineQuaternion i x) (affineQuaternion_ne_zero i x)

theorem contDiff_affineUnitQuaternion_val (i : Fin 4) :
    ContDiff ℝ ω (fun x => (affineUnitQuaternion i x).val) := by
  have hq := contDiff_affineQuaternion i
  have hn := hq.norm ℝ (affineQuaternion_ne_zero i)
  exact (hn.inv (fun x => norm_ne_zero_iff.mpr (affineQuaternion_ne_zero i x))).smul hq

@[simp] theorem projectiveUnitaryRealProjectiveHomeomorph_symm_affineRay
    (i : Fin 4) (x : RealProjectiveModel) :
    projectiveUnitaryRealProjectiveHomeomorph.symm (realProjectiveAffineRay i x) =
      projectiveUnitaryTwo (affineUnitQuaternion i x) := rfl

end Quaternion
