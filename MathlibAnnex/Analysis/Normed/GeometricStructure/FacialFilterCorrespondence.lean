/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.PhaseFilter
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Proper faces, distance to a kernel, and maximal filter cones

These adapters give the two conclusions about proper faces and the three
equivalent norming conditions on their original carriers. Completeness is not
needed. Nontriviality occurs only in the assertion that every filter is
contained in the cone over a nonempty maximal proper face.
-/

set_option autoImplicit false
noncomputable section
open Set Metric

universe u v

namespace NormedSpace

section Faces

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every nonempty proper real-convex face of the ball extends to an actual
maximal proper face. -/
theorem exists_isMaximalFace_of_nonempty_convex_isExtreme
    {F : Set E} (hne : F.Nonempty) (hconv : Convex ℝ F)
    (hext : IsExtreme ℝ (closedBall (0 : E) 1) F)
    (hproper : F ≠ closedBall (0 : E) 1) :
    ∃ G : Set E, F ⊆ G ∧ IsMaximalFace G :=
  exists_isMaximalFace_of_convex_subset_sphere hne hconv
    (subset_sphere_of_isExtreme_of_ne_closedBall hext hproper)

end Faces

section Exposure

variable (𝕜 : Type v) [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Exposure with the norm of the chosen functional stated as an equality.
The nonempty face, rather than a norm-one premise alone, supplies attainment. -/
theorem IsMaximalFace.exists_norm_eq_one_eq_unitBallSupportFace
    {F : Set E} (hF : IsMaximalFace F) :
    ∃ f : StrongDual 𝕜 E, ‖f‖ = 1 ∧ F = unitBallSupportFace 𝕜 f := by
  obtain ⟨f, hf⟩ := hF.nonempty_supportFunctionals 𝕜
  obtain ⟨x, hx⟩ := hF.nonempty
  have hxnorm : ‖x‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hF.subset_sphere hx
  have hbound := f.le_opNorm x
  rw [hf.2 x hx, norm_one, hxnorm, mul_one] at hbound
  exact ⟨f, le_antisymm hf.1 hbound, hF.eq_unitBallSupportFace 𝕜 hf⟩

end Exposure

section Distance

variable (𝕜 : Type v) [RCLike 𝕜]
variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Right orthogonality to an entire subspace is exactly the equality of the
distance to that subspace with the norm. The subspace contains zero, so no
empty-set convention for `infDist` is used. -/
theorem submodule_subset_birkhoffJamesOrthogonalSet_iff_infDist_eq_norm
    (L : Submodule 𝕜 E) (x : E) :
    (L : Set E) ⊆ birkhoffJamesOrthogonalSet 𝕜 x ↔
      Metric.infDist x (L : Set E) = ‖x‖ := by
  constructor
  · intro hL
    apply le_antisymm
    · simpa only [dist_zero_right] using
        (Metric.infDist_le_dist_of_mem (s := (L : Set E)) (x := x) L.zero_mem)
    · apply (Metric.le_infDist ⟨0, L.zero_mem⟩).2
      intro y hy
      have hxy := hL hy (-1)
      simpa only [neg_one_smul, ← sub_eq_add_neg, dist_eq_norm] using hxy
  · intro hdist y hy a
    have hy' : -(a • y) ∈ L := L.neg_mem (L.smul_mem a hy)
    have h := Metric.infDist_le_dist_of_mem (x := x) hy'
    rw [hdist] at h
    simpa only [dist_eq_norm, sub_neg_eq_add] using h

/-- The existing kernel criterion in both directions, for the same specified
norm-one functional and without any norm-attainment assumption. -/
theorem ker_subset_birkhoffJamesOrthogonalSet_iff_norm_apply_eq
    {f : StrongDual 𝕜 E} (hf : ‖f‖ = 1) (x : E) :
    (f.ker : Set E) ⊆ birkhoffJamesOrthogonalSet 𝕜 x ↔ ‖f x‖ = ‖x‖ := by
  constructor
  · intro h
    exact (mem_absoluteNormingFunctionals_of_kernel_subset 𝕜 hf h).2
  · intro hx y hy
    exact birkhoffJamesOrthogonal_of_mem_absoluteNormingFunctionals_apply_eq_zero
      𝕜 ⟨hf.le, hx⟩ hy

/-- Distance to the actual functional kernel gives the norming criterion. -/
theorem infDist_ker_eq_norm_iff_norm_apply_eq
    {f : StrongDual 𝕜 E} (hf : ‖f‖ = 1) (x : E) :
    Metric.infDist x (f.ker : Set E) = ‖x‖ ↔ ‖f x‖ = ‖x‖ :=
  (submodule_subset_birkhoffJamesOrthogonalSet_iff_infDist_eq_norm 𝕜 f.ker x).symm.trans
    (ker_subset_birkhoffJamesOrthogonalSet_iff_norm_apply_eq 𝕜 hf x)

end Distance

section FilterContainment

variable (𝕜 : Type v) [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- Every actual order filter is contained in the scalar cone over an actual
nonempty maximal proper face. The chosen maximal filter and its common support
are supplied by the existing Zorn and weak-star compactness providers. -/
theorem IsBirkhoffJamesFilter.exists_subset_scalarMultiples_maximalFace
    {U : Set E} (hU : IsBirkhoffJamesFilter 𝕜 U) :
    ∃ F : MaximalUnitBallFace 𝕜 E,
      U ⊆ {x : E | ∃ a : 𝕜, ∃ y ∈ F.val, a • y = x} := by
  letI : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨V, hUV, hV⟩ := hU.exists_maximal 𝕜
  obtain ⟨f, hf⟩ := hV.1.exists_common_absoluteNormingFunctional 𝕜
  have hF := hV.isMaximalFace_unitBallSupportFace 𝕜 hf
  refine ⟨⟨unitBallSupportFace 𝕜 f, hF⟩, ?_⟩
  have hcone := absoluteNormAttainmentSet_eq_scalarMultiples_unitBallSupportFace
    𝕜 (hV.norm_eq_one 𝕜 hf).le hF.nonempty
  simpa only [hV.eq_absoluteNormAttainmentSet 𝕜 hf, hcone] using hUV

end FilterContainment

end NormedSpace
