/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2QuaternionProjective
import MathlibAnnex.LinearAlgebra.Projectivization.PairSpan
import MathlibAnnex.LinearAlgebra.Projectivization.RealCollineation

/-!
# A real linear implementation supplied by every actual M₂ meet equivalence

Every actual two-plane is already an oriented quaternion plane. Incidence
therefore transports the line through two distinct real projective points.
Uniqueness of that actual two-plane gives pair-span preservation. Projective
span induction gives all spans, including empty and dependent families, and
the existing real fundamental theorem supplies one real linear map with its
actual inverse. The resulting plane formula concerns the specified `h`.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization Quaternion

theorem realProjectiveMeetEquiv_pair_span
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (p q r : ℙ ℝ ℍ) :
    realProjectiveMeetEquiv h hh r ∈ Subspace.span
      ({realProjectiveMeetEquiv h hh p, realProjectiveMeetEquiv h hh q} : Set (ℙ ℝ ℍ)) ↔
        r ∈ Subspace.span ({p, q} : Set (ℙ ℝ ℍ)) := by
  let e := realProjectiveMeetEquiv h hh
  change e r ∈ Subspace.span ({e p, e q} : Set (ℙ ℝ ℍ)) ↔
    r ∈ Subspace.span ({p, q} : Set (ℙ ℝ ℍ))
  by_cases hpq : p = q
  · simp only [hpq, Set.insert_eq_of_mem, Set.mem_singleton_iff, Subspace.mem_span_singleton_iff, e.injective.eq_iff]
  let L := Subspace.submodule (Subspace.span ({p, q} : Set (ℙ ℝ ℍ)))
  have hL : Module.finrank ℝ L = 2 := Subspace.finrank_submodule_span_pair p q hpq
  obtain ⟨P, hP⟩ := OrientedTwoPlane.exists_toSubmodule_eq L hL
  let F := filterQuaternionPlaneEquiv.symm P
  have hF : (filterQuaternionPlaneEquiv F).toSubmodule = L := by
    rw [show filterQuaternionPlaneEquiv F = P from filterQuaternionPlaneEquiv.apply_symm_apply P]
    exact hP
  have hpL : p.submodule ≤ L := by
    rw [← Submodule.mem_projectivization_iff_submodule_le,
      Subspace.submodule.symm_apply_apply]
    exact Subspace.subset_span _ (by simp)
  have hqL : q.submodule ≤ L := by
    rw [← Submodule.mem_projectivization_iff_submodule_le,
      Subspace.submodule.symm_apply_apply]
    exact Subspace.subset_span _ (by simp)
  let L' := (filterQuaternionPlaneEquiv (coordinateFilterMap 2 h F)).toSubmodule
  have hpi : e p ∈ L'.projectivization := by
    apply (Submodule.mem_projectivization_iff_submodule_le L' (e p)).mpr
    apply (realProjectiveMeetEquiv_plane_incidence h hh p F).mpr
    simpa only [hF] using hpL
  have hqi : e q ∈ L'.projectivization := by
    apply (Submodule.mem_projectivization_iff_submodule_le L' (e q)).mpr
    apply (realProjectiveMeetEquiv_plane_incidence h hh q F).mpr
    simpa only [hF] using hqL
  have hL' : L' = Subspace.submodule
      (Subspace.span ({e p, e q} : Set (ℙ ℝ ℍ))) := by
    apply Projectivization.line_unique (e.injective.ne hpq) L'
      (Subspace.submodule (Subspace.span ({e p, e q} : Set (ℙ ℝ ℍ))))
      (finrank_filterQuaternionPlane _) (Subspace.finrank_submodule_span_pair _ _ (e.injective.ne hpq))
      hpi hqi
    · rw [Subspace.submodule.symm_apply_apply]
      exact Subspace.subset_span _ (by simp)
    · rw [Subspace.submodule.symm_apply_apply]
      exact Subspace.subset_span _ (by simp)
  have hi := realProjectiveMeetEquiv_plane_incidence h hh r F
  rw [hF] at hi
  change (e r).submodule ≤ L' ↔ r.submodule ≤ L at hi
  rw [hL', ← Submodule.mem_projectivization_iff_submodule_le,
    ← Submodule.mem_projectivization_iff_submodule_le,
    Subspace.submodule.symm_apply_apply, Subspace.submodule.symm_apply_apply] at hi
  exact hi

/-- Every set is preserved by the same actual projective action, not only
generic triples or independent finite sets. -/
theorem realProjectiveMeetEquiv_span
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (s : Set (ℙ ℝ ℍ)) (p : ℙ ℝ ℍ) :
    realProjectiveMeetEquiv h hh p ∈ Subspace.span (realProjectiveMeetEquiv h hh '' s) ↔
      p ∈ Subspace.span s :=
  Subspace.span_image_iff_of_pair_span (realProjectiveMeetEquiv h hh)
    (realProjectiveMeetEquiv_pair_span h hh) s p

theorem exists_real_linearEquiv_realProjectiveMeetEquiv
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h) :
    ∃ U : ℍ ≃ₗ[ℝ] ℍ,
      Projectivization.map U.toLinearMap U.injective = realProjectiveMeetEquiv h hh ∧
      Projectivization.map U.symm.toLinearMap U.symm.injective = (realProjectiveMeetEquiv h hh).symm :=
  Projectivization.exists_real_linearEquiv_and_inverse_of_finite_span
    (realProjectiveMeetEquiv h hh)
    (fun s _ p => (realProjectiveMeetEquiv_span h hh s p).symm)
    (by rw [Quaternion.rank_eq_four]; norm_num)

/-- Equality of actual planes under the same implementing real linear map. -/
theorem map_filterQuaternionPlane_of_realProjectiveMeetEquiv
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (U : ℍ ≃ₗ[ℝ] ℍ)
    (hU : Projectivization.map U.toLinearMap U.injective = realProjectiveMeetEquiv h hh)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    ((filterQuaternionPlaneEquiv F).toSubmodule).map U.toLinearMap =
      (filterQuaternionPlaneEquiv (coordinateFilterMap 2 h F)).toSubmodule := by
  have hi (x : ℍ) (hx : x ≠ 0) :
      U x ∈ (filterQuaternionPlaneEquiv (coordinateFilterMap 2 h F)).toSubmodule ↔
        x ∈ (filterQuaternionPlaneEquiv F).toSubmodule := by
    have h := realProjectiveMeetEquiv_plane_incidence h hh (mk ℝ x hx) F
    rw [← hU, Projectivization.map_mk, Projectivization.submodule_mk,
      Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
      Submodule.span_singleton_le_iff_mem] at h
    exact h
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simpa only [hx0, map_zero] using
        (filterQuaternionPlaneEquiv (coordinateFilterMap 2 h F)).toSubmodule.zero_mem
    · exact (hi x hx0).mpr hx
  · intro hy
    refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
    by_cases hy0 : y = 0
    · simpa only [hy0, map_zero] using (filterQuaternionPlaneEquiv F).toSubmodule.zero_mem
    · have hx0 : U.symm y ≠ 0 := by simpa only [map_zero] using U.symm.injective.ne hy0
      exact (hi (U.symm y) hx0).mp (by simpa only [U.apply_symm_apply] using hy)

/-- Typed-filter form of the actual projective action. -/
def filterRealProjectiveMeetEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) :
    (ℙ ℝ ℍ) ≃ (ℙ ℝ ℍ) :=
  realProjectiveMeetEquiv (filterCoordinateMap 2 h)
    (isClosureEquiv_coordinateMeetClosure_filterCoordinateMap h hh)

/-- Original-assumption supplier for §13: one real linear map implements the
point action extracted from this arbitrary actual raw-meet equivalence, and
its own inverse implements the inverse action and inverse plane transport. -/
theorem exists_real_linearEquiv_plane_transport_of_meetClosureEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) :
    ∃ U : ℍ ≃ₗ[ℝ] ℍ,
      Projectivization.map U.toLinearMap U.injective = filterRealProjectiveMeetEquiv h hh ∧
      Projectivization.map U.symm.toLinearMap U.symm.injective = (filterRealProjectiveMeetEquiv h hh).symm ∧
      (∀ F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
        ((filterQuaternionPlaneEquiv F).toSubmodule).map U.toLinearMap =
          (filterQuaternionPlaneEquiv (h F)).toSubmodule) ∧
      (∀ F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
        ((filterQuaternionPlaneEquiv F).toSubmodule).map U.symm.toLinearMap =
          (filterQuaternionPlaneEquiv (h.symm F)).toSubmodule) := by
  let k := filterCoordinateMap 2 h
  have hk := isClosureEquiv_coordinateMeetClosure_filterCoordinateMap h hh
  obtain ⟨U, hU, hUi⟩ := exists_real_linearEquiv_realProjectiveMeetEquiv k hk
  refine ⟨U, hU, hUi, ?_, ?_⟩
  · intro F
    simpa only [k, coordinateFilterMap_filterCoordinateMap] using
      map_filterQuaternionPlane_of_realProjectiveMeetEquiv k hk U hU F
  · intro F
    have hUi' : Projectivization.map U.symm.toLinearMap U.symm.injective =
        realProjectiveMeetEquiv k.symm hk.symm := by rw [hUi, realProjectiveMeetEquiv_symm]
    have hi := map_filterQuaternionPlane_of_realProjectiveMeetEquiv k.symm hk.symm U.symm hUi' F
    have hkInv : k.symm = filterCoordinateMap 2 h.symm := by apply Equiv.ext; intro p; rfl
    simpa only [hkInv, coordinateFilterMap_filterCoordinateMap] using hi

theorem realProjectiveQuaternionStar_filterRealProjectiveMeetEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h)
    (p : ℙ ℝ ℍ) :
    realProjectiveQuaternionStar (filterRealProjectiveMeetEquiv h hh p) =
      h '' realProjectiveQuaternionStar p := by
  unfold filterRealProjectiveMeetEquiv
  have hi := realProjectiveQuaternionStar_realProjectiveMeetEquiv (filterCoordinateMap 2 h)
      (isClosureEquiv_coordinateMeetClosure_filterCoordinateMap h hh) p
  simp only [coordinateFilterMap_filterCoordinateMap] at hi
  exact hi

/-- Equality on every actual projective star is precisely the usual scalar
ambiguity in GL₄(ℝ). This gives uniqueness of the induced projective class. -/
theorem real_linearEquiv_star_action_eq_iff (U V : ℍ ≃ₗ[ℝ] ℍ) :
    (∀ p : ℙ ℝ ℍ,
      realProjectiveQuaternionStar (Projectivization.map U.toLinearMap U.injective p) =
        realProjectiveQuaternionStar (Projectivization.map V.toLinearMap V.injective p)) ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℍ, U x = c • V x := by
  rw [← Projectivization.linearEquiv_map_eq_iff_exists_ne_zero_smul U V
    (by rw [Quaternion.rank_eq_four]; norm_num)]
  constructor
  · intro h
    funext p
    exact realProjectiveQuaternionStar_injective (h p)
  · intro h p
    rw [h]

/-- The original star formulation of Lemma 13.2, with uniqueness expressed
as the exact nonzero-real-scalar relation defining a projective linear class.
The same inverse linear map transports the inverse stars. -/
theorem exists_unique_projective_real_linearEquiv_of_meetClosureEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) :
    ∃ U : ℍ ≃ₗ[ℝ] ℍ,
      (∀ p : ℙ ℝ ℍ,
        realProjectiveQuaternionStar (Projectivization.map U.toLinearMap U.injective p) =
          h '' realProjectiveQuaternionStar p) ∧
      (∀ p : ℙ ℝ ℍ,
        realProjectiveQuaternionStar (Projectivization.map U.symm.toLinearMap U.symm.injective p) =
          h.symm '' realProjectiveQuaternionStar p) ∧
      (∀ V : ℍ ≃ₗ[ℝ] ℍ,
        (∀ p : ℙ ℝ ℍ,
          realProjectiveQuaternionStar (Projectivization.map V.toLinearMap V.injective p) =
            h '' realProjectiveQuaternionStar p) →
          ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℍ, V x = c • U x) := by
  obtain ⟨U, hU, hUi, _, _⟩ := exists_real_linearEquiv_plane_transport_of_meetClosureEquiv h hh
  have hs (p : ℙ ℝ ℍ) :
      realProjectiveQuaternionStar (Projectivization.map U.toLinearMap U.injective p) =
        h '' realProjectiveQuaternionStar p := by
    rw [hU]
    exact realProjectiveQuaternionStar_filterRealProjectiveMeetEquiv h hh p
  refine ⟨U, hs, ?_, ?_⟩
  · intro p
    have hsi := realProjectiveQuaternionStar_filterRealProjectiveMeetEquiv h hh
      ((filterRealProjectiveMeetEquiv h hh).symm p)
    rw [Equiv.apply_symm_apply] at hsi
    rw [hUi]
    have hi := congrArg (Set.image h.symm) hsi
    simpa only [Equiv.symm_image_image] using hi.symm
  · intro V hV
    apply (real_linearEquiv_star_action_eq_iff V U).mp
    intro p
    exact (hV p).trans (hs p).symm

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
