/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2PlaneCoordinates

/-!
# The raw M₂ meet automorphisms are exactly lifts of projective plane actions

The reverse implication uses actual norming-profile trichotomy, not an extra
assumption that all point permutations preserve the closure. Arbitrary choices
within the two orientation fibers are allowed because each whole projective
star contains both orientations.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization Quaternion

def quaternionProjectiveLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ) : (ℙ ℝ ℍ) ≃ (ℙ ℝ ℍ) where
  toFun := Projectivization.map U.toLinearMap U.injective
  invFun := Projectivization.map U.symm.toLinearMap U.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h x hx => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, U.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with
    | h x hx => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, U.apply_symm_apply]

theorem image_realProjectiveQuaternionStar_of_plane_transport
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (U : ℍ ≃ₗ[ℝ] ℍ)
    (hπ : ∀ F, filterUnderlyingPlane (h F) = quaternionPlaneLinearAction U (filterUnderlyingPlane F))
    (p : ℙ ℝ ℍ) :
    h '' realProjectiveQuaternionStar p =
      realProjectiveQuaternionStar (quaternionProjectiveLinearEquiv U p) := by
  induction p using Projectivization.ind with
  | h x hx =>
    ext G
    obtain ⟨F, rfl⟩ := h.surjective G
    rw [Set.mem_image_equiv, h.symm_apply_apply]
    change x ∈ (filterQuaternionPlaneEquiv F).toSubmodule ↔
      U x ∈ (filterQuaternionPlaneEquiv (h F)).toSubmodule
    have hp := congrArg Subtype.val (hπ F)
    change (filterQuaternionPlaneEquiv (h F)).toSubmodule =
      ((filterQuaternionPlaneEquiv F).toSubmodule).map U.toLinearMap at hp
    rw [hp, Submodule.mem_map_equiv, U.symm_apply_apply]

theorem image_unitaryGraph_of_projectiveStar_images
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (e : (ℙ ℝ ℍ) ≃ (ℙ ℝ ℍ))
    (he : ∀ p, h '' realProjectiveQuaternionStar p = realProjectiveQuaternionStar (e p))
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    ∃ V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      filterCoordinateMap 2 h '' unitaryGraph U = unitaryGraph V := by
  let G : UnitaryGraphIndex := ⟨unitaryGraph U, U, rfl⟩
  let p := realProjectiveQuaternionGraphEquiv.symm G
  have hp : realProjectiveQuaternionStar p = coordinateEquiv 2 '' unitaryGraph U :=
    realProjectiveQuaternionStar_graphEquiv_symm G
  obtain ⟨V, hV⟩ := exists_unitaryGraph_realProjectiveQuaternionStar (e p)
  refine ⟨V, ?_⟩
  apply (coordinateEquiv 2).injective.image_injective
  calc
    coordinateEquiv 2 '' (filterCoordinateMap 2 h '' unitaryGraph U) =
        h '' (coordinateEquiv 2 '' unitaryGraph U) := by
      rw [Set.image_image, Set.image_image]
      congr 1
      funext q
      simp only [filterCoordinateMap, Equiv.trans_apply, Equiv.apply_symm_apply]
    _ = h '' realProjectiveQuaternionStar p := by rw [hp]
    _ = realProjectiveQuaternionStar (e p) := he p
    _ = coordinateEquiv 2 '' unitaryGraph V := hV

theorem realized_profiles_of_projectiveStar_images
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (e : (ℙ ℝ ℍ) ≃ (ℙ ℝ ℍ))
    (he : ∀ p, h '' realProjectiveQuaternionStar p = realProjectiveQuaternionStar (e p))
    (a : Algebra 2) :
    ∃ b : Algebra 2, normingProfile 2 b = filterCoordinateMap 2 h '' normingProfile 2 a := by
  rcases normingProfile_trichotomy a with ht | ⟨p, hp⟩ | ⟨U, hU⟩
  · exact ⟨0, by rw [normingProfile_zero, ht, Set.image_univ, Set.range_eq_univ.mpr (filterCoordinateMap 2 h).surjective]⟩
  · exact ⟨rankOneWitness 2 (filterCoordinateMap 2 h p), by
      rw [normingProfile_rankOneWitness, hp, Set.image_singleton]⟩
  · obtain ⟨V, hV⟩ := image_unitaryGraph_of_projectiveStar_images h e he U
    exact ⟨V.toContinuousLinearMap, by rw [normingProfile_unitary, hU, hV]⟩

theorem isClosureEquiv_meetClosure_of_projectiveStar_images
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))
    (e : (ℙ ℝ ℍ) ≃ (ℙ ℝ ℍ))
    (he : ∀ p, h '' realProjectiveQuaternionStar p = realProjectiveQuaternionStar (e p)) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h := by
  let k := filterCoordinateMap 2 h
  have hi : ∀ p, h.symm '' realProjectiveQuaternionStar p = realProjectiveQuaternionStar (e.symm p) := by
    intro p
    have hp := congrArg (Set.image h.symm) (he (e.symm p))
    simpa only [Equiv.symm_image_image, Equiv.apply_symm_apply] using hp.symm
  have hkInv : filterCoordinateMap 2 h.symm = k.symm := by apply Equiv.ext; intro p; rfl
  have hforward := realized_profiles_of_projectiveStar_images h e he
  have hbackward (b : Algebra 2) : ∃ a : Algebra 2, normingProfile 2 b = k '' normingProfile 2 a := by
    obtain ⟨a, ha⟩ := realized_profiles_of_projectiveStar_images h.symm e.symm hi b
    rw [hkInv] at ha
    refine ⟨a, ?_⟩
    rw [ha, Equiv.image_symm_image]
  have hk := isClosureEquiv_coordinateMeetClosure_of_profiles 2 k hforward hbackward
  simpa only [k, coordinateFilterMap_filterCoordinateMap] using
    isClosureEquiv_meetClosure_coordinateFilterMap 2 k hk

/-- A criterion on the actual whole plane fibers, with no restriction on
which of the two orientations is selected by `h`. -/
theorem isClosureEquiv_meetClosure_iff_exists_plane_linearAction
    (h : Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h ↔
      ∃ U : ℍ ≃ₗ[ℝ] ℍ, ∀ F,
        filterUnderlyingPlane (h F) = quaternionPlaneLinearAction U (filterUnderlyingPlane F) := by
  constructor
  · intro hh
    obtain ⟨U, _, _, hU, _⟩ := exists_real_linearEquiv_plane_transport_of_meetClosureEquiv h hh
    exact ⟨U, fun F => Subtype.ext (hU F).symm⟩
  · rintro ⟨U, hU⟩
    exact isClosureEquiv_meetClosure_of_projectiveStar_images h (quaternionProjectiveLinearEquiv U)
      (image_realProjectiveQuaternionStar_of_plane_transport h U hU)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
