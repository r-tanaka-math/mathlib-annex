/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2Boost
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochUnitary

/-!
# The full unitary graph family in Bloch coordinates

Both directions use actual unitary operators on the two-dimensional Hilbert
space. A graph equality is equality on the full sphere, rather than agreement
on two-point transition data. The inverse direction uses the same Bloch
equivalence. This is the bridge needed by the raw second-closure boost.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization
open Projectivization.BlochSphere

theorem blochPairEquiv_mem_sphereGraph_iff
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (p : RayPair 2) :
    blochPairEquiv p ∈ sphereGraph (unitaryRotation U) ↔ p ∈ unitaryGraph U := by
  change unitaryRotation U (bloch p.1).toEuclidean = (bloch p.2).toEuclidean ↔
    ofLinearIsometryEquiv U p.1 = p.2
  rw [unitaryRotation_bloch]
  exact toEuclidean_injective.eq_iff.trans bloch_injective.eq_iff

/-- Every entire complex unitary graph maps to its determinant-one graph. -/
theorem blochPairEquiv_image_unitaryGraph (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    blochPairEquiv '' unitaryGraph U = sphereGraph (unitaryRotation U) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (blochPairEquiv_mem_sphereGraph_iff U q).mpr hq
  · intro hp
    refine ⟨blochPairEquiv.symm p, ?_, blochPairEquiv.apply_symm_apply p⟩
    apply (blochPairEquiv_mem_sphereGraph_iff U _).mp
    simpa only [Equiv.apply_symm_apply] using hp

/-- Conversely every whole determinant-one graph comes from a complex
unitary graph. The determinant hypothesis has its usual SO(3) meaning. -/
theorem exists_unitaryGraph_image_eq_sphereGraph
    (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (hR : R.toLinearEquiv.toLinearMap.det = 1) :
    ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      blochPairEquiv '' unitaryGraph U = sphereGraph R := by
  obtain ⟨U, hU⟩ := exists_unitary_rotation R hR
  exact ⟨U, by rw [blochPairEquiv_image_unitaryGraph, hU]⟩

theorem blochPairEquiv_preimage_sphereGraph (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    blochPairEquiv ⁻¹' sphereGraph (unitaryRotation U) = unitaryGraph U := by
  ext p
  exact blochPairEquiv_mem_sphereGraph_iff U p

theorem blochPairEquiv_image_unitaryGraph_symm (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    blochPairEquiv '' unitaryGraph U.symm = sphereGraph (unitaryRotation U).symm := by
  rw [blochPairEquiv_image_unitaryGraph, unitaryRotation_symm]

/-- The full actual graph-family image under the specified boost. -/
theorem boostRayEquiv_image_unitaryGraph (t : ℝ)
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    ∃ V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      boostRayEquiv t '' unitaryGraph U = unitaryGraph V := by
  let R := unitaryRotation U
  obtain ⟨V, hV⟩ := exists_unitary_rotation (boostGraph t R)
    ((det_boostGraph t R).trans (det_unitaryRotation U))
  refine ⟨V, ?_⟩
  have hcomp : blochPairEquiv ∘ boostRayEquiv t = boostEquiv t ∘ blochPairEquiv := by
    funext p
    exact blochPairEquiv_boostRayEquiv t p
  have himage : blochPairEquiv '' (boostRayEquiv t '' unitaryGraph U) =
      blochPairEquiv '' unitaryGraph V := by
    calc
      blochPairEquiv '' (boostRayEquiv t '' unitaryGraph U) =
          boostEquiv t '' (blochPairEquiv '' unitaryGraph U) := by
        simp only [Set.image_image]
        exact congrArg (fun f => f '' unitaryGraph U) hcomp
      _ = sphereGraph (boostGraph t R) := by
        rw [blochPairEquiv_image_unitaryGraph, boostEquiv_image_sphereGraph]
      _ = blochPairEquiv '' unitaryGraph V := by
        rw [blochPairEquiv_image_unitaryGraph, hV]
  ext p
  constructor
  · intro hp
    have hmem : blochPairEquiv p ∈ blochPairEquiv '' unitaryGraph V := by
      rw [← himage]
      exact Set.mem_image_of_mem _ hp
    obtain ⟨q, hq, hqp⟩ := hmem
    exact blochPairEquiv.injective hqp ▸ hq
  · intro hp
    have hmem : blochPairEquiv p ∈ blochPairEquiv '' (boostRayEquiv t '' unitaryGraph U) := by
      rw [himage]
      exact Set.mem_image_of_mem _ hp
    obtain ⟨q, hq, hqp⟩ := hmem
    exact blochPairEquiv.injective hqp ▸ hq

theorem bloch_orthogonalRay (p : ℙ ℂ (Hilbert 2)) :
    bloch (orthogonalRay p) = (bloch p).antipode := by
  apply (dot_eq_neg_one_iff _ _).mp
  have h := transitionProbability_orthogonalRay p
  rw [transitionProbability_eq_bloch_dot] at h
  linarith

theorem blochPairEquiv_simultaneousOrthogonal (p : RayPair 2) :
    blochPairEquiv (simultaneousOrthogonal p) = simultaneousAntipode (blochPairEquiv p) := by
  exact Prod.ext (bloch_orthogonalRay p.1) (bloch_orthogonalRay p.2)

theorem boostRayEquiv_simultaneousOrthogonal (t : ℝ) (p : RayPair 2) :
    boostRayEquiv t (simultaneousOrthogonal p) = simultaneousOrthogonal (boostRayEquiv t p) := by
  apply blochPairEquiv.injective
  rw [blochPairEquiv_boostRayEquiv, blochPairEquiv_simultaneousOrthogonal,
    boostEquiv_antipode, blochPairEquiv_simultaneousOrthogonal,
    blochPairEquiv_boostRayEquiv]

/-- Each of the five entire closed-set forms is carried to the same family. -/
theorem hasFiveClosedForm_image_boostRayEquiv (t : ℝ) {C : Set (RayPair 2)}
    (hC : HasFiveClosedForm C) : HasFiveClosedForm (boostRayEquiv t '' C) := by
  rcases hC with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨U, rfl⟩ | rfl
  · exact Or.inl (Set.image_empty _)
  · exact Or.inr (Or.inl ⟨boostRayEquiv t p, Set.image_singleton⟩)
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    refine ⟨boostRayEquiv t p, ?_⟩
    rw [Set.image_insert_eq, Set.image_singleton, boostRayEquiv_simultaneousOrthogonal]
  · obtain ⟨V, hV⟩ := boostRayEquiv_image_unitaryGraph t U
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨V, hV⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Set.image_univ_of_surjective (boostRayEquiv t).surjective))))

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
