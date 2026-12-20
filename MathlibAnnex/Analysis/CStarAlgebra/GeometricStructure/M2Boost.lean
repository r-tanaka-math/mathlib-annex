/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2FilterClosures
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoostGraphs
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoostWitness
import MathlibAnnex.Topology.ClosureSpace.OperatorEquiv

/-!
# The actual maximal-filter boost and its first-closure obstruction

Whole finite-operator maximal-filter coordinates turn the explicit sphere
boost into an equivalence of the actual maximal-filter carrier. The same
negative-parameter map is its inverse. A nonzero boost fails the first raw
closure, since it sends a same-ruling pair to a pair differing in both rays.

Preservation of the second raw closure is deliberately not asserted here:
it additionally needs the actual Bloch/unitary/rotation correspondence.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
open NonUnitalCStarRepresentation
open Projectivization.BlochSphere

def blochPairEquiv : RayPair 2 ≃ (Projectivization.BlochSphere × Projectivization.BlochSphere) :=
  Projectivization.blochEquiv.prodCongr Projectivization.blochEquiv

theorem sharesCoordinate_blochPairEquiv_iff (p q : RayPair 2) :
    Prod.SharesCoordinate (blochPairEquiv p) (blochPairEquiv q) ↔
      Prod.SharesCoordinate p q := by
  change (Projectivization.blochEquiv p.1 = Projectivization.blochEquiv q.1 ∨
      Projectivization.blochEquiv p.2 = Projectivization.blochEquiv q.2) ↔
    (p.1 = q.1 ∨ p.2 = q.2)
  exact or_congr Projectivization.blochEquiv.injective.eq_iff
    Projectivization.blochEquiv.injective.eq_iff

def boostRayEquiv (t : ℝ) : RayPair 2 ≃ RayPair 2 :=
  blochPairEquiv.trans ((boostEquiv t).trans blochPairEquiv.symm)

theorem blochPairEquiv_boostRayEquiv (t : ℝ) (p : RayPair 2) :
    blochPairEquiv (boostRayEquiv t p) = boostEquiv t (blochPairEquiv p) := by
  simp only [boostRayEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem boostRayEquiv_add (t u : ℝ) (p : RayPair 2) :
    boostRayEquiv t (boostRayEquiv u p) = boostRayEquiv (t + u) p := by
  apply blochPairEquiv.injective
  rw [blochPairEquiv_boostRayEquiv, blochPairEquiv_boostRayEquiv,
    blochPairEquiv_boostRayEquiv, boostEquiv_add]

theorem boostRayEquiv_symm_apply (t : ℝ) (p : RayPair 2) :
    (boostRayEquiv t).symm p = boostRayEquiv (-t) p := by
  apply (boostRayEquiv t).injective
  rw [Equiv.apply_symm_apply, boostRayEquiv_add, add_neg_cancel]
  apply blochPairEquiv.injective
  rw [blochPairEquiv_boostRayEquiv, boostEquiv_zero]

/-- The boost on the whole actual maximal-filter carrier of `M₂`. -/
def boostFilterEquiv (t : ℝ) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) :=
  coordinateFilterMap 2 (boostRayEquiv t)

@[simp]
theorem boostFilterEquiv_apply (t : ℝ) (p : RayPair 2) :
    boostFilterEquiv t (coordinateEquiv 2 p) = coordinateEquiv 2 (boostRayEquiv t p) :=
  coordinateFilterMap_apply 2 _ p

theorem boostFilterEquiv_add (t u : ℝ)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    boostFilterEquiv t (boostFilterEquiv u U) = boostFilterEquiv (t + u) U := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
  rw [boostFilterEquiv_apply, boostFilterEquiv_apply, boostFilterEquiv_apply,
    boostRayEquiv_add]

theorem boostFilterEquiv_symm_apply (t : ℝ)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    (boostFilterEquiv t).symm U = boostFilterEquiv (-t) U := by
  apply (boostFilterEquiv t).injective
  rw [Equiv.apply_symm_apply, boostFilterEquiv_add, add_neg_cancel]
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
  rw [boostFilterEquiv_apply]
  apply congrArg (coordinateEquiv 2)
  apply blochPairEquiv.injective
  rw [blochPairEquiv_boostRayEquiv, boostEquiv_zero]

theorem linked_coordinateEquiv_iff (p q : RayPair 2) :
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ (Algebra 2)).Linked
      (coordinateEquiv 2 p) (coordinateEquiv 2 q) ↔ Prod.SharesCoordinate p q := by
  have h := linked_coefficientFilterProjectivizationEquiv_iff
    (identityRepresentation 2) (identity_isIrreducible 2) p q
  rw [linked_coefficientFilterClosureSpace_iff] at h
  exact h

theorem sharesCoordinate_iff_of_preserves_joinClosure
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
      (coordinateFilterMap 2 h)) (p q : RayPair 2) :
    Prod.SharesCoordinate (h p) (h q) ↔ Prod.SharesCoordinate p q := by
  let c := NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ (Algebra 2)
  let e : ClosureSpace.Homeomorph c c :=
    ClosureSpace.Homeomorph.ofIsClosureEquiv c c (coordinateFilterMap 2 h) hh
  have he := e.toFiniteHomeomorph.linked_iff (coordinateEquiv 2 p) (coordinateEquiv 2 q)
  change c.Linked (coordinateFilterMap 2 h (coordinateEquiv 2 p))
      (coordinateFilterMap 2 h (coordinateEquiv 2 q)) ↔
    c.Linked (coordinateEquiv 2 p) (coordinateEquiv 2 q) at he
  rw [coordinateFilterMap_apply, coordinateFilterMap_apply,
    linked_coordinateEquiv_iff, linked_coordinateEquiv_iff] at he
  exact he

/-- A nonzero parameter fails the first closure on the actual whole carrier. -/
theorem not_isClosureEquiv_joinClosure_boostFilterEquiv {t : ℝ} (ht : t ≠ 0) :
    ¬ ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
      (boostFilterEquiv t) := by
  intro hh
  let p := blochPairEquiv.symm boostWitnessP
  let q := blochPairEquiv.symm boostWitnessQ
  have hpq : Prod.SharesCoordinate p q := Or.inl rfl
  have himage := (sharesCoordinate_iff_of_preserves_joinClosure
    (boostRayEquiv t) hh p q).mpr hpq
  have hbloch := (sharesCoordinate_blochPairEquiv_iff _ _).mpr himage
  rw [blochPairEquiv_boostRayEquiv, blochPairEquiv_boostRayEquiv] at hbloch
  change Prod.SharesCoordinate
    (boostEquiv t (blochPairEquiv (blochPairEquiv.symm boostWitnessP)))
    (boostEquiv t (blochPairEquiv (blochPairEquiv.symm boostWitnessQ))) at hbloch
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hbloch
  rcases hbloch with hfirst | hsecond
  · exact (boostWitness_images_ne_both_coordinates ht).1 hfirst
  · exact (boostWitness_images_ne_both_coordinates ht).2 hsecond

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
