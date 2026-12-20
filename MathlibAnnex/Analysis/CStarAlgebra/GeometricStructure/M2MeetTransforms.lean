/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2WeightedIndependence
import MathlibAnnex.Topology.ClosureSpace.Transforms

/-!
# The actual G- and P-transforms of the M₂ second closure are one-point spaces

Two same-input or same-output coordinate points are linked through equality
or an actual nonclosed pair. Any two actual maximal filters are therefore
related by a chain with at most two steps. The results below use the existing
`ClosureSpace.GPoint` quotient and `ClosureSpace.PPoint` component-closure
subtype, including their actual inverse equivalences with `PUnit`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

theorem meetClosure_empty :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2) ∅ = ∅ := by
  simpa only [coordinateMeetClosure_empty, Set.image_empty] using
    (image_coordinateMeetClosure 2 ∅).symm

def actualMeetSpace : ClosureSpace
    (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :=
  NormedSpace.MaximalBirkhoffJamesFilter.meetClosureSpace ℂ (Algebra 2) meetClosure_empty

theorem meetClosure_pair_same_input (x y z : ℙ ℂ (Hilbert 2)) (hyz : y ≠ z) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
      {coordinateEquiv 2 (x, y), coordinateEquiv 2 (x, z)} = Set.univ := by
  letI : Nontrivial (ℙ ℂ (Hilbert 2)) :=
    ⟨⟨standardRay 0, standardRay 1, standardRay_zero_ne_one⟩⟩
  by_contra hne
  have htp := (meetClosure_pair_ne_univ_iff_transitionProbability_eq
    (identityRepresentation 2) (identity_isIrreducible 2) (x, y) (x, z)).mp hne
  change Projectivization.transitionProbability x x = Projectivization.transitionProbability y z at htp
  rw [Projectivization.transitionProbability_self] at htp
  exact hyz ((Projectivization.transitionProbability_eq_one_iff y z).mp htp.symm)

theorem meetClosure_pair_same_output (x y z : ℙ ℂ (Hilbert 2)) (hxy : x ≠ y) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
      {coordinateEquiv 2 (x, z), coordinateEquiv 2 (y, z)} = Set.univ := by
  letI : Nontrivial (ℙ ℂ (Hilbert 2)) :=
    ⟨⟨standardRay 0, standardRay 1, standardRay_zero_ne_one⟩⟩
  by_contra hne
  have htp := (meetClosure_pair_ne_univ_iff_transitionProbability_eq
    (identityRepresentation 2) (identity_isIrreducible 2) (x, z) (y, z)).mp hne
  change Projectivization.transitionProbability x y = Projectivization.transitionProbability z z at htp
  rw [Projectivization.transitionProbability_self] at htp
  exact hxy ((Projectivization.transitionProbability_eq_one_iff x y).mp htp)

theorem actualMeetSpace_linked_same_input (x y z : ℙ ℂ (Hilbert 2)) :
    actualMeetSpace.Linked (coordinateEquiv 2 (x, y)) (coordinateEquiv 2 (x, z)) := by
  by_cases hyz : y = z
  · exact Or.inl (by rw [hyz])
  · right
    intro hclosed
    have he := (actualMeetSpace.isClosed_iff _).mp hclosed
    change NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
      {coordinateEquiv 2 (x, y), coordinateEquiv 2 (x, z)} = _ at he
    rw [meetClosure_pair_same_input x y z hyz] at he
    have hr : coordinateEquiv 2 (orthogonalRay x, y) ∈
        ({coordinateEquiv 2 (x, y), coordinateEquiv 2 (x, z)} :
          Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) := by
      rw [← he]
      trivial
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with hr | hr <;>
      exact orthogonalRay_ne_self x (congrArg Prod.fst ((coordinateEquiv 2).injective hr))

theorem actualMeetSpace_linked_same_output (x y z : ℙ ℂ (Hilbert 2)) :
    actualMeetSpace.Linked (coordinateEquiv 2 (x, z)) (coordinateEquiv 2 (y, z)) := by
  by_cases hxy : x = y
  · exact Or.inl (by rw [hxy])
  · right
    intro hclosed
    have he := (actualMeetSpace.isClosed_iff _).mp hclosed
    change NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
      {coordinateEquiv 2 (x, z), coordinateEquiv 2 (y, z)} = _ at he
    rw [meetClosure_pair_same_output x y z hxy] at he
    have hr : coordinateEquiv 2 (x, orthogonalRay z) ∈
        ({coordinateEquiv 2 (x, z), coordinateEquiv 2 (y, z)} :
          Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) := by
      rw [← he]
      trivial
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with hr | hr <;>
      exact orthogonalRay_ne_self z (congrArg Prod.snd ((coordinateEquiv 2).injective hr))

/-- The actual middle point is `(first input, second output)`. -/
theorem actualMeetSpace_two_step_chain
    (U V : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    ∃ W, actualMeetSpace.Linked U W ∧ actualMeetSpace.Linked W V := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
  obtain ⟨q, rfl⟩ := (coordinateEquiv 2).surjective V
  exact ⟨coordinateEquiv 2 (p.1, q.2),
    actualMeetSpace_linked_same_input p.1 p.2 q.2,
    actualMeetSpace_linked_same_output p.1 q.1 q.2⟩

theorem actualMeetSpace_related
    (U V : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    actualMeetSpace.Related U V := by
  obtain ⟨W, hUW, hWV⟩ := actualMeetSpace_two_step_chain U V
  exact actualMeetSpace.related_trans (actualMeetSpace.related_of_linked hUW)
    (actualMeetSpace.related_of_linked hWV)

theorem actualMeetSpace_component_eq_univ
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    actualMeetSpace.component U = Set.univ :=
  Set.eq_univ_of_forall (actualMeetSpace_related U)

theorem actualMeetSpace_componentClosure_eq_univ
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    actualMeetSpace.componentClosure U = Set.univ := by
  rw [ClosureSpace.componentClosure, actualMeetSpace_component_eq_univ]
  exact Set.Subset.antisymm (Set.subset_univ _) (actualMeetSpace.subset_closure _)

def actualMeetGPointUnique : Unique actualMeetSpace.GPoint where
  default := actualMeetSpace.toGPoint axisFilterZero
  uniq q := Quotient.inductionOn q (fun U => Quotient.sound (actualMeetSpace_related U axisFilterZero))

def actualMeetPPointUnique : Unique actualMeetSpace.PPoint where
  default := actualMeetSpace.toPPoint axisFilterZero
  uniq q := by
    obtain ⟨U, hU⟩ := q.property
    apply Subtype.ext
    change q.val = actualMeetSpace.componentClosure axisFilterZero
    rw [← hU, actualMeetSpace_componentClosure_eq_univ, actualMeetSpace_componentClosure_eq_univ]

/-- A genuine equivalence on the existing component quotient. -/
def actualMeetGPointEquivPUnit : actualMeetSpace.GPoint ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := actualMeetGPointUnique.default
  left_inv q := (actualMeetGPointUnique.uniq q).symm
  right_inv q := by cases q; rfl

/-- A genuine equivalence on the existing component-closure carrier. -/
def actualMeetPPointEquivPUnit : actualMeetSpace.PPoint ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := actualMeetPPointUnique.default
  left_inv q := (actualMeetPPointUnique.uniq q).symm
  right_inv q := by cases q; rfl

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
