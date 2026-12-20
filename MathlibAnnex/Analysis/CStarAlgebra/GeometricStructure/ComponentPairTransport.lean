/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ClosureLiftingTransport
import MathlibAnnex.Topology.ClosureSpace.Components

/-!
# The reduced component relation under actual star-algebra models

Only the top/non-top value on pairs inside a nontrivial component is tested.
The component is the existing first-closure component. Empty-set preservation
for the second closure is never used, and singleton components impose no test.
-/

set_option autoImplicit false
noncomputable section
open Set

universe u v w z

namespace NormedSpace.MaximalBirkhoffJamesFilter

variable {A : Type u} {B : Type v}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [Nontrivial A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [Nontrivial B]

/-- The original reduced two-point test on nontrivial first components. -/
def PreservesComponentPairTop
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B) : Prop :=
  ∀ U, ((joinClosureSpace ℂ A).component U).Nontrivial →
    ∀ V ∈ (joinClosureSpace ℂ A).component U,
      (meetClosure ℂ A {U, V} = Set.univ ↔ meetClosure ℂ B {h U, h V} = Set.univ)

/-- The literal zero-intersection version of the paper's reduced relation. -/
def PreservesComponentPairDegeneracy
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B) : Prop :=
  ∀ U, ((joinClosureSpace ℂ A).component U).Nontrivial →
    ∀ V ∈ (joinClosureSpace ℂ A).component U,
      ((U : Set A) ∩ (V : Set A) = {0} ↔ (h U : Set B) ∩ (h V : Set B) = {0})

/-- An all-subsets meet equivalence preserves the pair-top test. The converse
for finite-dimensional C*-algebras is proved after actual local extraction. -/
theorem meetClosure_pair_eq_univ_iff_of_isClosureEquiv
    (e : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (he : ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) e)
    (U V : MaximalBirkhoffJamesFilter ℂ A) :
    meetClosure ℂ A {U, V} = Set.univ ↔ meetClosure ℂ B {e U, e V} = Set.univ := by
  have hu : e '' (Set.univ : Set (MaximalBirkhoffJamesFilter ℂ A)) = Set.univ := by
    ext W
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact e.surjective W
  have hpair := he {U, V}
  rw [Set.image_pair] at hpair
  constructor
  · intro hz
    rw [← hpair, hz, hu]
  · intro hz
    apply e.injective.image_injective
    rw [hpair, hz, hu]

theorem PreservesClosures.preservesComponentPairTop
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    (hh : PreservesClosures h) : PreservesComponentPairTop h := by
  intro U _ V _
  exact meetClosure_pair_eq_univ_iff_of_isClosureEquiv h hh.2 U V

end NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [NonUnitalCStarAlgebra A] [Nontrivial A]
  [NonUnitalCStarAlgebra B] [Nontrivial B]
  [NonUnitalCStarAlgebra C] [Nontrivial C]
  [NonUnitalCStarAlgebra D] [Nontrivial D]

theorem image_component_maximalFilterEquivOfStarAlgEquiv
    (e : A ≃⋆ₐ[ℂ] C) (U : MaximalBirkhoffJamesFilter ℂ A) :
    maximalFilterEquivOfStarAlgEquiv e '' (joinClosureSpace ℂ A).component U =
      (joinClosureSpace ℂ C).component (maximalFilterEquivOfStarAlgEquiv e U) := by
  let E : ClosureSpace.Homeomorph (joinClosureSpace ℂ A) (joinClosureSpace ℂ C) :=
    ClosureSpace.Homeomorph.ofImageClosure _ _ (maximalFilterEquivOfStarAlgEquiv e)
      (preservesClosures_maximalFilterEquivOfStarAlgEquiv e).1
  exact E.toFiniteHomeomorph.image_component U

/-- The original reduced relation transports to the same model-conjugated h.
All target and source component memberships are derived from literal images. -/
theorem preservesComponentPairTop_maximalFilterEquivConjugate
    (eA : A ≃⋆ₐ[ℂ] C) (eB : B ≃⋆ₐ[ℂ] D)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hp : PreservesComponentPairTop h) :
    PreservesComponentPairTop (maximalFilterEquivConjugate eA eB h) := by
  let EA := maximalFilterEquivOfStarAlgEquiv eA
  let EB := maximalFilterEquivOfStarAlgEquiv eB
  intro U hU V hV
  have hc := image_component_maximalFilterEquivOfStarAlgEquiv eA (EA.symm U)
  change EA '' (joinClosureSpace ℂ A).component (EA.symm U) =
    (joinClosureSpace ℂ C).component (EA (EA.symm U)) at hc
  rw [EA.apply_symm_apply] at hc
  have hsource : ((joinClosureSpace ℂ A).component (EA.symm U)).Nontrivial := by
    apply Set.nontrivial_of_image EA
    rw [hc]
    exact hU
  have hVsource : EA.symm V ∈ (joinClosureSpace ℂ A).component (EA.symm U) := by
    have hvimage : V ∈ EA '' (joinClosureSpace ℂ A).component (EA.symm U) := by
      rw [hc]
      exact hV
    obtain ⟨W, hW, hWV⟩ := hvimage
    have hw : W = EA.symm V := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact hWV
    simpa only [hw] using hW
  have hleft := meetClosure_pair_eq_univ_iff_of_isClosureEquiv EA.symm
    (preservesClosures_maximalFilterEquivOfStarAlgEquiv eA).2.symm U V
  have hmiddle := hp (EA.symm U) hsource (EA.symm V) hVsource
  have hright := meetClosure_pair_eq_univ_iff_of_isClosureEquiv EB
    (preservesClosures_maximalFilterEquivOfStarAlgEquiv eB).2
    (h (EA.symm U)) (h (EA.symm V))
  exact hleft.trans (hmiddle.trans hright)

/-- Literal filter carriers and their zero intersections are transported by
the same algebra isomorphism. -/
theorem filter_inter_eq_zero_iff_starAlgEquiv
    (e : A ≃⋆ₐ[ℂ] C) (U V : MaximalBirkhoffJamesFilter ℂ A) :
    (U : Set A) ∩ V = {0} ↔
      (maximalFilterEquivOfStarAlgEquiv e U : Set C) ∩
        maximalFilterEquivOfStarAlgEquiv e V = {0} := by
  change (U : Set A) ∩ V = {0} ↔ (e '' (U : Set A)) ∩ (e '' (V : Set A)) = {0}
  have hz : e '' ({0} : Set A) = ({0} : Set C) := by simp
  have hinj : Function.Injective e := e.injective
  constructor
  · intro heq
    rw [← Set.image_inter hinj, heq, hz]
  · intro heq
    apply hinj.image_injective
    rw [Set.image_inter hinj, heq, hz]

/-- The zero-intersection formulation transports without converting raw
empty-set behavior into an empty closure-space law. -/
theorem preservesComponentPairDegeneracy_maximalFilterEquivConjugate
    (eA : A ≃⋆ₐ[ℂ] C) (eB : B ≃⋆ₐ[ℂ] D)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hp : PreservesComponentPairDegeneracy h) :
    PreservesComponentPairDegeneracy (maximalFilterEquivConjugate eA eB h) := by
  let EA := maximalFilterEquivOfStarAlgEquiv eA
  let EB := maximalFilterEquivOfStarAlgEquiv eB
  intro U hU V hV
  have hc := image_component_maximalFilterEquivOfStarAlgEquiv eA (EA.symm U)
  change EA '' (joinClosureSpace ℂ A).component (EA.symm U) =
    (joinClosureSpace ℂ C).component (EA (EA.symm U)) at hc
  rw [EA.apply_symm_apply] at hc
  have hsource : ((joinClosureSpace ℂ A).component (EA.symm U)).Nontrivial := by
    apply Set.nontrivial_of_image EA
    rw [hc]
    exact hU
  have hVsource : EA.symm V ∈ (joinClosureSpace ℂ A).component (EA.symm U) := by
    have hvimage : V ∈ EA '' (joinClosureSpace ℂ A).component (EA.symm U) := by
      rw [hc]
      exact hV
    obtain ⟨W, hW, hWV⟩ := hvimage
    have hw : W = EA.symm V := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact hWV
    simpa only [hw] using hW
  have hleft := (filter_inter_eq_zero_iff_starAlgEquiv eA (EA.symm U) (EA.symm V)).symm
  change ((EA (EA.symm U) : Set C) ∩ EA (EA.symm V) = {0} ↔
    (EA.symm U : Set A) ∩ EA.symm V = {0}) at hleft
  rw [EA.apply_symm_apply, EA.apply_symm_apply] at hleft
  have hmiddle := hp (EA.symm U) hsource (EA.symm V) hVsource
  have hright := filter_inter_eq_zero_iff_starAlgEquiv eB
    (h (EA.symm U)) (h (EA.symm V))
  exact hleft.trans (hmiddle.trans hright)

end MathlibAnnex.Analysis.CStarAlgebra
