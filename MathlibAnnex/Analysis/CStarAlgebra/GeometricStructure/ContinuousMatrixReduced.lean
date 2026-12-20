/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixJoinWitness
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientTransition

/-!
# The reduced invariant of an arbitrary continuous projective unitary field

Whole existing `Related` components are precisely the base-point fibers of
the actual maximal-filter coordinates. Their two-point raw-meet degeneracy
is unchanged by the prescribed output action. Together with the preceding
all-subsets first-closure theorem this is the original reduced invariant.
It neither assumes nor concludes the existence of a global unitary section.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

open NonUnitalCStarRepresentation

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable (n : ℕ) [NeZero n]

theorem evaluation_coefficientFamily_eq_range (x : X) :
    coefficientMaximalBirkhoffJamesFilterFamily
      (evaluationRepresentation n x) (evaluation_isIrreducible n x) =
        Set.range (fun p : FiniteOperator.RayPair n => coefficientFilter n (x, p)) := by
  ext F
  constructor
  · intro hF
    obtain ⟨p, hp⟩ := (coefficientFilterProjectivizationEquiv
      (evaluationRepresentation n x) (evaluation_isIrreducible n x)).surjective ⟨F, hF⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  · rintro ⟨p, rfl⟩
    exact (coefficientFilterProjectivizationEquiv (evaluationRepresentation n x)
      (evaluation_isIrreducible n x) p).property

/-- The component is the whole existing component, not a newly restricted
relation on a coefficient subfamily. Dimension one is retained here. -/
theorem component_coefficientFilter_eq_fiber (p : Coordinate X n) :
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ (Algebra X n)).component
      (coefficientFilter n p) =
        Set.range (fun q : FiniteOperator.RayPair n => coefficientFilter n (p.1, q)) := by
  calc
    _ = coefficientMaximalBirkhoffJamesFilterFamily
        (evaluationRepresentation n p.1) (evaluation_isIrreducible n p.1) :=
      component_coefficientMaximalBirkhoffJamesFilter_eq_family
        (evaluationRepresentation n p.1) (evaluation_isIrreducible n p.1)
        p.2.1.unitRepresentative p.2.2.unitRepresentative
        p.2.1.norm_unitRepresentative p.2.2.norm_unitRepresentative
    _ = _ := evaluation_coefficientFamily_eq_range n p.1

theorem mem_component_coefficientFilter_iff (p q : Coordinate X n) :
    coefficientFilter n q ∈
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ (Algebra X n)).component
        (coefficientFilter n p) ↔ q.1 = p.1 := by
  rw [component_coefficientFilter_eq_fiber]
  constructor
  · rintro ⟨r, hr⟩
    exact (congrArg Prod.fst (coefficientFilter_injective n hr)).symm
  · intro h
    refine ⟨q.2, ?_⟩
    apply congrArg (coefficientFilter n)
    exact Prod.ext h.symm rfl

theorem inter_eq_singleton_zero_iff_projectiveFieldFilterEquiv
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (x : X) (p q : FiniteOperator.RayPair n) :
    ((coefficientFilter n (x, p) : Set (Algebra X n)) ∩
      (coefficientFilter n (x, q) : Set (Algebra X n)) = {0}) ↔
    ((projectiveFieldFilterEquiv n g (coefficientFilter n (x, p)) : Set (Algebra X n)) ∩
      (projectiveFieldFilterEquiv n g (coefficientFilter n (x, q)) : Set (Algebra X n)) = {0}) := by
  have hne :
      ((coefficientFilter n (x, p) : Set (Algebra X n)) ∩
        (coefficientFilter n (x, q) : Set (Algebra X n)) ≠ {0}) ↔
      ((projectiveFieldFilterEquiv n g (coefficientFilter n (x, p)) : Set (Algebra X n)) ∩
        (projectiveFieldFilterEquiv n g (coefficientFilter n (x, q)) : Set (Algebra X n)) ≠ {0}) := by
    rw [projectiveFieldFilterEquiv_coefficientFilter,
      projectiveFieldFilterEquiv_coefficientFilter]
    change _ ↔
      ((coefficientFilter n (x, p.1,
        Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g x) p.2) : Set (Algebra X n)) ∩
      (coefficientFilter n (x, q.1,
        Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g x) q.2) : Set (Algebra X n)) ≠ {0})
    erw [coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq
        (evaluationRepresentation n x) (evaluation_isIrreducible n x) p q,
      coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq
        (evaluationRepresentation n x) (evaluation_isIrreducible n x)
        (p.1, Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g x) p.2)
        (q.1, Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g x) q.2)]
    simp only [Projectivization.transitionProbability_projectiveUnitaryAction]
  simpa only [not_not] using not_congr hne

theorem preservesCoefficientPairDegeneracy_projectiveFieldFilterEquiv
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) (x : X) :
    PreservesCoefficientPairDegeneracy (B := Algebra X n)
      (evaluationRepresentation n x) (evaluation_isIrreducible n x)
      (projectiveFieldFilterEquiv n g) := by
  intro F hF G hG
  rw [evaluation_coefficientFamily_eq_range] at hF hG
  obtain ⟨p, rfl⟩ := hF
  obtain ⟨q, rfl⟩ := hG
  exact inter_eq_singleton_zero_iff_projectiveFieldFilterEquiv n g x p q

theorem pair_meetClosure_eq_univ_iff_projectiveFieldFilterEquiv
    (hn : 2 ≤ n)
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (x : X) (p q : FiniteOperator.RayPair n) :
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)
      {coefficientFilter n (x, p), coefficientFilter n (x, q)} = Set.univ) ↔
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)
      {projectiveFieldFilterEquiv n g (coefficientFilter n (x, p)),
        projectiveFieldFilterEquiv n g (coefficientFilter n (x, q))} = Set.univ) := by
  letI : Nontrivial (ℙ ℂ (FiniteOperator.Hilbert n)) :=
    nontrivial_projectivization_hilbert_of_two_le n hn
  rw [meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization
      (evaluationRepresentation n x) (evaluation_isIrreducible n x),
    meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization
      (evaluationRepresentation n x) (evaluation_isIrreducible n x),
    Set.biInter_pair, Set.biInter_pair]
  exact inter_eq_singleton_zero_iff_projectiveFieldFilterEquiv n g x p q

/-- The statement uses membership in the whole existing component, and
recovers the shared evaluation point internally. -/
theorem pair_meetClosure_eq_univ_iff_of_mem_component
    (hn : 2 ≤ n)
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n))
    (hGF : G ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace
      ℂ (Algebra X n)).component F) :
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n) {F, G} = Set.univ) ↔
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)
      {projectiveFieldFilterEquiv n g F, projectiveFieldFilterEquiv n g G} = Set.univ) := by
  obtain ⟨⟨x, p⟩, rfl⟩ := coefficientFilter_surjective (X := X) n F
  obtain ⟨⟨y, q⟩, rfl⟩ := coefficientFilter_surjective (X := X) n G
  have hxy : y = x := (mem_component_coefficientFilter_iff n (x, p) (y, q)).1 hGF
  subst y
  exact pair_meetClosure_eq_univ_iff_projectiveFieldFilterEquiv n hn g x p q

/-- The full first closure and exactly the componentwise pair information
hold for every continuous field, with the original `h_g` and its actual
inverse. This theorem does not assert the full second-closure condition. -/
theorem projective_unitary_field_preserves_reduced_invariant
    (hn : 2 ≤ n)
    (g : C(X, Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (projectiveFieldFilterEquiv n g) ∧
    (∀ F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n),
      G ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ (Algebra X n)).component F →
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n) {F, G} = Set.univ ↔
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)
          {projectiveFieldFilterEquiv n g F, projectiveFieldFilterEquiv n g G} = Set.univ)) ∧
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra X n))
      (projectiveFieldFilterEquiv n g).symm :=
  ⟨isJoinClosureEquiv_projectiveFieldFilterEquiv n hn g,
    pair_meetClosure_eq_univ_iff_of_mem_component n hn g,
    isJoinClosureEquiv_projectiveFieldFilterEquiv_symm n hn g⟩

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
