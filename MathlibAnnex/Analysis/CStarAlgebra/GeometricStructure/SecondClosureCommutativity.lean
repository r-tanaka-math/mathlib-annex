/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientTransition
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.PrimitiveSeparation
import MathlibAnnex.Analysis.CStarAlgebra.Commutative.SecondClosureClassification

/-!
# Binary unions detect noncommutativity in the raw second closure

A nonzero commutator is detected by an actual irreducible representation.
Its projectivization contains two distinct rays. Three actual coefficient
filters then witness failure of binary-union preservation. No separability,
unitality, or finite-dimensionality is assumed.

The forward binary-union law has been proved for every actual `C₀(X, ℂ)` in
`Commutative.SecondClosureClassification`. Extending that direction to every
abstract nonunital commutative C⋆ algebra requires the nonunital Gelfand model;
this module does not assume that model or claim its construction.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v

private theorem one_lt_rank_of_noncommuting_maps
    {H : Type v} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S T : H →L[ℂ] H) (hST : S * T ≠ T * S) : 1 < Module.rank ℂ H := by
  apply lt_of_not_ge
  intro hdim
  obtain ⟨x, hx⟩ := (rank_le_one_iff (K := ℂ) (V := H)).mp hdim
  obtain ⟨s, hs⟩ := hx (S x)
  obtain ⟨t, ht⟩ := hx (T x)
  apply hST
  ext y
  obtain ⟨r, rfl⟩ := hx y
  change S (T (r • x)) = T (S (r • x))
  simp only [map_smul, ← hs, ← ht, smul_smul]
  congr 1
  ring

private theorem nontrivial_projectivization_of_one_lt_rank
    {H : Type v} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (hdim : 1 < Module.rank ℂ H) : Nontrivial (ℙ ℂ H) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton (ℙ ℂ H) := hsub
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  apply (not_le_of_gt hdim)
  apply (rank_le_one_iff (K := ℂ) (V := H)).mpr
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  · exact (Projectivization.mk_eq_mk_iff' ℂ y x hy hx).1 (Subsingleton.elim _ _)

/-- A nonzero commutator supplies a genuine irreducible representation with
more than one projective ray, in the original algebra's universe. -/
theorem exists_irreducible_nontrivial_projectivization_of_not_commutative
    {A : Type u} [NonUnitalCStarAlgebra A]
    (hcomm : ∃ a b : A, a * b ≠ b * a) :
    ∃ (H : Type u) (instN : NormedAddCommGroup H),
      letI := instN
      ∃ instI : InnerProductSpace ℂ H,
        letI := instI
        ∃ instC : CompleteSpace H,
          letI := instC
          ∃ pi : NonUnitalCStarRepresentation A H,
            pi.IsIrreducible ∧ 1 < Module.rank ℂ H ∧ Nontrivial (ℙ ℂ H) := by
  obtain ⟨a, b, hab⟩ := hcomm
  have hbot : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := by
    change IsClosed ({0} : Set A)
    exact isClosed_singleton
  have hab0 : a * b - b * a ∉ (⊥ : TwoSidedIdeal A) := by
    simpa only [TwoSidedIdeal.mem_bot, sub_eq_zero] using hab
  obtain ⟨H, instN, h⟩ := exists_isIrreducible_annihilating_ideal_of_not_mem
    (⊥ : TwoSidedIdeal A) hbot (a * b - b * a) hab0
  letI : NormedAddCommGroup H := instN
  obtain ⟨instI, h⟩ := h
  letI : InnerProductSpace ℂ H := instI
  obtain ⟨instC, pi, hpi, hdetect, -⟩ := h
  letI : CompleteSpace H := instC
  have hmaps : pi a * pi b ≠ pi b * pi a := by
    intro heq
    apply hdetect
    simp only [map_sub, map_mul, heq, sub_self]
  have hdim := one_lt_rank_of_noncommuting_maps (pi a) (pi b) hmaps
  letI : Nontrivial H := pi.nontrivial_of_isNonzero hpi.1
  exact ⟨H, instN, instI, instC, pi, hpi, hdim,
    nontrivial_projectivization_of_one_lt_rank hdim⟩

end MathlibAnnex.Analysis.CStarAlgebra

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A same-input/different-output pair has raw second closure equal to the
whole carrier, while a third coefficient filter lies outside the pair. -/
theorem exists_pair_meetClosure_top_with_third
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    [Nontrivial (ℙ ℂ H)] :
    ∃ P Q R : NormedSpace.MaximalBirkhoffJamesFilter ℂ A,
      R ≠ P ∧ R ≠ Q ∧
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A {P, Q} = univ := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (ℙ ℂ H)
  let e := coefficientFilterProjectivizationEquiv pi hpi
  let P : NormedSpace.MaximalBirkhoffJamesFilter ℂ A := (e (p, p)).val
  let Q : NormedSpace.MaximalBirkhoffJamesFilter ℂ A := (e (p, q)).val
  let R : NormedSpace.MaximalBirkhoffJamesFilter ℂ A := (e (q, p)).val
  have hRP : R ≠ P := by
    intro h
    have heq : e (q, p) = e (p, p) := Subtype.ext h
    exact hpq (congrArg Prod.fst (e.injective heq)).symm
  have hRQ : R ≠ Q := by
    intro h
    have heq : e (q, p) = e (p, q) := Subtype.ext h
    exact hpq (congrArg Prod.fst (e.injective heq)).symm
  have hPQ : (P : Set A) ∩ (Q : Set A) = {0} := by
    by_contra hne
    have ht := (coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq
      pi hpi (p, p) (p, q)).1 hne
    rw [Projectivization.transitionProbability_self] at ht
    exact hpq ((Projectivization.transitionProbability_eq_one_iff p q).1 ht.symm)
  refine ⟨P, Q, R, hRP, hRQ, ?_⟩
  apply Set.eq_univ_of_forall
  intro V
  apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure ℂ A).2
  intro a ha
  have haP : a ∈ P := mem_iInter.mp (mem_iInter.mp ha P) (by simp)
  have haQ : a ∈ Q := mem_iInter.mp (mem_iInter.mp ha Q) (by simp)
  have ha0 : a = 0 := by
    have : a ∈ (P : Set A) ∩ (Q : Set A) := ⟨haP, haQ⟩
    simpa only [hPQ, mem_singleton_iff] using this
  rw [ha0]
  exact V.zero_mem

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v
open scoped ZeroAtInfty

/-- Binary unions fail on the actual MF carrier of every noncommutative,
possibly nonunital complex C⋆ algebra. -/
theorem exists_meetClosure_union_ne_of_not_commutative
    {A : Type u} [NonUnitalCStarAlgebra A]
    (hcomm : ∃ a b : A, a * b ≠ b * a) :
    ∃ E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A),
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A (E ∪ F) ≠
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A E ∪
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A F := by
  obtain ⟨a, b, hab⟩ := hcomm
  letI : Nontrivial A := ⟨⟨a * b, b * a, hab⟩⟩
  obtain ⟨H, instN, h⟩ :=
    exists_irreducible_nontrivial_projectivization_of_not_commutative ⟨a, b, hab⟩
  letI : NormedAddCommGroup H := instN
  obtain ⟨instI, h⟩ := h
  letI : InnerProductSpace ℂ H := instI
  obtain ⟨instC, pi, hpi, -, hproj⟩ := h
  letI : CompleteSpace H := instC
  letI : Nontrivial (ℙ ℂ H) := hproj
  obtain ⟨P, Q, R, hRP, hRQ, htop⟩ :=
    NonUnitalCStarRepresentation.exists_pair_meetClosure_top_with_third pi hpi
  refine ⟨{P}, {Q}, ?_⟩
  intro heq
  have hpair : ({P} : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) ∪ {Q} =
      {P, Q} := by ext W; simp [or_comm]
  rw [hpair, htop, NormedSpace.MaximalBirkhoffJamesFilter.meetClosure_singleton,
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure_singleton] at heq
  have hR : R ∈ ({P} : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) ∪ {Q} := by
    rw [← heq]
    trivial
  simpa only [mem_union, mem_singleton_iff, hRP, hRQ, or_self] using hR

/-- The binary-union identity forces commutativity; there are no additional
unitality or nontriviality assumptions in the public type. -/
theorem mul_comm_of_meetClosure_union
    {A : Type u} [NonUnitalCStarAlgebra A]
    (hunion : ∀ E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A),
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A (E ∪ F) =
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A E ∪
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A F) :
    ∀ a b : A, a * b = b * a := by
  intro a b
  by_contra hab
  obtain ⟨E, F, hEF⟩ := exists_meetClosure_union_ne_of_not_commutative ⟨a, b, hab⟩
  exact hEF (hunion E F)

/-- Binary-union preservation is transported by the same raw second-closure
equivalence, with no topology or algebraic regularity imposed on that map. -/
theorem meetClosure_union_of_equiv
    {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ∀ S, h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B (h '' S))
    (hunion : ∀ E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ B),
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B (E ∪ F) =
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B E ∪
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B F) :
    ∀ E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A),
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A (E ∪ F) =
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A E ∪
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A F := by
  intro E F
  apply h.injective.image_injective
  rw [hmeet, image_union, hunion, image_union, hmeet, hmeet]

/-- Comparison with an actual `C₀` algebra forces an arbitrary source algebra
to be commutative. The further abstract nonunital Gelfand model is not assumed. -/
theorem mul_comm_of_secondClosureEquiv_czero
    {A : Type u} [NonUnitalCStarAlgebra A]
    {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Nonempty X]
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ))
    (hmeet : ∀ S, h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) (h '' S)) :
    ∀ a b : A, a * b = b * a :=
  mul_comm_of_meetClosure_union
    (meetClosure_union_of_equiv h hmeet CZero.maximalFilter_meetClosure_union)

end MathlibAnnex.Analysis.CStarAlgebra
