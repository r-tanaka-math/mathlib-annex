/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Commutative.NonUnitalGelfand
import MathlibAnnex.Analysis.CStarAlgebra.Commutative.SecondClosureClassification
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.SecondClosureCommutativity

/-!
# The raw second closure for general commutative C⋆-algebras

The nonunital Gelfand model closes the commutative direction of binary-union
preservation and transports the actual `C₀` classification to arbitrary
nonzero nonunital C⋆-algebras. The star equivalence constructed below realizes
the prescribed `h` and its actual inverse on literal maximal-filter sets.
The zero algebra is allowed in the binary-union characterization; it is not
inserted into the nonzero object classification.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ZeroAtInfty IsMulCommutative

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v

theorem meetClosure_eq_univ_of_subsingleton
    {A : Type u} [NonUnitalCStarAlgebra A] [Subsingleton A]
    (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A S = univ := by
  apply Set.eq_univ_of_forall
  intro U
  apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure ℂ A).2
  intro a _
  rw [Subsingleton.elim a 0]
  exact U.zero_mem

/-- Every commutative nonunital C⋆-algebra satisfies the raw binary-union law.
The zero algebra and the one-dimensional raw-empty exception are included. -/
theorem meetClosure_union_of_mul_comm
    {A : Type u} [NonUnitalCStarAlgebra A]
    (hcomm : ∀ a b : A, a * b = b * a)
    (E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A (E ∪ F) =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A E ∪
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A F := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · letI : Subsingleton A := hA
    simp only [meetClosure_eq_univ_of_subsingleton, union_self]
  · letI : Nontrivial A := hA
    letI : IsMulCommutative A := ⟨⟨hcomm⟩⟩
    exact meetClosure_union_of_equiv
      (maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform A))
      (image_meetClosure_maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform A))
      CZero.maximalFilter_meetClosure_union E F

/-- Commutativity is detected by binary unions of the actual raw second
closure. No unitality, separability, dimension, order, or nonzero hypothesis. -/
theorem meetClosure_union_iff_mul_comm
    {A : Type u} [NonUnitalCStarAlgebra A] :
    (∀ E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A),
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A (E ∪ F) =
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A E ∪
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A F) ↔
      ∀ a b : A, a * b = b * a :=
  ⟨mul_comm_of_meetClosure_union, fun h => meetClosure_union_of_mul_comm h⟩

/-- A raw-second-closure equivalence with any commutative algebra forces
commutativity of the source. This direction also includes the zero algebra. -/
theorem mul_comm_of_secondClosureEquiv_of_mul_comm
    {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h)
    (hcomm : ∀ a b : B, a * b = b * a) :
    ∀ a b : A, a * b = b * a :=
  mul_comm_of_meetClosure_union
    (meetClosure_union_of_equiv h hmeet (meetClosure_union_of_mul_comm hcomm))

section SameMap

variable {A : Type u} {B : Type v}
  [NonUnitalCommCStarAlgebra A] [NonUnitalCommCStarAlgebra B]
  [Nontrivial A] [Nontrivial B]

/-- Conjugation of the given whole-filter map by the two fixed Gelfand models. -/
def gelfandMaximalFilterEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(NonUnitalGelfandSpace A, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(NonUnitalGelfandSpace B, ℂ) :=
  (maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform A)).symm.trans
    (h.trans (maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform B)))

@[simp] theorem gelfandMaximalFilterEquiv_apply
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :
    gelfandMaximalFilterEquiv h
        (maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform A) U) =
      maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform B) (h U) := by
  simp [gelfandMaximalFilterEquiv]

theorem gelfandMaximalFilterEquiv_symm
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B) :
    (gelfandMaximalFilterEquiv h).symm = gelfandMaximalFilterEquiv h.symm := by
  ext V
  rfl

theorem isClosureEquiv_gelfandMaximalFilterEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(NonUnitalGelfandSpace A, ℂ))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(NonUnitalGelfandSpace B, ℂ))
      (gelfandMaximalFilterEquiv h) :=
  (preservesClosures_maximalFilterEquivOfStarAlgEquiv
    (nonUnitalGelfandStarTransform A)).2.symm.trans
      (hmeet.trans (preservesClosures_maximalFilterEquivOfStarAlgEquiv
        (nonUnitalGelfandStarTransform B)).2)

/-- The star equivalence implementing the same prescribed second-closure map. -/
def nonUnitalStarAlgEquivOfSecondClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h) : A ≃⋆ₐ[ℂ] B :=
  ((nonUnitalGelfandStarTransform A).trans
    (CZero.starAlgEquivOfSecondClosure (gelfandMaximalFilterEquiv h)
      (isClosureEquiv_gelfandMaximalFilterEquiv h hmeet))).trans
    (nonUnitalGelfandStarTransform B).symm

theorem isFilterLifting_nonUnitalStarAlgEquivOfSecondClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h) :
    NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h
      (nonUnitalStarAlgEquivOfSecondClosure h hmeet).toEquiv := by
  let f := maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform A)
  let g := maximalFilterEquivOfStarAlgEquiv (nonUnitalGelfandStarTransform B)
  have hf : NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting f
      (nonUnitalGelfandStarTransform A).toEquiv := fun _ => rfl
  have hg : NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting g
      (nonUnitalGelfandStarTransform B).toEquiv := fun _ => rfl
  have hm := CZero.image_filter_starAlgEquivOfSecondClosure
    (gelfandMaximalFilterEquiv h) (isClosureEquiv_gelfandMaximalFilterEquiv h hmeet)
  have hm' : NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
      (gelfandMaximalFilterEquiv h)
      (CZero.starAlgEquivOfSecondClosure (gelfandMaximalFilterEquiv h)
        (isClosureEquiv_gelfandMaximalFilterEquiv h hmeet)).toEquiv := hm
  have hcomp := (hf.trans hm').trans hg.symm
  have heq : (f.trans (gelfandMaximalFilterEquiv h)).trans g.symm = h := by
    ext U
    simp [f, g, gelfandMaximalFilterEquiv]
  rw [heq] at hcomp
  exact hcomp

theorem isBirkhoffJamesLifting_nonUnitalStarAlgEquivOfSecondClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h) :
    NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting h
      (nonUnitalStarAlgEquivOfSecondClosure h hmeet).toEquiv := by
  let S := nonUnitalStarAlgEquivOfSecondClosure h hmeet
  have hBJ := birkhoffJamesOrthogonal_starAlgEquiv_iff S
  exact ⟨(NormedSpace.MaximalBirkhoffJamesFilter.isFilterLifting_iff_isKernelLifting
    h S.toEquiv hBJ).1 (isFilterLifting_nonUnitalStarAlgEquivOfSecondClosure h hmeet), hBJ⟩

theorem image_filter_nonUnitalStarAlgEquivOfSecondClosure_symm
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h)
    (V : NormedSpace.MaximalBirkhoffJamesFilter ℂ B) :
    (nonUnitalStarAlgEquivOfSecondClosure h hmeet).symm '' (V : Set B) =
      (h.symm V : Set A) :=
  (isFilterLifting_nonUnitalStarAlgEquivOfSecondClosure h hmeet).symm V

theorem isBirkhoffJamesLifting_nonUnitalStarAlgEquivOfSecondClosure_symm
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h) :
    NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting h.symm
      (nonUnitalStarAlgEquivOfSecondClosure h hmeet).symm.toEquiv :=
  (isBirkhoffJamesLifting_nonUnitalStarAlgEquivOfSecondClosure h hmeet).symm

end SameMap

/-- Recognition among all nonzero C⋆-algebras, with no unitality or
separability restriction and with the prescribed map and its inverse. -/
theorem exists_starAlgEquiv_isFilterLifting_of_secondClosureEquiv_of_mul_comm
    {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [Nontrivial A] [Nontrivial B]
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hmeet : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h)
    (hcomm : ∀ a b : B, a * b = b * a) :
    ∃ S : A ≃⋆ₐ[ℂ] B,
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h S.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting h S.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h.symm S.symm.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting h.symm S.symm.toEquiv := by
  letI : IsMulCommutative B := ⟨⟨hcomm⟩⟩
  letI : IsMulCommutative A :=
    ⟨⟨mul_comm_of_secondClosureEquiv_of_mul_comm h hmeet hcomm⟩⟩
  exact ⟨nonUnitalStarAlgEquivOfSecondClosure h hmeet,
    isFilterLifting_nonUnitalStarAlgEquivOfSecondClosure h hmeet,
    isBirkhoffJamesLifting_nonUnitalStarAlgEquivOfSecondClosure h hmeet,
    (isFilterLifting_nonUnitalStarAlgEquivOfSecondClosure h hmeet).symm,
    isBirkhoffJamesLifting_nonUnitalStarAlgEquivOfSecondClosure_symm h hmeet⟩

/-- Object classification when one algebra is commutative. Both algebras are
nonzero, exactly as in the manuscript's recognition statement. -/
theorem nonempty_starAlgEquiv_iff_exists_secondClosureEquiv_of_mul_comm
    {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [Nontrivial A] [Nontrivial B] (hcomm : ∀ a b : B, a * b = b * a) :
    Nonempty (A ≃⋆ₐ[ℂ] B) ↔
      ∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
          NormedSpace.MaximalBirkhoffJamesFilter ℂ B,
        ClosureOperator.IsClosureEquiv
          (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A)
          (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B) h := by
  constructor
  · rintro ⟨S⟩
    exact ⟨maximalFilterEquivOfStarAlgEquiv S,
      image_meetClosure_maximalFilterEquivOfStarAlgEquiv S⟩
  · rintro ⟨h, hmeet⟩
    obtain ⟨S, -⟩ :=
      exists_starAlgEquiv_isFilterLifting_of_secondClosureEquiv_of_mul_comm h hmeet hcomm
    exact ⟨S⟩

end MathlibAnnex.Analysis.CStarAlgebra
