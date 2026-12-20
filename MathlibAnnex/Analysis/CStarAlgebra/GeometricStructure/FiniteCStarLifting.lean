/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteCStarModel
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteClosureLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ComponentPairTransport

/-!
# Original finite-dimensional C*-algebra lifting statements

The operator model is constructed from the given nonunital C*-algebra.  It is
not a caller-supplied decomposition.  Arbitrary actual maximal-filter maps are
conjugated by the same fixed models, their local data is extracted, and the
resulting isometries are pulled back to the original algebras with the actual
inverse.  The reduced implication concerns the same prescribed map on all
subsets, with no empty-set law imposed on the raw second closure.
-/

set_option autoImplicit false
noncomputable section
open Set

universe u v

namespace MathlibAnnex.Analysis.CStarAlgebra

open NonUnitalCStarRepresentation NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A]
  [NonUnitalCStarAlgebra B] [Nontrivial B] [FiniteDimensional ℂ B]

/-- The same prescribed map in the one common finite operator model. -/
def finiteModelFilterEquiv
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B) :
    MaximalBirkhoffJamesFilter ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize A)) ≃
      MaximalBirkhoffJamesFilter ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize B)) :=
  maximalFilterEquivConjugate (finiteCStarModel A) (finiteCStarModel B) h

theorem preservesClosures_finiteModelFilterEquiv
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    (hh : PreservesClosures h) : PreservesClosures (finiteModelFilterEquiv h) :=
  preservesClosures_maximalFilterEquivConjugate _ _ h hh

variable (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)

/-- No choices of a decomposition or local implementation are assumed. -/
theorem exists_realLinearIsometryEquiv_lifting_of_finiteDimensional
    (hh : PreservesClosures h) :
    ∃ S : A ≃ₗᵢ[ℝ] B,
      IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv ∧
      IsKernelLifting h.symm S.symm.toEquiv ∧ IsFilterLifting h.symm S.symm.toEquiv := by
  obtain ⟨S, hK, hF, _, _⟩ :=
    FiniteOperator.exists_realLinearIsometryEquiv_lifting_of_preservesClosures
      (finiteCStarSize A) (finiteCStarSize B) (finiteModelFilterEquiv h)
      (preservesClosures_finiteModelFilterEquiv hh)
  obtain ⟨R, _, _, hRK, hRF, hRiK, hRiF⟩ :=
    exists_realLinearIsometryEquiv_lifting_of_model
      (finiteCStarModel A) (finiteCStarModel B) h S hK hF
  exact ⟨R, hRK, hRF, hRiK, hRiF⟩

/-- Intrinsic parity on precisely the noncommutative summands of the one
constructed model. Scalar summands are absent from this domain. -/
def finiteComponentParity (hh : PreservesClosures h)
    (a : {a : FiniteCStarIndex A // 2 ≤ finiteCStarSize A a}) : Bool :=
  FiniteOperator.productComponentParity (finiteCStarSize A) (finiteCStarSize B)
    (finiteModelFilterEquiv h) (preservesClosures_finiteModelFilterEquiv hh) a

theorem exists_birkhoffJamesLifting_iff_finiteComponentParity_constant
    (hh : PreservesClosures h) :
    (∃ T : A ≃ B, IsBirkhoffJamesLifting h T) ↔
      ∀ a b : {a : FiniteCStarIndex A // 2 ≤ finiteCStarSize A a},
        finiteComponentParity h hh a = finiteComponentParity h hh b :=
  (exists_birkhoffJamesLifting_iff_maximalFilterEquivConjugate
    (finiteCStarModel A) (finiteCStarModel B) h).trans
    (FiniteOperator.exists_birkhoffJamesLifting_iff_productComponentParity_constant
      (finiteCStarSize A) (finiteCStarSize B) (finiteModelFilterEquiv h)
      (preservesClosures_finiteModelFilterEquiv hh))

theorem exists_forward_kernel_lifting_iff_finiteComponentParity_constant
    (hh : PreservesClosures h) :
    (∃ T : A ≃ B, IsKernelLifting h T ∧
      ∀ x y, BirkhoffJamesOrthogonal ℂ x y → BirkhoffJamesOrthogonal ℂ (T x) (T y)) ↔
      ∀ a b : {a : FiniteCStarIndex A // 2 ≤ finiteCStarSize A a},
        finiteComponentParity h hh a = finiteComponentParity h hh b :=
  (exists_forward_kernel_lifting_iff_maximalFilterEquivConjugate
    (finiteCStarModel A) (finiteCStarModel B) h).trans
    (FiniteOperator.exists_forward_kernel_lifting_iff_productComponentParity_constant
      (finiteCStarSize A) (finiteCStarSize B) (finiteModelFilterEquiv h)
      (preservesClosures_finiteModelFilterEquiv hh))

theorem exists_semilinear_isometric_lifting_iff_finiteComponentParity_constant
    (hh : PreservesClosures h) :
    ((∃ S : A ≃ₗᵢ[ℂ] B, IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv) ∨
      (∃ S : A ≃ₗᵢ⋆[ℂ] B, IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv)) ↔
      ∀ a b : {a : FiniteCStarIndex A // 2 ≤ finiteCStarSize A a},
        finiteComponentParity h hh a = finiteComponentParity h hh b := by
  constructor
  · intro hS
    apply (exists_birkhoffJamesLifting_iff_finiteComponentParity_constant h hh).1
    rcases hS with ⟨S, hK, _⟩ | ⟨S, hK, _⟩
    · exact ⟨S.toEquiv, hK, fun x y => S.birkhoffJamesOrthogonal_map_iff x y⟩
    · exact ⟨S.toEquiv, hK, fun x y => S.birkhoffJamesOrthogonal_map_conj_iff x y⟩
  · intro hp
    apply exists_semilinear_isometric_lifting_of_model
      (finiteCStarModel A) (finiteCStarModel B) h
    exact (FiniteOperator.exists_semilinear_isometric_lifting_iff_productComponentParity_constant
      (finiteCStarSize A) (finiteCStarSize B) (finiteModelFilterEquiv h)
      (preservesClosures_finiteModelFilterEquiv hh)).2 hp

/-- This consequence quantifies over an arbitrary simultaneous map of the
original algebras, including the all-scalar case. -/
theorem exists_birkhoffJamesLifting_of_at_most_one_noncommutative_finiteComponent
    (hh : PreservesClosures h)
    (hnc : ∀ a b : FiniteCStarIndex A,
      2 ≤ finiteCStarSize A a → 2 ≤ finiteCStarSize A b → a = b) :
    ∃ T : A ≃ B, IsBirkhoffJamesLifting h T := by
  apply (exists_birkhoffJamesLifting_iff_finiteComponentParity_constant h hh).2
  intro a b
  have hab : a = b := Subtype.ext (hnc a.val b.val a.property b.property)
  rw [hab]

/-- The reduced pair-top relation is transported through the same algebra
models, fed to the reduced supplier, and returned to the original h. -/
theorem preservesClosures_of_finiteDimensional_of_componentPairTop
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hp : PreservesComponentPairTop h) : PreservesClosures h := by
  let m := finiteCStarSize A
  let n := finiteCStarSize B
  let g := finiteModelFilterEquiv h
  have gj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (FiniteOperator.ProductAlgebra m))
      (joinClosure ℂ (FiniteOperator.ProductAlgebra n)) g :=
    isClosureEquiv_join_maximalFilterEquivConjugate (finiteCStarModel A) (finiteCStarModel B) h hj
  letI : Nontrivial (FiniteOperator.ProductAlgebra (finiteCStarSize A)) :=
    (finiteCStarModel A).injective.nontrivial
  letI : Nontrivial (FiniteOperator.ProductAlgebra (finiteCStarSize B)) :=
    (finiteCStarModel B).injective.nontrivial
  have gp : PreservesComponentPairTop g :=
    preservesComponentPairTop_maximalFilterEquivConjugate (finiteCStarModel A) (finiteCStarModel B) h hp
  have gfull : PreservesClosures g := by
    apply FiniteOperator.preservesClosures_of_product_pair_meetClosure_eq_univ m n g gj
    intro a ha U hU V hV
    obtain ⟨p, rfl⟩ := (FiniteOperator.mem_productCoefficientFamily_iff m a U).1 hU
    apply gp (FiniteOperator.productCoefficientFilter m ⟨a, p⟩)
    · rwa [FiniteOperator.component_productCoefficientFilter_eq_family]
    · rwa [FiniteOperator.component_productCoefficientFilter_eq_family]
  exact preservesClosures_of_maximalFilterEquivConjugate
    (finiteCStarModel A) (finiteCStarModel B) h gfull

/-- Full and reduced invariants are equivalent for this same h. -/
theorem preservesClosures_iff_join_and_componentPairTop_of_finiteDimensional :
    PreservesClosures h ↔
      ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h ∧
        PreservesComponentPairTop h := by
  constructor
  · intro hh
    exact ⟨hh.1, hh.preservesComponentPairTop⟩
  · rintro ⟨hj, hp⟩
    exact preservesClosures_of_finiteDimensional_of_componentPairTop h hj hp

/-- The literal paper relation, zero intersection within each nontrivial
component, also yields the entire second closure for the same h. -/
theorem preservesClosures_of_finiteDimensional_of_componentPairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hp : PreservesComponentPairDegeneracy h) : PreservesClosures h := by
  let m := finiteCStarSize A
  let n := finiteCStarSize B
  let g := finiteModelFilterEquiv h
  have gj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (FiniteOperator.ProductAlgebra m))
      (joinClosure ℂ (FiniteOperator.ProductAlgebra n)) g :=
    isClosureEquiv_join_maximalFilterEquivConjugate (finiteCStarModel A) (finiteCStarModel B) h hj
  letI : Nontrivial (FiniteOperator.ProductAlgebra (finiteCStarSize A)) :=
    (finiteCStarModel A).injective.nontrivial
  letI : Nontrivial (FiniteOperator.ProductAlgebra (finiteCStarSize B)) :=
    (finiteCStarModel B).injective.nontrivial
  have gp : PreservesComponentPairDegeneracy g :=
    preservesComponentPairDegeneracy_maximalFilterEquivConjugate
      (finiteCStarModel A) (finiteCStarModel B) h hp
  have gfull : PreservesClosures g := by
    apply FiniteOperator.preservesClosures_of_productPairDegeneracy m n g gj
    intro a ha U hU V hV
    obtain ⟨p, rfl⟩ := (FiniteOperator.mem_productCoefficientFamily_iff m a U).1 hU
    apply gp (FiniteOperator.productCoefficientFilter m ⟨a, p⟩)
    · rwa [FiniteOperator.component_productCoefficientFilter_eq_family]
    · rwa [FiniteOperator.component_productCoefficientFilter_eq_family]
  exact preservesClosures_of_maximalFilterEquivConjugate
    (finiteCStarModel A) (finiteCStarModel B) h gfull

theorem exists_realLinearIsometryEquiv_lifting_of_finiteDimensional_of_componentPairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hp : PreservesComponentPairDegeneracy h) :
    ∃ S : A ≃ₗᵢ[ℝ] B,
      IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv ∧
      IsKernelLifting h.symm S.symm.toEquiv ∧ IsFilterLifting h.symm S.symm.toEquiv :=
  exists_realLinearIsometryEquiv_lifting_of_finiteDimensional h
    (preservesClosures_of_finiteDimensional_of_componentPairDegeneracy h hj hp)

/-- The reduced original assumptions already produce the same real isometry
and the same inverse kernel/filter lifting. -/
theorem exists_realLinearIsometryEquiv_lifting_of_finiteDimensional_of_componentPairTop
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hp : PreservesComponentPairTop h) :
    ∃ S : A ≃ₗᵢ[ℝ] B,
      IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv ∧
      IsKernelLifting h.symm S.symm.toEquiv ∧ IsFilterLifting h.symm S.symm.toEquiv :=
  exists_realLinearIsometryEquiv_lifting_of_finiteDimensional h
    (preservesClosures_of_finiteDimensional_of_componentPairTop h hj hp)

/-- All actual simultaneous self-homeomorphisms are liftable precisely when
the constructed irreducible decomposition has at most one noncommutative block. -/
theorem forall_preservesClosures_exists_birkhoffJamesLifting_iff_finiteComponents
    (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A] :
    (∀ e : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ A,
      PreservesClosures e → ∃ T : A ≃ A, IsBirkhoffJamesLifting e T) ↔
      ∀ a b : FiniteCStarIndex A,
        2 ≤ finiteCStarSize A a → 2 ≤ finiteCStarSize A b → a = b := by
  constructor
  · intro hall
    apply (FiniteOperator.forall_preservesClosures_exists_birkhoffJamesLifting_iff
      (finiteCStarSize A)).1
    intro e he
    let E := maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A)
    let f := E.trans (e.trans E.symm)
    have hE := preservesClosures_maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A)
    have hf : PreservesClosures f := hE.trans (he.trans hE.symm)
    obtain ⟨T, hT⟩ := (exists_birkhoffJamesLifting_iff_maximalFilterEquivConjugate
      (finiteCStarModel A) (finiteCStarModel A) f).1 (hall f hf)
    have hcancel : maximalFilterEquivConjugate (finiteCStarModel A) (finiteCStarModel A) f = e := by
      apply Equiv.ext
      intro U
      simp only [maximalFilterEquivConjugate_apply, f, E, Equiv.trans_apply,
        Equiv.apply_symm_apply]
    exact ⟨T, hcancel ▸ hT⟩
  · intro hnc e he
    exact exists_birkhoffJamesLifting_of_at_most_one_noncommutative_finiteComponent e he hnc

/-- The lower bound is now over arbitrary finite-dimensional nonunital
C*-algebras, with an arbitrary bad simultaneous self-homeomorphism. -/
theorem eight_le_finrank_of_not_exists_birkhoffJamesLifting_of_finiteDimensional
    (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A]
    (e : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ A)
    (he : PreservesClosures e)
    (hno : ¬ ∃ T : A ≃ A, IsBirkhoffJamesLifting e T) :
    8 ≤ Module.finrank ℂ A := by
  have hmodel : ¬ ∃ T, IsBirkhoffJamesLifting (finiteModelFilterEquiv e) T := by
    intro hT
    exact hno ((exists_birkhoffJamesLifting_iff_maximalFilterEquivConjugate
      (finiteCStarModel A) (finiteCStarModel A) e).2 hT)
  have hd := FiniteOperator.eight_le_finrank_of_not_exists_birkhoffJamesLifting
    (finiteCStarSize A) (finiteModelFilterEquiv e) (preservesClosures_finiteModelFilterEquiv he) hmodel
  rwa [← (starAlgEquivComplexIsometry (finiteCStarModel A)).toLinearEquiv.finrank_eq] at hd

end MathlibAnnex.Analysis.CStarAlgebra
