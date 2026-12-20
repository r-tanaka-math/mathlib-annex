/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteCStarMeetClassification
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductComponents
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProjectiveSpan
import MathlibAnnex.LinearAlgebra.Projectivization.FiniteSpanDimension

/-!
# Three complete closure invariants in finite dimensions

The join-only component permutation and the actual projective ruling factors
already supplied by the given map recover each block size. The dimension
argument uses the lattice of projective subspaces and its maximal strict
nonempty chain length, and covers dimensions one and two. The original
nonunital algebra endpoints use the same finite C*-model as the meet theorem
and the finite lifting theorem.
-/

set_option autoImplicit false
noncomputable section
open Set NormedSpace NormedSpace.MaximalBirkhoffJamesFilter
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v

namespace FiniteOperator

/-- The number of terms of a longest strict nonempty projective-subspace
chain in a matrix ruling is the matrix size. -/
theorem ruling_chain_length_maximum (n : ℕ) [NeZero n] :
    (∀ (r : ℕ) (c : Fin r → Projectivization.Subspace ℂ (Hilbert n)),
      StrictMono c → (∀ i, (c i : Set (ℙ ℂ (Hilbert n))).Nonempty) → r ≤ n) ∧
    (∃ c : Fin n → Projectivization.Subspace ℂ (Hilbert n),
      StrictMono c ∧ ∀ i, (c i : Set (ℙ ℂ (Hilbert n))).Nonempty) := by
  constructor
  · intro r c hc hne
    simpa only [Hilbert,finrank_euclideanSpace,Fintype.card_fin] using
      Projectivization.Subspace.length_le_finrank_of_strictMono_nonempty c hc hne
  · have hd : Module.finrank ℂ (Hilbert n) = n := by
      simp only [Hilbert, finrank_euclideanSpace, Fintype.card_fin]
    have hc := Projectivization.Subspace.exists_strictMono_nonempty_chain_finrank
      (𝕜 := ℂ) (V := Hilbert n)
    rw [hd] at hc
    exact hc

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
variable (n : ι → ℕ) (m : κ → ℕ) [∀ i, NeZero (n i)] [∀ j, NeZero (m j)]
variable (h : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) ≃
  MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m))
variable (hj : ClosureOperator.IsClosureEquiv
  (joinClosure ℂ (ProductAlgebra n)) (joinClosure ℂ (ProductAlgebra m)) h)

/-- No second-closure or transition-probability hypothesis is used: the
same join map supplies actual projective finite-span equivalences. -/
theorem size_eq_of_productJoinClosureEquiv (i : ι) :
    n i = m (productBlockEquiv n m h hj i) := by
  obtain ⟨f,g,hf,hg,hact⟩ :=
    NonUnitalCStarRepresentation.exists_projective_equivalences_preserving_finite_span
      (evaluationRepresentation n i) (evaluation_isIrreducible n i)
      (evaluationRepresentation m (productBlockEquiv n m h hj i))
      (evaluation_isIrreducible m (productBlockEquiv n m h hj i)) h hj
      (image_productCoefficientFamily_blockEquiv n m h hj i)
  simpa only [Hilbert,finrank_euclideanSpace,Fintype.card_fin] using
    Projectivization.Subspace.finrank_eq_of_finiteSpan f hf

def productStarAlgEquivOfJoinClosureEquiv : ProductAlgebra n ≃⋆ₐ[ℂ] ProductAlgebra m :=
  productStarAlgEquivOfSizes n m (productBlockEquiv n m h hj)
    (size_eq_of_productJoinClosureEquiv n m h hj)

end FiniteOperator

namespace NonUnitalCStarRepresentation

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A]
  [NonUnitalCStarAlgebra B] [Nontrivial B] [FiniteDimensional ℂ B]
variable (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
  (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)

def finiteCStarJoinModelEquiv :
    MaximalBirkhoffJamesFilter ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize A)) ≃
      MaximalBirkhoffJamesFilter ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize B)) :=
  (finiteCStarFilterEquiv (A := A)).symm.trans
    (h.trans (finiteCStarFilterEquiv (A := B)))

include hj in
theorem isClosureEquiv_finiteCStarJoinModelEquiv :
    ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize A)))
      (joinClosure ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize B)))
      (finiteCStarJoinModelEquiv h) :=
  (preservesClosures_finiteCStarFilterEquiv (A := A)).1.symm.trans
    (hj.trans (preservesClosures_finiteCStarFilterEquiv (A := B)).1)

@[simp] theorem finiteCStarJoinModelEquiv_symm :
    (finiteCStarJoinModelEquiv h).symm = finiteCStarJoinModelEquiv h.symm := by
  apply Equiv.ext
  intro U
  rfl

def finiteCStarBlockEquivOfJoinEquiv : FiniteCStarIndex A ≃ FiniteCStarIndex B :=
  FiniteOperator.productBlockEquiv (finiteCStarSize A) (finiteCStarSize B)
    (finiteCStarJoinModelEquiv h) (isClosureEquiv_finiteCStarJoinModelEquiv h hj)

theorem finiteCStarBlockSize_eq_of_joinEquiv (i : FiniteCStarIndex A) :
    finiteCStarSize A i = finiteCStarSize B (finiteCStarBlockEquivOfJoinEquiv h hj i) :=
  FiniteOperator.size_eq_of_productJoinClosureEquiv (finiteCStarSize A) (finiteCStarSize B)
    (finiteCStarJoinModelEquiv h) (isClosureEquiv_finiteCStarJoinModelEquiv h hj) i

@[simp] theorem finiteCStarBlockEquivOfJoinEquiv_symm :
    (finiteCStarBlockEquivOfJoinEquiv h hj).symm =
      finiteCStarBlockEquivOfJoinEquiv h.symm hj.symm := by
  apply Equiv.ext
  intro i
  rfl

/-- Join-only classification on the original finite nonunital algebras.
This algebra equivalence witnesses object classification; no realization of
the arbitrary prescribed join-only `h` is asserted. -/
def finiteCStarStarAlgEquivOfJoinEquiv : A ≃⋆ₐ[ℂ] B :=
  ((finiteCStarModel A).trans
    (FiniteOperator.productStarAlgEquivOfJoinClosureEquiv
      (finiteCStarSize A) (finiteCStarSize B) (finiteCStarJoinModelEquiv h)
      (isClosureEquiv_finiteCStarJoinModelEquiv h hj))).trans (finiteCStarModel B).symm

@[simp] theorem norm_finiteCStarStarAlgEquivOfJoinEquiv (a : A) :
    ‖finiteCStarStarAlgEquivOfJoinEquiv h hj a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (finiteCStarStarAlgEquivOfJoinEquiv h hj) a

@[simp] theorem finiteCStarStarAlgEquivOfJoinEquiv_symm_apply_apply (a : A) :
    (finiteCStarStarAlgEquivOfJoinEquiv h hj).symm
      (finiteCStarStarAlgEquivOfJoinEquiv h hj a) = a :=
  (finiteCStarStarAlgEquivOfJoinEquiv h hj).symm_apply_apply a

@[simp] theorem finiteCStarStarAlgEquivOfJoinEquiv_apply_symm_apply (b : B) :
    finiteCStarStarAlgEquivOfJoinEquiv h hj
      ((finiteCStarStarAlgEquivOfJoinEquiv h hj).symm b) = b :=
  (finiteCStarStarAlgEquivOfJoinEquiv h hj).apply_symm_apply b

theorem exists_joinClosureEquiv_iff_nonempty_starAlgEquiv_of_finiteDimensional :
    (∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
      ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) ↔
        Nonempty (A ≃⋆ₐ[ℂ] B) := by
  constructor
  · rintro ⟨h,hj⟩
    exact ⟨finiteCStarStarAlgEquivOfJoinEquiv h hj⟩
  · rintro ⟨e⟩
    exact ⟨maximalFilterEquivOfStarAlgEquiv e,
      (preservesClosures_maximalFilterEquivOfStarAlgEquiv e).1⟩

theorem exists_preservesClosures_iff_nonempty_starAlgEquiv_of_finiteDimensional :
    (∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
      PreservesClosures h) ↔ Nonempty (A ≃⋆ₐ[ℂ] B) := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨finiteCStarStarAlgEquivOfMeetEquiv h hh.2⟩
  · rintro ⟨e⟩
    exact ⟨maximalFilterEquivOfStarAlgEquiv e,
      preservesClosures_maximalFilterEquivOfStarAlgEquiv e⟩

/-- All three original object invariants classify the same finite-dimensional
C*-algebra isomorphism type. They impose different conditions on a prescribed
individual filter equivalence. -/
theorem finiteDimensional_three_complete_invariants :
    ((∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
       ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) ↔
       Nonempty (A ≃⋆ₐ[ℂ] B)) ∧
    ((∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
       ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) h) ↔
       Nonempty (A ≃⋆ₐ[ℂ] B)) ∧
    ((∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
       PreservesClosures h) ↔ Nonempty (A ≃⋆ₐ[ℂ] B)) :=
  ⟨exists_joinClosureEquiv_iff_nonempty_starAlgEquiv_of_finiteDimensional,
    exists_meetClosureEquiv_iff_nonempty_starAlgEquiv_of_finiteDimensional,
    exists_preservesClosures_iff_nonempty_starAlgEquiv_of_finiteDimensional⟩

end NonUnitalCStarRepresentation

end MathlibAnnex.Analysis.CStarAlgebra
