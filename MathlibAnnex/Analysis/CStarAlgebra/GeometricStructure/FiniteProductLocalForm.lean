/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductComponents
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorRealization
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveReducedLifting

/-!
# The local data of an arbitrary finite-product closure equivalence

The supplied equivalence, not a newly chosen action, is recovered on the whole
actual maximal-filter space. The source and target block families are proved
to be entire components before applying local rigidity.  The reduced theorem
requires only the first closure and pair degeneracy on nontrivial components;
the scalar cases are derived internally.  The same inverse is evaluated using
the same permutation and the inverse of each chosen local implementation.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.synthInstance.canonInstances false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

universe i j

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
  (m : ι → ℕ) (n : κ → ℕ) [∀ a, NeZero (m a)] [∀ b, NeZero (n b)]
  (h : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m) ≃
    MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n))

/-- The local Wigner data is supplied on the extracted target block. -/
theorem exists_productLocalImplementation
    (hh : PreservesClosures h) (a : ι) :
    ∃ d : LocalOperatorImplementation (Hilbert (m a))
        (Hilbert (n (productBlockEquiv m n h hh.1 a))),
      ∀ p : RayPair (m a),
        h (productCoefficientFilter m ⟨a, p⟩) =
          productCoefficientFilter n ⟨productBlockEquiv m n h hh.1 a, d.rayAction p⟩ := by
  have hlocal := hasCoefficientLocalForm_of_preservesClosures_of_image_family_eq
    (evaluationRepresentation m a) (evaluation_isIrreducible m a)
    (evaluationRepresentation n (productBlockEquiv m n h hh.1 a))
    (evaluation_isIrreducible n (productBlockEquiv m n h hh.1 a)) h hh
    (image_productCoefficientFamily_blockEquiv m n h hh.1 a)
  exact HasCoefficientLocalForm.exists_localOperatorImplementation
    (evaluationRepresentation m a) (evaluation_isIrreducible m a)
    (evaluationRepresentation n (productBlockEquiv m n h hh.1 a))
    (evaluation_isIrreducible n (productBlockEquiv m n h hh.1 a)) h hlocal

/-- A particular realization chosen from a proved existence theorem. -/
def productLocalData (hh : PreservesClosures h) (a : ι) :
    LocalOperatorImplementation (Hilbert (m a))
      (Hilbert (n (productBlockEquiv m n h hh.1 a))) :=
  Classical.choose (exists_productLocalImplementation m n h hh a)

theorem productLocalData_action (hh : PreservesClosures h) (a : ι) (p : RayPair (m a)) :
    h (productCoefficientFilter m ⟨a, p⟩) =
      productCoefficientFilter n
        ⟨productBlockEquiv m n h hh.1 a, (productLocalData m n h hh a).rayAction p⟩ :=
  Classical.choose_spec (exists_productLocalImplementation m n h hh a) p

/-- The sizes are recovered from the actual unitary or antiunitary between
the two evaluation Hilbert spaces. -/
theorem productBlockEquiv_preserves_size (hh : PreservesClosures h) (a : ι) :
    m a = n (productBlockEquiv m n h hh.1 a) := by
  simpa only [Hilbert, finrank_euclideanSpace, Fintype.card_fin] using
    (productLocalData m n h hh a).finrank_eq

/-- Equality holds on every actual maximal filter by whole-carrier exhaustion. -/
theorem eq_productFilterAction_of_preservesClosures (hh : PreservesClosures h) :
    h = productFilterAction m n (productBlockEquiv m n h hh.1)
      (productLocalData m n h hh) := by
  apply Equiv.ext
  intro U
  obtain ⟨⟨a, p⟩, rfl⟩ := (productCoordinateEquiv m).surjective U
  rw [productCoordinateEquiv_apply, productFilterAction_apply]
  exact productLocalData_action m n h hh a p

/-- The primary arbitrary-map supplier. Its only mathematical input is
preservation of the two original raw closure operators. -/
theorem exists_eq_productFilterAction_of_preservesClosures (hh : PreservesClosures h) :
    ∃ (s : ι ≃ κ)
      (d : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a)))),
      h = productFilterAction m n s d ∧ ∀ a, m a = n (s a) :=
  ⟨productBlockEquiv m n h hh.1, productLocalData m n h hh,
    eq_productFilterAction_of_preservesClosures m n h hh,
    productBlockEquiv_preserves_size m n h hh⟩

/-- The inverse of an assembled action uses the inverse of each same datum. -/
theorem productFilterAction_symm_apply (s : ι ≃ κ)
    (d : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))))
    (a : ι) (q : RayPair (n (s a))) :
    (productFilterAction m n s d).symm (productCoefficientFilter n ⟨s a, q⟩) =
      productCoefficientFilter m ⟨a, (d a).symm.rayAction q⟩ := by
  apply (productFilterAction m n s d).injective
  rw [Equiv.apply_symm_apply, productFilterAction_apply,
    LocalOperatorImplementation.rayAction_symm, Equiv.apply_symm_apply]

/-- Exact inverse evaluation for the prescribed map; no independent inverse
local-form choice is involved. -/
theorem productLocalData_inverse_action (hh : PreservesClosures h) (a : ι)
    (q : RayPair (n (productBlockEquiv m n h hh.1 a))) :
    h.symm (productCoefficientFilter n ⟨productBlockEquiv m n h hh.1 a, q⟩) =
      productCoefficientFilter m ⟨a, (productLocalData m n h hh a).symm.rayAction q⟩ := by
  apply h.injective
  rw [h.apply_symm_apply, productLocalData_action m n h hh,
    LocalOperatorImplementation.rayAction_symm, Equiv.apply_symm_apply]

/-- The paper's reduced relation is required only on nontrivial components. -/
def PreservesProductPairDegeneracy : Prop :=
  ∀ a, (productCoefficientFamily m a).Nontrivial →
    PreservesCoefficientPairDegeneracy
      (evaluationRepresentation m a) (evaluation_isIrreducible m a) h

private theorem productAlgebra_nontrivial {τ : Type*} [Fintype τ] [Nonempty τ]
    (k : τ → ℕ) [∀ b, NeZero (k b)] : Nontrivial (ProductAlgebra k) := by
  classical
  let b : τ := Classical.choice (inferInstance : Nonempty τ)
  refine ⟨⟨0, Pi.single b (1 : Algebra (k b)), ?_⟩⟩
  intro heq
  have hb := congrFun heq b
  exact zero_ne_one (by simpa only [Pi.zero_apply, Pi.single_eq_same] using hb)

attribute [local instance] productAlgebra_nontrivial

/-- Singleton components impose no reduced condition: both intersections
contain a nonzero vector. This includes the complex one-block exception. -/
theorem preservesCoefficientPairDegeneracy_of_productPairDegeneracy
    (hp : PreservesProductPairDegeneracy m n h) (a : ι) :
    PreservesCoefficientPairDegeneracy
      (evaluationRepresentation m a) (evaluation_isIrreducible m a) h := by
  classical
  by_cases ha : (productCoefficientFamily m a).Nontrivial
  · exact hp a ha
  intro U hU V hV
  have hUV : U = V := by
    by_contra hne
    exact ha ⟨U, hU, V, hV, hne⟩
  subst V
  have hleft : (U : Set (ProductAlgebra m)) ∩ U ≠ {0} := by
    obtain ⟨x, hx, hx0⟩ := U.exists_ne_zero
    intro hz
    exact hx0 (Set.mem_singleton_iff.mp (hz ▸ (show x ∈ (U : Set _) ∩ U from ⟨hx, hx⟩)))
  have hright : (h U : Set (ProductAlgebra n)) ∩ h U ≠ {0} := by
    obtain ⟨y, hy, hy0⟩ := (h U).exists_ne_zero
    intro hz
    exact hy0 (Set.mem_singleton_iff.mp (hz ▸
      (show y ∈ (h U : Set _) ∩ h U from ⟨hy, hy⟩)))
  exact iff_of_false hleft hright

/-- The raw meet-top formulation used by the primitive reduced adapter also
gives the same finite-product reduced predicate. No all-subsets meet premise
is present in this theorem. -/
theorem preservesProductPairDegeneracy_of_pair_meetClosure_eq_univ
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : ∀ a, (productCoefficientFamily m a).Nontrivial →
      ∀ U ∈ productCoefficientFamily m a, ∀ V ∈ productCoefficientFamily m a,
        (meetClosure ℂ (ProductAlgebra m) {U, V} = Set.univ ↔
          meetClosure ℂ (ProductAlgebra n) {h U, h V} = Set.univ)) :
    PreservesProductPairDegeneracy m n h := by
  intro a _
  exact preservesCoefficientPairDegeneracy_of_pair_meetClosure_eq_univ
    (evaluationRepresentation m a) (evaluation_isIrreducible m a)
    (evaluationRepresentation n (productBlockEquiv m n h hj a))
    (evaluation_isIrreducible n (productBlockEquiv m n h hj a)) h
    (image_productCoefficientFamily_blockEquiv m n h hj a) (hp a)

theorem exists_productLocalImplementation_of_pairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : PreservesProductPairDegeneracy m n h) (a : ι) :
    ∃ d : LocalOperatorImplementation (Hilbert (m a))
        (Hilbert (n (productBlockEquiv m n h hj a))),
      ∀ p : RayPair (m a),
        h (productCoefficientFilter m ⟨a, p⟩) =
          productCoefficientFilter n ⟨productBlockEquiv m n h hj a, d.rayAction p⟩ := by
  have hlocal := hasCoefficientLocalForm_of_pairDegeneracy_of_image_family_eq
    (evaluationRepresentation m a) (evaluation_isIrreducible m a)
    (evaluationRepresentation n (productBlockEquiv m n h hj a))
    (evaluation_isIrreducible n (productBlockEquiv m n h hj a)) h hj
    (preservesCoefficientPairDegeneracy_of_productPairDegeneracy m n h hp a)
    (image_productCoefficientFamily_blockEquiv m n h hj a)
  exact HasCoefficientLocalForm.exists_localOperatorImplementation
    (evaluationRepresentation m a) (evaluation_isIrreducible m a)
    (evaluationRepresentation n (productBlockEquiv m n h hj a))
    (evaluation_isIrreducible n (productBlockEquiv m n h hj a)) h hlocal

def productLocalDataOfPairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : PreservesProductPairDegeneracy m n h) (a : ι) :
    LocalOperatorImplementation (Hilbert (m a))
      (Hilbert (n (productBlockEquiv m n h hj a))) :=
  Classical.choose (exists_productLocalImplementation_of_pairDegeneracy m n h hj hp a)

theorem productLocalDataOfPairDegeneracy_action
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : PreservesProductPairDegeneracy m n h) (a : ι) (p : RayPair (m a)) :
    h (productCoefficientFilter m ⟨a, p⟩) = productCoefficientFilter n
      ⟨productBlockEquiv m n h hj a,
        (productLocalDataOfPairDegeneracy m n h hj hp a).rayAction p⟩ :=
  Classical.choose_spec (exists_productLocalImplementation_of_pairDegeneracy m n h hj hp a) p

/-- Whole-carrier recovery from the original reduced assumptions. -/
theorem eq_productFilterAction_of_pairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : PreservesProductPairDegeneracy m n h) :
    h = productFilterAction m n (productBlockEquiv m n h hj)
      (productLocalDataOfPairDegeneracy m n h hj hp) := by
  apply Equiv.ext
  intro U
  obtain ⟨⟨a, p⟩, rfl⟩ := (productCoordinateEquiv m).surjective U
  rw [productCoordinateEquiv_apply, productFilterAction_apply]
  exact productLocalDataOfPairDegeneracy_action m n h hj hp a p

theorem exists_eq_productFilterAction_of_pairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : PreservesProductPairDegeneracy m n h) :
    ∃ (s : ι ≃ κ)
      (d : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a)))),
      h = productFilterAction m n s d ∧ ∀ a, m a = n (s a) := by
  refine ⟨productBlockEquiv m n h hj, productLocalDataOfPairDegeneracy m n h hj hp,
    eq_productFilterAction_of_pairDegeneracy m n h hj hp, ?_⟩
  intro a
  simpa only [Hilbert, finrank_euclideanSpace, Fintype.card_fin] using
    (productLocalDataOfPairDegeneracy m n h hj hp a).finrank_eq

/-- The same reduced map preserves the entire raw second closure, including
the empty subset.  This is a conclusion of the assembled actual lifting. -/
theorem preservesClosures_of_productPairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : PreservesProductPairDegeneracy m n h) : PreservesClosures h := by
  obtain ⟨s, d, heq, _⟩ := exists_eq_productFilterAction_of_pairDegeneracy m n h hj hp
  rw [heq]
  exact productFilterAction_preservesClosures m n s d

/-- Raw pair-top preservation alone on nontrivial first components suffices. -/
theorem preservesClosures_of_product_pair_meetClosure_eq_univ
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : ∀ a, (productCoefficientFamily m a).Nontrivial →
      ∀ U ∈ productCoefficientFamily m a, ∀ V ∈ productCoefficientFamily m a,
        (meetClosure ℂ (ProductAlgebra m) {U, V} = Set.univ ↔
          meetClosure ℂ (ProductAlgebra n) {h U, h V} = Set.univ)) :
    PreservesClosures h :=
  preservesClosures_of_productPairDegeneracy m n h hj
    (preservesProductPairDegeneracy_of_pair_meetClosure_eq_univ m n h hj hp)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
