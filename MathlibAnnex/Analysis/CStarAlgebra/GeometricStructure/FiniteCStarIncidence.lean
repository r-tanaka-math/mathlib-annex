/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteCStarModel
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductOrdinaryUnion
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.StarAlgEquivIncidence

/-!
# Literal finite-dimensional maximal-filter incidence

The single constructed nonunital finite C*-model transports norm-one private
witnesses back to the original algebra. Arbitrary ordinary unions, including
the empty union, are handled on the original maximal-filter carrier.
-/

set_option autoImplicit false
noncomputable section
open Set NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

namespace NonUnitalCStarRepresentation

variable [Nontrivial A] [FiniteDimensional ℂ A]

/-- The maximal-filter equivalence associated with the same finite model. -/
def finiteCStarFilterEquiv : MaximalBirkhoffJamesFilter ℂ A ≃
    MaximalBirkhoffJamesFilter ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize A)) :=
  maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A)

@[simp] theorem coe_finiteCStarFilterEquiv (U : MaximalBirkhoffJamesFilter ℂ A) :
    (finiteCStarFilterEquiv U : Set (FiniteOperator.ProductAlgebra (finiteCStarSize A))) =
      finiteCStarModel A '' (U : Set A) := rfl

@[simp] theorem coe_finiteCStarFilterEquiv_symm
    (U : MaximalBirkhoffJamesFilter ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize A))) :
    ((finiteCStarFilterEquiv (A := A)).symm U : Set A) =
      (finiteCStarModel A).symm '' (U : Set _) := rfl

theorem preservesClosures_finiteCStarFilterEquiv :
    PreservesClosures (finiteCStarFilterEquiv (A := A)) :=
  preservesClosures_maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A)

/-- Every original maximal filter has a norm-one private witness. -/
theorem exists_norm_one_private_witness_of_finiteDimensional
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    ∃ a : A, ‖a‖ = 1 ∧ ∀ V : MaximalBirkhoffJamesFilter ℂ A,
      a ∈ (V : Set A) ↔ V = U := by
  let e := finiteCStarModel A
  let h := finiteCStarFilterEquiv (A := A)
  obtain ⟨b, hb, hmem⟩ := FiniteOperator.product_exists_norm_one_private_witness
    (finiteCStarSize A) (h U)
  refine ⟨e.symm b, (StarAlgEquiv.norm_map e.symm b).trans hb, ?_⟩
  intro V
  have hVB : b ∈ (h V : Set _) ↔ e.symm b ∈ (V : Set A) := by
    change b ∈ (maximalFilterEquivOfStarAlgEquiv e V : Set _) ↔ e.symm b ∈ (V : Set A)
    simpa only [e.apply_symm_apply] using
      (mem_maximalFilterEquivOfStarAlgEquiv_iff e (e.symm b) V)
  rw [← hVB, hmem (h V)]
  exact h.injective.eq_iff

/-- The ordinary-union incidence statement on every nonzero finite-dimensional
nonunital C*-algebra, with no supplied decomposition. -/
theorem subset_iUnion_iff_mem_of_finiteDimensional
    (E : Set (MaximalBirkhoffJamesFilter ℂ A)) (U : MaximalBirkhoffJamesFilter ℂ A) :
    (U : Set A) ⊆ ⋃ V ∈ E, (V : Set A) ↔ U ∈ E := by
  apply subset_iUnion_iff_mem_of_private_witness
  intro V
  obtain ⟨a, _, ha⟩ := exists_norm_one_private_witness_of_finiteDimensional V
  exact ⟨a, Set.ext ha⟩

theorem not_subset_empty_union_of_finiteDimensional
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    ¬ (U : Set A) ⊆ ⋃ V ∈ (∅ : Set (MaximalBirkhoffJamesFilter ℂ A)), (V : Set A) := by
  intro h
  exact (subset_iUnion_iff_mem_of_finiteDimensional ∅ U).mp h

end NonUnitalCStarRepresentation

end MathlibAnnex.Analysis.CStarAlgebra
