/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductCoordinates
import MathlibAnnex.Analysis.Normed.GeometricStructure.NormingIncidence

/-!
# Ordinary union incidence for actual finite products of operator algebras

Each whole maximal filter has a norm-one operator supported in its selected
block and belonging to no other maximal filter. The argument includes
arbitrary, empty, and infinite sets of maximal filters. No decomposition of
an arbitrary abstract finite-dimensional C⋆-algebra is assumed or asserted.
-/

set_option autoImplicit false
noncomputable section

universe i

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

variable {ι : Type i} [Fintype ι] [Nonempty ι]
  (n : ι → ℕ) [∀ a, NeZero (n a)]

theorem product_exists_norm_one_private_witness
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :
    ∃ a : ProductAlgebra n, ‖a‖ = 1 ∧
      ∀ V : NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n),
        a ∈ (V : Set (ProductAlgebra n)) ↔ V = U := by
  obtain ⟨p, rfl⟩ := (productCoordinateEquiv n).surjective U
  refine ⟨productPrivateWitness n p, norm_productPrivateWitness n p, ?_⟩
  intro V
  obtain ⟨q, rfl⟩ := (productCoordinateEquiv n).surjective V
  rw [productCoordinateEquiv_apply, mem_productPrivateWitness_iff]
  exact (productCoordinateEquiv n).injective.eq_iff.symm

theorem product_subset_iUnion_iff_mem
    (E : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)))
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :
    (U : Set (ProductAlgebra n)) ⊆ ⋃ V ∈ E, (V : Set (ProductAlgebra n)) ↔ U ∈ E := by
  apply NormedSpace.MaximalBirkhoffJamesFilter.subset_iUnion_iff_mem_of_private_witness
  intro V
  obtain ⟨a, ha, hmem⟩ := product_exists_norm_one_private_witness n V
  refine ⟨a, Set.ext fun W => ?_⟩
  exact hmem W

theorem product_not_subset_empty_union
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :
    ¬ (U : Set (ProductAlgebra n)) ⊆
      ⋃ V ∈ (∅ : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n))),
        (V : Set (ProductAlgebra n)) := by
  intro h
  exact (product_subset_iUnion_iff_mem n ∅ U).mp h

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
