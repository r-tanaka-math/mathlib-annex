/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteCStarLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorComposition
import MathlibAnnex.Analysis.Normed.GeometricStructure.ClosureAutomorphism

/-!
# The actual finite closure group and its BJ-liftable subgroup

The subgroup law is inherited from the actual permutation group. Constant
noncommutative parity characterizes membership, and the same finite model
transports both the whole group and this subgroup. The further identification
with a product of PU wreath products, and the global subgroup index, are not
asserted by these declarations.
-/

set_option autoImplicit false
noncomputable section

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra

open NonUnitalCStarRepresentation NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable (A : Type u)
  [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A]

/-- The actual group isomorphism supplied by the same finite C*-model. -/
def finiteCStarClosureAutomorphismEquiv : ClosureAutomorphism A ≃*
    ClosureAutomorphism (FiniteOperator.ProductAlgebra (finiteCStarSize A)) :=
  closureAutomorphismCongr (maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A))
    (preservesClosures_maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A))

@[simp] theorem finiteCStarClosureAutomorphismEquiv_apply
    (f : ClosureAutomorphism A)
    (U : MaximalBirkhoffJamesFilter ℂ (FiniteOperator.ProductAlgebra (finiteCStarSize A))) :
    (finiteCStarClosureAutomorphismEquiv A f).val U =
      finiteModelFilterEquiv f.val U := rfl

theorem mem_birkhoffJamesLiftableSubgroup_finiteModel_iff (f : ClosureAutomorphism A) :
    finiteCStarClosureAutomorphismEquiv A f ∈
        birkhoffJamesLiftableSubgroup (FiniteOperator.ProductAlgebra (finiteCStarSize A)) ↔
      f ∈ birkhoffJamesLiftableSubgroup A :=
  mem_birkhoffJamesLiftableSubgroup_congr_iff
    (maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A))
    (preservesClosures_maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A))
    (finiteCStarModel A).toEquiv
    (isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv (finiteCStarModel A)) f

/-- Constant parity is the membership predicate of an actual subgroup. -/
theorem mem_birkhoffJamesLiftableSubgroup_iff_finiteComponentParity_constant
    (f : ClosureAutomorphism A) :
    f ∈ birkhoffJamesLiftableSubgroup A ↔
      ∀ a b : {a : FiniteCStarIndex A // 2 ≤ finiteCStarSize A a},
        finiteComponentParity f.val f.property a = finiteComponentParity f.val f.property b :=
  exists_birkhoffJamesLifting_iff_finiteComponentParity_constant f.val f.property

/-- Equality with the whole actual automorphism group includes the zero- and
one-noncommutative-block cases. -/
theorem birkhoffJamesLiftableSubgroup_eq_top_iff_finiteComponents :
    birkhoffJamesLiftableSubgroup A = ⊤ ↔
      ∀ a b : FiniteCStarIndex A,
        2 ≤ finiteCStarSize A a → 2 ≤ finiteCStarSize A b → a = b := by
  rw [← forall_preservesClosures_exists_birkhoffJamesLifting_iff_finiteComponents A]
  constructor
  · intro htop f hf
    have hmem : (⟨f, hf⟩ : ClosureAutomorphism A) ∈ birkhoffJamesLiftableSubgroup A := by
      rw [htop]
      trivial
    exact hmem
  · intro hall
    apply top_unique
    intro f _
    exact hall f.val f.property

end MathlibAnnex.Analysis.CStarAlgebra
