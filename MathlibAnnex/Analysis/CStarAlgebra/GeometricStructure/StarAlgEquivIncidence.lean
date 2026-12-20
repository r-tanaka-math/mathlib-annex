/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.StarAlgEquivTransport
import MathlibAnnex.Analysis.Normed.GeometricStructure.NormingIncidence

/-! # Literal maximal-filter membership under the same star equivalence -/

set_option autoImplicit false
noncomputable section
open Set NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

@[simp] theorem mem_maximalFilterEquivOfStarAlgEquiv_iff
    (e : A ≃⋆ₐ[ℂ] B) (a : A) (U : MaximalBirkhoffJamesFilter ℂ A) :
    e a ∈ (maximalFilterEquivOfStarAlgEquiv e U : Set B) ↔ a ∈ (U : Set A) := by
  rw [coe_maximalFilterEquivOfStarAlgEquiv]
  change e.toEquiv a ∈ e.toEquiv '' (U : Set A) ↔ a ∈ (U : Set A)
  simp only [Set.mem_image_equiv, Equiv.symm_apply_apply]

theorem image_elementNormingSet_maximalFilterEquivOfStarAlgEquiv
    (e : A ≃⋆ₐ[ℂ] B) (a : A) :
    maximalFilterEquivOfStarAlgEquiv e '' elementNormingSet a = elementNormingSet (e a) := by
  ext V
  obtain ⟨U, rfl⟩ := (maximalFilterEquivOfStarAlgEquiv e).surjective V
  simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, mem_elementNormingSet,
    mem_maximalFilterEquivOfStarAlgEquiv_iff]

end MathlibAnnex.Analysis.CStarAlgebra
