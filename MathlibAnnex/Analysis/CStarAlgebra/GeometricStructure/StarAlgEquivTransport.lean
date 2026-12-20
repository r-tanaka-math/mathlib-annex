/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.StarAlgEquiv
import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterLifting

/-! # Actual maximal-filter transport under nonunital-compatible star isomorphisms -/

set_option autoImplicit false
noncomputable section
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v
variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- This is the existing actual-image construction applied to the star-algebra
equivalence; it uses the same map and its actual inverse. -/
def maximalFilterEquivOfStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B :=
  NormedSpace.MaximalBirkhoffJamesFilter.equivOfBirkhoffJames e.toEquiv
    (birkhoffJamesOrthogonal_starAlgEquiv_iff e)

@[simp] theorem coe_maximalFilterEquivOfStarAlgEquiv
    (e : A ≃⋆ₐ[ℂ] B) (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :
    (maximalFilterEquivOfStarAlgEquiv e U : Set B) = e '' (U : Set A) := rfl

@[simp] theorem coe_maximalFilterEquivOfStarAlgEquiv_symm
    (e : A ≃⋆ₐ[ℂ] B) (V : NormedSpace.MaximalBirkhoffJamesFilter ℂ B) :
    ((maximalFilterEquivOfStarAlgEquiv e).symm V : Set A) =
      e.symm '' (V : Set B) := rfl

theorem preservesClosures_maximalFilterEquivOfStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures
      (maximalFilterEquivOfStarAlgEquiv e) :=
  NormedSpace.MaximalBirkhoffJamesFilter.preservesClosures_equivOfBirkhoffJames
    e.toEquiv (birkhoffJamesOrthogonal_starAlgEquiv_iff e)

theorem image_meetClosure_maximalFilterEquivOfStarAlgEquiv
    (e : A ≃⋆ₐ[ℂ] B) (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
    maximalFilterEquivOfStarAlgEquiv e ''
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B
        (maximalFilterEquivOfStarAlgEquiv e '' S) :=
  (preservesClosures_maximalFilterEquivOfStarAlgEquiv e).2 S

theorem image_joinClosure_maximalFilterEquivOfStarAlgEquiv
    (e : A ≃⋆ₐ[ℂ] B) (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
    maximalFilterEquivOfStarAlgEquiv e ''
        NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A S =
      NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B
        (maximalFilterEquivOfStarAlgEquiv e '' S) :=
  (preservesClosures_maximalFilterEquivOfStarAlgEquiv e).1 S

end MathlibAnnex.Analysis.CStarAlgebra
