/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/

import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CyclicFilterComponents
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterProjectivization

/-!
# The actual component index and its same-map transport

The index is the quotient of the existing actual maximal-filter carrier by the
existing `componentSetoid`. No ideal or primitive-spectrum carrier is substituted.
Its representative spaces are the existing cyclic spaces of extreme functionals;
their universes are inherited from the corresponding algebra.
-/


set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z
variable (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- The existing actual component quotient, written directly in terms of its
verified setoid. It is not a quotient of representation kernels. -/
abbrev CoefficientComponentIndex : Type u :=
  Quotient (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).componentSetoid

def coefficientComponentIndexMk
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) : CoefficientComponentIndex A :=
  Quotient.mk _ U

/-- The actual subset represented by a component quotient element. -/
def coefficientComponentSet (q : CoefficientComponentIndex A) :
    Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :=
  {U | coefficientComponentIndexMk A U = q}

@[simp]
theorem coefficientComponentSet_mk (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :
    coefficientComponentSet A (coefficientComponentIndexMk A U) =
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component U := by
  ext V
  change Quotient.mk _ V = Quotient.mk _ U ↔
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).Related U V
  constructor
  · intro h
    exact ClosureSpace.related_symm _ (Quotient.exact h)
  · intro h
    exact Quotient.sound (ClosureSpace.related_symm _ h)

theorem coefficientComponentIndexMk_surjective :
    Function.Surjective (coefficientComponentIndexMk A) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro U
  exact ⟨U, rfl⟩

/-- Every actual quotient class has an actual irreducible cyclic realization. -/
theorem exists_cyclicRepresentation_coefficientComponentSet_eq_family
    (q : CoefficientComponentIndex A) :
    ∃ (f : StrongDual ℂ A) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ ∧
      ∃ hpi : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible,
        coefficientComponentSet A q = coefficientMaximalBirkhoffJamesFilterFamily
          (NonUnitalFunctional.cyclicRepresentation f hf) hpi := by
  obtain ⟨U, rfl⟩ := coefficientComponentIndexMk_surjective A q
  rw [coefficientComponentSet_mk]
  exact exists_cyclicRepresentation_component_eq_family U

/-- A selected actual cyclic representative of one actual quotient class. -/
structure CyclicCoefficientComponentData (q : CoefficientComponentIndex A) where
  functional : StrongDual ℂ A
  functional_ne_zero : functional ≠ 0
  functional_extreme :
    functional ∈ (Metric.closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ
  isIrreducible :
    (NonUnitalFunctional.cyclicRepresentation functional functional_ne_zero).IsIrreducible
  component_eq_family : coefficientComponentSet A q =
    coefficientMaximalBirkhoffJamesFilterFamily
      (NonUnitalFunctional.cyclicRepresentation functional functional_ne_zero) isIrreducible

/-- Choice is applied only after the actual realization theorem has been proved. -/
def cyclicCoefficientComponentData (q : CoefficientComponentIndex A) :
    CyclicCoefficientComponentData A q :=
  Classical.choice (by
    obtain ⟨f, hf, hext, hpi, hfamily⟩ :=
      exists_cyclicRepresentation_coefficientComponentSet_eq_family A q
    exact ⟨⟨f, hf, hext, hpi, hfamily⟩⟩)

variable {A}
variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B]

/-- The same ambient equivalence induces an equivalence of the actual component
quotients. Its inverse is induced by the same ambient inverse. -/
def coefficientComponentEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h) :
    CoefficientComponentIndex A ≃ CoefficientComponentIndex B := by
  let e : ClosureSpace.Homeomorph
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ B) :=
    ClosureSpace.Homeomorph.ofImageClosure _ _ h hj
  refine
    { toFun := Quotient.map h (fun U V hUV =>
        (e.toFiniteHomeomorph.related_iff U V).2 hUV)
      invFun := Quotient.map h.symm (fun U V hUV =>
        (e.symm.toFiniteHomeomorph.related_iff U V).2 hUV)
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    refine Quotient.inductionOn q ?_
    intro U
    exact congrArg (coefficientComponentIndexMk A) (h.symm_apply_apply U)
  · intro q
    refine Quotient.inductionOn q ?_
    intro V
    exact congrArg (coefficientComponentIndexMk B) (h.apply_symm_apply V)

@[simp]
theorem coefficientComponentEquiv_mk
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :
    coefficientComponentEquiv h hj (coefficientComponentIndexMk A U) =
      coefficientComponentIndexMk B (h U) := rfl

@[simp]
theorem coefficientComponentEquiv_symm_mk
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (V : NormedSpace.MaximalBirkhoffJamesFilter ℂ B) :
    (coefficientComponentEquiv h hj).symm (coefficientComponentIndexMk B V) =
      coefficientComponentIndexMk A (h.symm V) := rfl

/-- Actual component subsets are transported by the original ambient map. -/
theorem image_coefficientComponentSet
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (q : CoefficientComponentIndex A) :
    h '' coefficientComponentSet A q =
      coefficientComponentSet B (coefficientComponentEquiv h hj q) := by
  ext V
  constructor
  · rintro ⟨U, hU, rfl⟩
    change coefficientComponentIndexMk B (h U) = coefficientComponentEquiv h hj q
    rw [← coefficientComponentEquiv_mk, hU]
  · intro hV
    refine ⟨h.symm V, ?_, h.apply_symm_apply V⟩
    apply (coefficientComponentEquiv h hj).injective
    rw [coefficientComponentEquiv_mk, h.apply_symm_apply]
    exact hV

/-- The globally selected cyclic families lie over exactly the same component
bijection, so they can be passed directly to the fixed-representation supplier. -/
theorem image_selected_cyclic_coefficient_family
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (q : CoefficientComponentIndex A) :
    let s := cyclicCoefficientComponentData A q
    let t := cyclicCoefficientComponentData B (coefficientComponentEquiv h hj q)
    h '' coefficientMaximalBirkhoffJamesFilterFamily
        (NonUnitalFunctional.cyclicRepresentation s.functional s.functional_ne_zero) s.isIrreducible =
      coefficientMaximalBirkhoffJamesFilterFamily
        (NonUnitalFunctional.cyclicRepresentation t.functional t.functional_ne_zero) t.isIrreducible := by
  dsimp only
  rw [← (cyclicCoefficientComponentData A q).component_eq_family,
    image_coefficientComponentSet h hj q,
    (cyclicCoefficientComponentData B (coefficientComponentEquiv h hj q)).component_eq_family]

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Equality in the actual quotient matches the already proved unitary
equivalence criterion on irreducible coefficient anchors. -/
theorem coefficientComponentIndexMk_coefficient_eq_iff_unitaryEquivalent
    (pi : NonUnitalCStarRepresentation A H) (rho : NonUnitalCStarRepresentation A K)
    (hpi : pi.IsIrreducible) (hrho : rho.IsIrreducible)
    (x y : H) (z w : K) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    coefficientComponentIndexMk A (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientComponentIndexMk A (coefficientMaximalBirkhoffJamesFilter rho hrho z w hz hw) ↔
      pi.UnitaryEquivalent rho := by
  constructor
  · intro h
    exact (related_coefficientMaximalBirkhoffJamesFilter_iff_unitaryEquivalent
      pi rho hpi hrho x y z w hx hy hz hw).1 (Quotient.exact h)
  · intro h
    exact Quotient.sound ((related_coefficientMaximalBirkhoffJamesFilter_iff_unitaryEquivalent
      pi rho hpi hrho x y z w hx hy hz hw).2 h)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
