/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.ExtremeDecomposition
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MaximalFilterKernel
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterComponents

/-!
# Actual cyclic representatives of maximal-filter components

An arbitrary maximal filter is realized in the already constructed cyclic
representation of an extreme dual functional.  Hence a prescribed closure
equivalence sends a whole coefficient family to a whole actual cyclic
coefficient family.  The target Hilbert space is the existing `CyclicSpace`;
it is not an existential package of unproved representation data.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- Every actual maximal filter has an actual cyclic irreducible coefficient
realization.  The two vectors are the fixed vectors in `NonUnitalFunctional`.
No arbitrary Hilbert-space existential or global choice of a spectrum is used. -/
theorem exists_cyclicRepresentation_coefficientMaximalBirkhoffJamesFilter_eq
    [Nontrivial A] (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :
    ∃ (f : StrongDual ℂ A) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ ∧
      ∃ hpi : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible,
        coefficientMaximalBirkhoffJamesFilter
          (NonUnitalFunctional.cyclicRepresentation f hf) hpi
          (NonUnitalFunctional.cyclicSourceVector f hf)
          (NonUnitalFunctional.cyclicTargetVector f hf)
          (NonUnitalFunctional.norm_cyclicSourceVector f hf)
          (NonUnitalFunctional.norm_cyclicTargetVector f hf) = U := by
  obtain ⟨f, hext, hker⟩ :=
    U.exists_mem_extremePoints_dual_closedBall_birkhoffJamesKernel_eq_ker
  have hn : ‖f‖ = 1 := norm_eq_one_of_mem_extremePoints_dual_closedBall hext
  have hf : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  let hpi := NonUnitalFunctional.isIrreducible_cyclicRepresentation f hf hext
  refine ⟨f, hf, hext, hpi, ?_⟩
  apply NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_injective ℂ A
  apply Subtype.ext
  change NormedSpace.birkhoffJamesKernel ℂ
      (coefficientMaximalBirkhoffJamesFilter
        (NonUnitalFunctional.cyclicRepresentation f hf) hpi
        (NonUnitalFunctional.cyclicSourceVector f hf)
        (NonUnitalFunctional.cyclicTargetVector f hf)
        (NonUnitalFunctional.norm_cyclicSourceVector f hf)
        (NonUnitalFunctional.norm_cyclicTargetVector f hf) : Set A) =
    NormedSpace.birkhoffJamesKernel ℂ (U : Set A)
  rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter, hker,
    NonUnitalFunctional.matrixCoefficient_cyclicRepresentation_of_norm_eq_one f hf hn]

/-- Every actual related component is the coefficient family of an explicitly
constructed irreducible cyclic representation. -/
theorem exists_cyclicRepresentation_component_eq_family
    [Nontrivial A] (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :
    ∃ (f : StrongDual ℂ A) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ ∧
      ∃ hpi : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible,
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component U =
          coefficientMaximalBirkhoffJamesFilterFamily
            (NonUnitalFunctional.cyclicRepresentation f hf) hpi := by
  obtain ⟨f, hf, hext, hpi, hU⟩ :=
    exists_cyclicRepresentation_coefficientMaximalBirkhoffJamesFilter_eq U
  refine ⟨f, hf, hext, hpi, ?_⟩
  rw [← hU]
  exact component_coefficientMaximalBirkhoffJamesFilter_eq_family
    (NonUnitalFunctional.cyclicRepresentation f hf) hpi
    (NonUnitalFunctional.cyclicSourceVector f hf)
    (NonUnitalFunctional.cyclicTargetVector f hf)
    (NonUnitalFunctional.norm_cyclicSourceVector f hf)
    (NonUnitalFunctional.norm_cyclicTargetVector f hf)

variable {B : Type v} [NonUnitalCStarAlgebra B]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The image family is recovered from the image of an actual coefficient
anchor using the same ambient equivalence.  Only raw join preservation is
used in this theorem. -/
theorem exists_cyclicRepresentation_image_family_eq
    [Nontrivial B]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h) :
    ∃ (f : StrongDual ℂ B) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ B) 1).extremePoints ℝ ∧
      ∃ hrho : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible,
        h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
          coefficientMaximalBirkhoffJamesFilterFamily
            (NonUnitalFunctional.cyclicRepresentation f hf) hrho := by
  let : Nontrivial A := by
    obtain ⟨a, ha⟩ := hpi.1
    refine ⟨⟨a, 0, ?_⟩⟩
    intro ha0
    exact ha (by rw [ha0, map_zero])
  obtain ⟨U, xi, eta, hxi, heta, hU⟩ :=
    coefficientMaximalBirkhoffJamesFilterFamily_nonempty pi hpi
  obtain ⟨f, hf, hext, hrho, hV⟩ :=
    exists_cyclicRepresentation_coefficientMaximalBirkhoffJamesFilter_eq (h U)
  refine ⟨f, hf, hext, hrho, ?_⟩
  let e : ClosureSpace.Homeomorph
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ B) :=
    ClosureSpace.Homeomorph.ofImageClosure _ _ h hj
  have himage := e.toFiniteHomeomorph.image_component U
  change h '' (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component U =
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ B).component (h U) at himage
  have hsource : (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component U =
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
    rw [← hU]
    exact component_coefficientMaximalBirkhoffJamesFilter_eq_family pi hpi xi eta hxi heta
  rw [hsource, ← hV,
    component_coefficientMaximalBirkhoffJamesFilter_eq_family] at himage
  exact himage

/-- An actual image-family equality gives the reverse equality for the same
inverse. This is used for the inverse local-form consumer. -/
theorem symm_image_coefficientMaximalBirkhoffJamesFilterFamily
    {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    h.symm '' coefficientMaximalBirkhoffJamesFilterFamily rho hrho =
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
  rw [← hfamily, Set.image_image]
  simp

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
