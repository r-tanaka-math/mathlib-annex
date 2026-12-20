/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/

import MathlibAnnex.Analysis.CStarAlgebra.ExactInterpolation
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.MatrixCoefficientSeparation
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.UnitaryTranslate
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.Representation
import MathlibAnnex.Analysis.CStarAlgebra.Representation.Adapters
import MathlibAnnex.Analysis.CStarAlgebra.TwoSidedInterpolation

/-!
# Sharp two-sided interpolation in a nonunital C-star algebra

The sharp unital theorem supplies an element `z` of the unitization. Positive
exact interpolation in the original algebra supplies a contraction `e` fixing
`E + T*(E)`. The product `unitizationLeftMul z e` belongs to the original algebra,
has norm at most `‖T‖`, and interpolates both `T` and its adjoint on `E`.

The local order on the algebra and nontriviality of the representation space
are derived inside the proof. The public statements require neither an order
on the algebra nor a separate nontriviality assumption on the Hilbert space.
-/

set_option autoImplicit false

open scoped CStarAlgebra ComplexOrder

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A single element of the original, possibly nonunital algebra interpolates
an operator and its adjoint on a finite-dimensional subspace, with sharp norm bound. -/
theorem exists_norm_le_and_both_eq_on
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (T : H →L[ℂ] H) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ ∧
      (∀ x : H, x ∈ E → pi a x = T x) ∧
      (∀ x : H, x ∈ E → pi (star a) x = (star T) x) := by
  classical
  let : Nontrivial H := pi.nontrivial_of_isNonzero hpi.1
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  -- pass from the nonunital irreducibility predicate to the unital one.
  have hunit : StarAlgHom.IsIrreducible pi.unitization :=
    Representation.isIrreducible_starAlgHom pi.unitization
      (isIrreducible_unitization pi hpi)
  -- the sharp witness in the unitization, with both action identities.
  obtain ⟨z, hznorm, hzforward, hzadjoint⟩ :=
    MathlibAnnex.Analysis.CStarAlgebra.exists_norm_le_and_both_eq_on
      pi.unitization hunit E T
  -- enlarge E by the adjoint image, retaining finite dimensionality.
  let F : Submodule ℂ H := finiteReduction E (star T)
  let : FiniteDimensional ℂ F := instFiniteDimensionalFiniteReduction E (star T)
  have hEF : E ≤ F := by
    change E ≤ E ⊔ E.map (star T).toLinearMap
    exact le_sup_left
  have hTF (x : H) (hx : x ∈ E) : (star T) x ∈ F := by
    exact (show E.map (star T).toLinearMap ≤ F from le_sup_right) ⟨x, hx, rfl⟩
  -- a positive contraction in A fixes the entire enlarged subspace.
  have hId_nonneg : (0 : H →L[ℂ] H) ≤ 1 := by
    simpa only [star_one, mul_one] using
      (star_mul_self_nonneg (1 : H →L[ℂ] H))
  have hId_norm : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  obtain ⟨e, he0, henorm, heaction⟩ :=
    exists_nonneg_norm_le_eq_on_of_isIrreducible
      pi hpi F 1 hId_nonneg 1 zero_le_one hId_norm
  have hefix (x : H) (hx : x ∈ F) : pi e x = x := heaction x hx
  have heSelf : IsSelfAdjoint e := IsSelfAdjoint.of_nonneg he0
  -- multiply in the ideal A, and use the general product norm bound.
  let a : A := unitizationLeftMul z e
  have hanorm : ‖a‖ ≤ ‖T‖ := by
    calc
      ‖a‖ = ‖(a : Unitization ℂ A)‖ := (Unitization.norm_inr (𝕜 := ℂ) a).symm
      _ = ‖z * (e : Unitization ℂ A)‖ := by
        change ‖(unitizationLeftMul z e : Unitization ℂ A)‖ = _
        rw [inr_unitizationLeftMul]
      _ ≤ ‖z‖ * ‖(e : Unitization ℂ A)‖ := norm_mul_le _ _
      _ = ‖z‖ * ‖e‖ := by rw [Unitization.norm_inr]
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left henorm (norm_nonneg z)
      _ = ‖z‖ := mul_one _
      _ ≤ ‖T‖ := hznorm
  have hmap : pi a = pi.unitization z * pi e := map_unitizationLeftMul pi z e
  refine ⟨a, hanorm, ?_, ?_⟩
  · -- e fixes E before z acts.
    intro x hx
    rw [hmap]
    change pi.unitization z (pi e x) = T x
    rw [hefix x (hEF hx)]
    exact hzforward x hx
  · -- the reversed product uses that e fixes T*(E).
    intro x hx
    have hmapstar : pi (star a) = pi e * pi.unitization (star z) := by
      calc
        pi (star a) = star (pi a) := map_star pi a
        _ = star (pi.unitization z * pi e) := congrArg star hmap
        _ = star (pi e) * star (pi.unitization z) := star_mul _ _
        _ = pi e * pi.unitization (star z) := by
          rw [(heSelf.map pi).star_eq, map_star]
    rw [hmapstar]
    change pi e (pi.unitization (star z) x) = (star T) x
    rw [hzadjoint x hx]
    exact hefix ((star T) x) (hTF x hx)

/-- Forward-only sharp interpolation, obtained by projecting the two-sided conclusion. -/
theorem exists_norm_le_and_eq_on
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (T : H →L[ℂ] H) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  -- no new interpolation argument or norm loss.
  obtain ⟨a, ha, hf, _⟩ := exists_norm_le_and_both_eq_on pi hpi E T
  exact ⟨a, ha, hf⟩

/-- Finite-family sharp interpolation in the original algebra, including empty
families and zero operators. Only the span of the family is finite dimensional. -/
theorem exists_norm_le_and_both_eq_family
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    {I : Type w} [Fintype I] (xi : I → H) (T : H →L[ℂ] H) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ ∧
      (∀ i, pi a (xi i) = T (xi i)) ∧
      (∀ i, pi (star a) (xi i) = (star T) (xi i)) := by
  classical
  -- apply the main theorem to the finite span of the range.
  let s : Finset H := Finset.univ.image xi
  let E : Submodule ℂ H := Submodule.span ℂ (s : Set H)
  let : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  have hxi (i : I) : xi i ∈ E := by
    apply Submodule.subset_span
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨a, ha, hf, hs⟩ := exists_norm_le_and_both_eq_on pi hpi E T
  exact ⟨a, ha, fun i => hf (xi i) (hxi i), fun i => hs (xi i) (hxi i)⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
