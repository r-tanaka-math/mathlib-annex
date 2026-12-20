/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientTypeRigidity

/-!
# Mixed-type Wigner realizations contradict the actual raw join closure

The witness has three coefficient points, obtained from `e₀`, `e₁`, and
`e₀+e₁`. Its fourth coefficient uses `e₀+i e₁` and `e₀-i e₁`. A mixed pair of
linear and conjugate-linear realizations sends both phases to the same
nonreal phase. The finite span relation is transferred through the specified
maximal-filter equivalence before the existing operator-level separator is
used. No change of coordinates is asserted to preserve the represented algebra.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z t

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {B : Type v} [NonUnitalCStarAlgebra B]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem three_point_witness_ne_zero
    {E : Type t} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : Fin 2 → E) (hx : Orthonormal ℂ x) (j : Fin 3) :
    (![x 0, x 1, x 0 + x 1] j) ≠ 0 := by
  fin_cases j
  · exact hx.ne_zero 0
  · exact hx.ne_zero 1
  · have step (c : ℂ) : x 0 + c • x 1 ≠ 0 := by
      intro heq
      have h := congrArg (fun z => inner ℂ (x 0) z) heq
      simpa [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp hx, hx.ne_zero] using h
    change x 0 + x 1 ≠ 0
    simpa only [one_smul] using step (1 : ℂ)

private theorem orthonormal_conj_image
    (U : H ≃ₗᵢ⋆[ℂ] K) (x : Fin 2 → H) (hx : Orthonormal ℂ x) :
    Orthonormal ℂ (fun j => U (x j)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [U.inner_map_map_conj, orthonormal_iff_ite.mp hx i j]
  split_ifs <;> simp only [star_one, star_zero]

variable [CompleteSpace H] [CompleteSpace K]

private theorem mixed_witness_contradiction
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (e : Fin 2 → H) (he : Orthonormal ℂ e)
    (X Y : Fin 2 → K) (hX : Orthonormal ℂ X) (hY : Orthonormal ℂ Y)
    (c : ℂ) (hc : c ≠ star c)
    (hp : ∀ (j : Fin 3) (hx : ![e 0, e 1, e 0 + e 1] j ≠ 0)
        (hy : ![e 0, e 1, e 0 + e 1] j ≠ 0),
      h (coefficientFilterPoint pi hpi (![e 0, e 1, e 0 + e 1] j)
        (![e 0, e 1, e 0 + e 1] j) hx hy).val =
      (coefficientFilterPoint rho hrho (![X 0, X 1, X 0 + X 1] j)
        (![Y 0, Y 1, Y 0 + Y 1] j)
        (three_point_witness_ne_zero X hX j) (three_point_witness_ne_zero Y hY j)).val)
    (hq : ∀ (hz : e 0 + Complex.I • e 1 ≠ 0) (hw : e 0 - Complex.I • e 1 ≠ 0),
      h (coefficientFilterPoint pi hpi (e 0 + Complex.I • e 1)
        (e 0 - Complex.I • e 1) hz hw).val =
      (coefficientFilterPoint rho hrho (X 0 + c • X 1) (Y 0 + c • Y 1)
        (orthonormal_pair_add_smul_ne_zero X hX c)
        (orthonormal_pair_add_smul_ne_zero Y hY c)).val) : False := by
  have hz : e 0 + Complex.I • e 1 ≠ 0 :=
    orthonormal_pair_add_smul_ne_zero e he Complex.I
  have hw : e 0 - Complex.I • e 1 ≠ 0 := by
    simpa only [sub_eq_add_neg, neg_smul] using
      orthonormal_pair_add_smul_ne_zero e he (-Complex.I)
  apply matrixCoefficient_same_phase_not_mem_span rho hrho X Y hX hY c hc
  exact matrixCoefficient_mem_span_of_maps_coefficientFilterPoints pi hpi rho hrho h hj
    ![e 0, e 1, e 0 + e 1] ![e 0, e 1, e 0 + e 1]
    (e 0 + Complex.I • e 1) (e 0 - Complex.I • e 1)
    ![X 0, X 1, X 0 + X 1] ![Y 0, Y 1, Y 0 + Y 1]
    (X 0 + c • X 1) (Y 0 + c • Y 1)
    (three_point_witness_ne_zero e he) (three_point_witness_ne_zero e he) hz hw
    (three_point_witness_ne_zero X hX) (three_point_witness_ne_zero Y hY)
    (orthonormal_pair_add_smul_ne_zero X hX c)
    (orthonormal_pair_add_smul_ne_zero Y hY c)
    (fun j => hp j _ _) (hq hz hw)
    (matrixCoefficient_imaginary_witness_mem_span pi e e)

/- The four public specializations below retain the same given `h` and `hj`.
They require only its actual coefficient-filter evaluation, not any statement
that the associated coordinate changes preserve the algebra. -/

/-- A direct linear/conjugate-linear pair forces the forbidden common phase `i`. -/
theorem not_linear_conj_coefficientFilterPoint_action
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (e : Fin 2 → H) (he : Orthonormal ℂ e)
    (U : H ≃ₗᵢ[ℂ] K) (V : H ≃ₗᵢ⋆[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : x ≠ 0) (hy : y ≠ 0),
      h (coefficientFilterPoint pi hpi x y hx hy).val =
        (coefficientFilterPoint rho hrho (U x) (V y)
          (by simpa only [map_zero] using U.injective.ne hx)
          (by simpa only [map_zero] using V.injective.ne hy)).val) : False := by
  have hU : Orthonormal ℂ (fun j => U (e j)) := he.comp_linearIsometryEquiv U
  have hV : Orthonormal ℂ (fun j => V (e j)) := orthonormal_conj_image V e he
  apply mixed_witness_contradiction pi hpi rho hrho h hj e he
    (fun j => U (e j)) (fun j => V (e j)) hU hV Complex.I
  · intro hc
    have hi := congrArg Complex.im hc
    norm_num [Complex.star_def] at hi
  · intro j hx hy
    fin_cases j <;> simpa [map_add] using hpoint _ _ hx hy
  · intro hz hw
    simpa [map_add, map_sub, map_smul, map_smulₛₗ, Complex.conj_I, sub_eq_add_neg] using
      hpoint (e 0 + Complex.I • e 1) (e 0 - Complex.I • e 1) hz hw

/-- A direct conjugate-linear/linear pair forces the forbidden common phase `-i`. -/
theorem not_conj_linear_coefficientFilterPoint_action
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (e : Fin 2 → H) (he : Orthonormal ℂ e)
    (U : H ≃ₗᵢ⋆[ℂ] K) (V : H ≃ₗᵢ[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : x ≠ 0) (hy : y ≠ 0),
      h (coefficientFilterPoint pi hpi x y hx hy).val =
        (coefficientFilterPoint rho hrho (U x) (V y)
          (by simpa only [map_zero] using U.injective.ne hx)
          (by simpa only [map_zero] using V.injective.ne hy)).val) : False := by
  have hU : Orthonormal ℂ (fun j => U (e j)) := orthonormal_conj_image U e he
  have hV : Orthonormal ℂ (fun j => V (e j)) := he.comp_linearIsometryEquiv V
  apply mixed_witness_contradiction pi hpi rho hrho h hj e he
    (fun j => U (e j)) (fun j => V (e j)) hU hV (-Complex.I)
  · intro hc
    have hi := congrArg Complex.im hc
    norm_num [Complex.star_def] at hi
  · intro j hx hy
    fin_cases j <;> simpa [map_add] using hpoint _ _ hx hy
  · intro hz hw
    simpa [map_add, map_sub, map_smul, map_smulₛₗ, Complex.conj_I, sub_eq_add_neg] using
      hpoint (e 0 + Complex.I • e 1) (e 0 - Complex.I • e 1) hz hw

/-- A swapped linear/conjugate-linear pair forces the forbidden common phase `-i`. -/
theorem not_linear_conj_coefficientFilterPoint_action_swapped
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (e : Fin 2 → H) (he : Orthonormal ℂ e)
    (U : H ≃ₗᵢ[ℂ] K) (V : H ≃ₗᵢ⋆[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : x ≠ 0) (hy : y ≠ 0),
      h (coefficientFilterPoint pi hpi x y hx hy).val =
        (coefficientFilterPoint rho hrho (U y) (V x)
          (by simpa only [map_zero] using U.injective.ne hy)
          (by simpa only [map_zero] using V.injective.ne hx)).val) : False := by
  have hU : Orthonormal ℂ (fun j => U (e j)) := he.comp_linearIsometryEquiv U
  have hV : Orthonormal ℂ (fun j => V (e j)) := orthonormal_conj_image V e he
  apply mixed_witness_contradiction pi hpi rho hrho h hj e he
    (fun j => U (e j)) (fun j => V (e j)) hU hV (-Complex.I)
  · intro hc
    have hi := congrArg Complex.im hc
    norm_num [Complex.star_def] at hi
  · intro j hx hy
    fin_cases j <;> simpa [map_add] using hpoint _ _ hx hy
  · intro hz hw
    simpa [map_add, map_sub, map_smul, map_smulₛₗ, Complex.conj_I, sub_eq_add_neg] using
      hpoint (e 0 + Complex.I • e 1) (e 0 - Complex.I • e 1) hz hw

/-- A swapped conjugate-linear/linear pair forces the forbidden common phase `i`. -/
theorem not_conj_linear_coefficientFilterPoint_action_swapped
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (e : Fin 2 → H) (he : Orthonormal ℂ e)
    (U : H ≃ₗᵢ⋆[ℂ] K) (V : H ≃ₗᵢ[ℂ] K)
    (hpoint : ∀ (x y : H) (hx : x ≠ 0) (hy : y ≠ 0),
      h (coefficientFilterPoint pi hpi x y hx hy).val =
        (coefficientFilterPoint rho hrho (U y) (V x)
          (by simpa only [map_zero] using U.injective.ne hy)
          (by simpa only [map_zero] using V.injective.ne hx)).val) : False := by
  have hU : Orthonormal ℂ (fun j => U (e j)) := orthonormal_conj_image U e he
  have hV : Orthonormal ℂ (fun j => V (e j)) := he.comp_linearIsometryEquiv V
  apply mixed_witness_contradiction pi hpi rho hrho h hj e he
    (fun j => U (e j)) (fun j => V (e j)) hU hV Complex.I
  · intro hc
    have hi := congrArg Complex.im hc
    norm_num [Complex.star_def] at hi
  · intro j hx hy
    fin_cases j <;> simpa [map_add] using hpoint _ _ hx hy
  · intro hz hw
    simpa [map_add, map_sub, map_smul, map_smulₛₗ, Complex.conj_I, sub_eq_add_neg] using
      hpoint (e 0 + Complex.I • e 1) (e 0 - Complex.I • e 1) hz hw

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
