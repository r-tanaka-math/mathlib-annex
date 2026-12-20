/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProjectiveSpan
import MathlibAnnex.Analysis.InnerProductSpace.ConjLinearIsometry
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic

/-!
# The finite coefficient obstruction to mixed unitary types

The three-point witness is computed in the original algebra. Finite relations
are transferred to all bounded operators by the existing irreducible WOT
relation theorem before rank-one operators are tested. Thus no coordinate
change is asserted to preserve the original algebra or its represented range.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z i

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The fixed finite-relation provider transfers membership in a finite span,
including empty, repeated, or dependent families. -/
theorem matrixCoefficient_mem_span_range_iff_operator
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    {ι : Type i} [Finite ι] (x y : ι → H) (z w : H) :
    matrixCoefficient pi z w ∈
        Submodule.span ℂ (Set.range fun j => matrixCoefficient pi (x j) (y j)) ↔
      InnerProductSpace.matrixCoefficient ℂ z w ∈
        Submodule.span ℂ (Set.range fun j =>
          InnerProductSpace.matrixCoefficient ℂ (x j) (y j)) := by
  classical
  letI := Fintype.ofFinite ι
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  simpa only [eq_comm] using matrixCoefficient_eq_sum_smul_iff_operator pi hpi x y z w c

/-- Four coefficients of a two by two orthonormal compression are independent
even when the original irreducible algebra contains no rank-one operators. -/
theorem linearIndependent_matrixCoefficient_orthonormal_pair
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (x y : Fin 2 → H) (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    LinearIndependent ℂ (fun j : Fin 2 × Fin 2 => matrixCoefficient pi (x j.2) (y j.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hzero := (matrixCoefficient_eq_sum_smul_iff_operator pi hpi
    (fun k : Fin 2 × Fin 2 => x k.2) (fun k => y k.1) 0 0 c).mp
      (by simpa only [matrixCoefficient_zero_left] using hc.symm)
  have htest := congrArg
    (fun f : (H →L[ℂ] H) →L[ℂ] ℂ =>
      f (InnerProductSpace.rankOne ℂ (y j.1) (x j.2))) hzero
  rcases j with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
   simpa [hx.1, hy.1, InnerProductSpace.matrixCoefficient_apply_rankOne,
    orthonormal_iff_ite.mp hx, orthonormal_iff_ite.mp hy,
    Fintype.sum_prod_type] using htest.symm

/-- Any affine combination with leading coefficient one is nonzero on an
orthonormal two-frame. This includes the real and imaginary witnesses below. -/
theorem orthonormal_pair_add_smul_ne_zero
    (x : Fin 2 → H) (hx : Orthonormal ℂ x) (c : ℂ) :
    x 0 + c • x 1 ≠ 0 := by
  intro heq
  have h := congrArg (fun z => inner ℂ (x 0) z) heq
  simpa [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp hx, hx.ne_zero] using h

/-- The source witness lies in the span of the two diagonal coefficients and
the all-ones coefficient. Complex conjugation is in the second vector slot. -/
theorem matrixCoefficient_imaginary_witness_mem_span
    (pi : NonUnitalCStarRepresentation A H) (x y : Fin 2 → H) :
    matrixCoefficient pi (x 0 + Complex.I • x 1) (y 0 - Complex.I • y 1) ∈
      Submodule.span ℂ (Set.range fun j : Fin 3 =>
        matrixCoefficient pi (![x 0, x 1, x 0 + x 1] j)
          (![y 0, y 1, y 0 + y 1] j)) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).2
  refine ⟨![1 - Complex.I, -1 - Complex.I, Complex.I], ?_⟩
  ext a
  simp [Fin.sum_univ_three, matrixCoefficient_apply, map_add, map_smul,
    inner_add_left, inner_add_right, inner_sub_left, inner_smul_left,
    inner_smul_right, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Equal nonreal phases in the two vector slots give a coefficient outside
the three-point span. The separating operator is used only after finite WOT
relation transfer. -/
theorem matrixCoefficient_same_phase_not_mem_span
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (x y : Fin 2 → H) (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y)
    (c : ℂ) (hc : c ≠ star c) :
    matrixCoefficient pi (x 0 + c • x 1) (y 0 + c • y 1) ∉
      Submodule.span ℂ (Set.range fun j : Fin 3 =>
        matrixCoefficient pi (![x 0, x 1, x 0 + x 1] j)
          (![y 0, y 1, y 0 + y 1] j)) := by
  intro hmem
  have hop := (matrixCoefficient_mem_span_range_iff_operator pi hpi
    ![x 0, x 1, x 0 + x 1] ![y 0, y 1, y 0 + y 1]
    (x 0 + c • x 1) (y 0 + c • y 1)).1 hmem
  let T : H →L[ℂ] H :=
    InnerProductSpace.rankOne ℂ (y 0) (x 1) - InnerProductSpace.rankOne ℂ (y 1) (x 0)
  let ev : ((H →L[ℂ] H) →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f T
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hspan : Submodule.span ℂ (Set.range fun j : Fin 3 =>
      InnerProductSpace.matrixCoefficient ℂ (![x 0, x 1, x 0 + x 1] j)
        (![y 0, y 1, y 0 + y 1] j)) ≤ ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change InnerProductSpace.matrixCoefficient ℂ
      (![x 0, x 1, x 0 + x 1] j) (![y 0, y 1, y 0 + y 1] j) T = 0
    fin_cases j <;>
      simp [T, InnerProductSpace.matrixCoefficient_apply, InnerProductSpace.rankOne_apply,
        inner_add_left, inner_add_right, inner_sub_right, inner_smul_right,
        orthonormal_iff_ite.mp hx, orthonormal_iff_ite.mp hy, hx.1, hy.1, sub_eq_add_neg]
  have hzero := hspan hop
  change InnerProductSpace.matrixCoefficient ℂ (x 0 + c • x 1) (y 0 + c • y 1) T = 0 at hzero
  have hval : InnerProductSpace.matrixCoefficient ℂ
      (x 0 + c • x 1) (y 0 + c • y 1) T = c - star c := by
    simp [T, InnerProductSpace.matrixCoefficient_apply, InnerProductSpace.rankOne_apply,
      inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp hx, orthonormal_iff_ite.mp hy, hx.1, hy.1, sub_eq_add_neg]
  exact hc (sub_eq_zero.mp (hval.symm.trans hzero))

variable {B : Type w} [NonUnitalCStarAlgebra B]
  {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Raw join preservation carries a finite coefficient relation between the
actual prescribed points. Normalization changes no kernel. -/
theorem matrixCoefficient_mem_span_of_maps_coefficientFilterPoints
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    {ι : Type i} [Finite ι]
    (x y : ι → H) (z w : H) (X Y : ι → K) (Z W : K)
    (hx : ∀ j, x j ≠ 0) (hy : ∀ j, y j ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hX : ∀ j, X j ≠ 0) (hY : ∀ j, Y j ≠ 0) (hZ : Z ≠ 0) (hW : W ≠ 0)
    (hp : ∀ j, h (coefficientFilterPoint pi hpi (x j) (y j) (hx j) (hy j)).val =
      (coefficientFilterPoint rho hrho (X j) (Y j) (hX j) (hY j)).val)
    (hq : h (coefficientFilterPoint pi hpi z w hz hw).val =
      (coefficientFilterPoint rho hrho Z W hZ hW).val)
    (hm : matrixCoefficient pi z w ∈
      Submodule.span ℂ (Set.range fun j => matrixCoefficient pi (x j) (y j))) :
    matrixCoefficient rho Z W ∈
      Submodule.span ℂ (Set.range fun j => matrixCoefficient rho (X j) (Y j)) := by
  apply (mem_joinClosure_range_coefficientFilterPoint_iff_mem_span rho hrho
    X Y Z W hX hY hZ hW).1
  have hm' := (mem_joinClosure_range_coefficientFilterPoint_iff_mem_span pi hpi
    x y z w hx hy hz hw).2 hm
  have himage : h '' (Set.range fun j =>
      (coefficientFilterPoint pi hpi (x j) (y j) (hx j) (hy j)).val) =
      Set.range fun j => (coefficientFilterPoint rho hrho (X j) (Y j) (hX j) (hY j)).val := by
    rw [← Set.range_comp]
    congr 1
    funext j
    exact hp j
  rw [← himage, ← hj, ← hq]
  exact ⟨_, hm', rfl⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
