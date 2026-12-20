/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteMixedParity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The finite-product BJ lifting criterion, including scalar corrections

For every actual locally implemented finite-block action, the following are
equivalent: a complex BJ lifting; a bijective kernel lift preserving complex BJ
forward; a complex-linear or conjugate-linear isometric kernel and filter lift;
and constant parity on the noncommutative blocks. Scalar blocks impose no
parity condition: changing their ruling bit preserves the same actual ray
and maximal-filter action, while choosing the desired global scalar type.

This file proves the criterion on explicit finite operator products. Applying
it to an arbitrary finite-dimensional C⋆-algebra also requires a decomposition
and extraction of the local data for the given closure equivalence; no such
supplier is silently inserted as an assumption here.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization BigOperators

universe i j

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

/-- A one-dimensional operator block has only one projective ray. -/
theorem subsingleton_ray_Hilbert_one : Subsingleton (ℙ ℂ (Hilbert 1)) := by
  constructor
  intro p q
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy =>
      have hy0 : y 0 ≠ 0 := by
        intro hz
        apply hy
        ext a
        fin_cases a
        exact hz
      apply (Projectivization.mk_eq_mk_iff' ℂ x y hx hy).2
      refine ⟨x 0 / y 0, ?_⟩
      ext a
      fin_cases a
      change (x 0 / y 0) * y 0 = x 0
      exact div_mul_cancel₀ _ hy0

private theorem subsingleton_ray_of_size_lt_two (n : ℕ) [NeZero n] (hn : n < 2) :
    Subsingleton (ℙ ℂ (Hilbert n)) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hn1 : n = 1 := by omega
  subst n
  exact subsingleton_ray_Hilbert_one

variable {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
  (m : ι → ℕ) (n : κ → ℕ) [∀ a, NeZero (m a)] [∀ b, NeZero (n b)]
  (s : ι ≃ κ)
  (d : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))))

/-- Adjust only scalar blocks to one requested parity. -/
def scalarAdjustedData (b : Bool) (a : ι) :
    LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))) :=
  if 2 ≤ m a then d a else (d a).withParity b

theorem scalarAdjustedData_rayAction (b : Bool) (a : ι) :
    (scalarAdjustedData m n s d b a).rayAction = (d a).rayAction := by
  unfold scalarAdjustedData
  split_ifs with ha
  · rfl
  · letI := subsingleton_ray_of_size_lt_two (m a) (lt_of_not_ge ha)
    exact (d a).rayAction_withParity_of_subsingleton b

theorem scalarAdjustedData_parity (b : Bool)
    (h : ∀ a, 2 ≤ m a → (d a).parity = b) (a : ι) :
    (scalarAdjustedData m n s d b a).parity = b := by
  unfold scalarAdjustedData
  split_ifs with ha
  · exact h a ha
  · exact (d a).parity_withParity b

/-- Pairwise agreement on the noncommutative blocks includes the vacuous case
when every block is scalar, in which case the chosen common parity is even. -/
theorem exists_scalar_adjustment_of_constant_noncommutative_parity
    (h : ∀ a b, 2 ≤ m a → 2 ≤ m b → (d a).parity = (d b).parity) :
    ∃ (b : Bool)
      (e : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a)))),
      (∀ a, (e a).rayAction = (d a).rayAction) ∧ ∀ a, (e a).parity = b := by
  by_cases hnc : ∃ a, 2 ≤ m a
  · obtain ⟨a₀, ha₀⟩ := hnc
    refine ⟨(d a₀).parity, scalarAdjustedData m n s d (d a₀).parity,
      scalarAdjustedData_rayAction m n s d _, ?_⟩
    exact scalarAdjustedData_parity m n s d _ (fun a ha => h a a₀ ha ha₀)
  · refine ⟨false, scalarAdjustedData m n s d false,
      scalarAdjustedData_rayAction m n s d false, ?_⟩
    exact scalarAdjustedData_parity m n s d false
      (fun a ha => False.elim (hnc ⟨a, ha⟩))

/-- The semilinear isometry alternatives, with literal kernel and filter
images for the same prescribed actual maximal-filter equivalence. -/
def HasSemilinearIsometricLifting : Prop :=
  (∃ S : ProductAlgebra m ≃ₗᵢ[ℂ] ProductAlgebra n,
    IsKernelLifting (productFilterAction m n s d) S.toEquiv ∧
      IsFilterLifting (productFilterAction m n s d) S.toEquiv) ∨
  (∃ S : ProductAlgebra m ≃ₗᵢ⋆[ℂ] ProductAlgebra n,
    IsKernelLifting (productFilterAction m n s d) S.toEquiv ∧
      IsFilterLifting (productFilterAction m n s d) S.toEquiv)

theorem hasSemilinearIsometricLifting_of_constant_noncommutative_parity
    (h : ∀ a b, 2 ≤ m a → 2 ≤ m b → (d a).parity = (d b).parity) :
    HasSemilinearIsometricLifting m n s d := by
  obtain ⟨b, e, he, hb⟩ :=
    exists_scalar_adjustment_of_constant_noncommutative_parity m n s d h
  have haction : productFilterAction m n s e = productFilterAction m n s d :=
    productFilterAction_eq_of_rayAction_eq m n s e d he
  cases b
  · left
    refine ⟨assembleComplex m n s e hb, ?_, ?_⟩
    · rw [← haction]
      exact (assembleComplex_isBirkhoffJamesLifting m n s e hb).1
    · rw [← haction]
      exact (assembleComplex_isBirkhoffJamesLifting m n s e hb).isFilterLifting
  · right
    refine ⟨assembleConjugate m n s e hb, ?_, ?_⟩
    · rw [← haction]
      exact (assembleConjugate_isBirkhoffJamesLifting m n s e hb).1
    · rw [← haction]
      exact (assembleConjugate_isBirkhoffJamesLifting m n s e hb).isFilterLifting

theorem exists_birkhoffJamesLifting_of_hasSemilinearIsometricLifting
    (h : HasSemilinearIsometricLifting m n s d) :
    ∃ T : ProductAlgebra m ≃ ProductAlgebra n,
      IsBirkhoffJamesLifting (productFilterAction m n s d) T := by
  rcases h with ⟨S, hK, -⟩ | ⟨S, hK, -⟩
  · exact ⟨S.toEquiv, hK, fun x y => S.birkhoffJamesOrthogonal_map_iff x y⟩
  · exact ⟨S.toEquiv, hK, fun x y => S.birkhoffJamesOrthogonal_map_conj_iff x y⟩

/-- The forward-only formulation already has exactly the parity obstruction. -/
theorem exists_forward_kernel_lifting_iff_constant_noncommutative_parity :
    (∃ T : ProductAlgebra m ≃ ProductAlgebra n,
      IsKernelLifting (productFilterAction m n s d) T ∧
      (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
        BirkhoffJamesOrthogonal ℂ (T x) (T y))) ↔
      (∀ a b, 2 ≤ m a → 2 ≤ m b → (d a).parity = (d b).parity) := by
  constructor
  · rintro ⟨T, hT, hBJ⟩
    exact noncommutative_parities_equal_of_forward_kernel_lifting m n s d T hT hBJ
  · intro h
    obtain ⟨T, hT⟩ := exists_birkhoffJamesLifting_of_hasSemilinearIsometricLifting m n s d
      (hasSemilinearIsometricLifting_of_constant_noncommutative_parity m n s d h)
    exact ⟨T, hT.1, fun x y hxy => (hT.2 x y).2 hxy⟩

/-- The two-direction BJ condition has the same criterion. -/
theorem exists_birkhoffJamesLifting_iff_constant_noncommutative_parity :
    (∃ T : ProductAlgebra m ≃ ProductAlgebra n,
      IsBirkhoffJamesLifting (productFilterAction m n s d) T) ↔
      (∀ a b, 2 ≤ m a → 2 ≤ m b → (d a).parity = (d b).parity) := by
  constructor
  · rintro ⟨T, hT⟩
    exact (exists_forward_kernel_lifting_iff_constant_noncommutative_parity m n s d).1
      ⟨T, hT.1, fun x y hxy => (hT.2 x y).2 hxy⟩
  · intro h
    exact exists_birkhoffJamesLifting_of_hasSemilinearIsometricLifting m n s d
      (hasSemilinearIsometricLifting_of_constant_noncommutative_parity m n s d h)

/-- The linear/conjugate-linear isometric lifting formulation is equivalent
to the same criterion; no intrinsic parity is assigned to a scalar block. -/
theorem hasSemilinearIsometricLifting_iff_constant_noncommutative_parity :
    HasSemilinearIsometricLifting m n s d ↔
      (∀ a b, 2 ≤ m a → 2 ≤ m b → (d a).parity = (d b).parity) := by
  constructor
  · intro h
    exact (exists_birkhoffJamesLifting_iff_constant_noncommutative_parity m n s d).1
      (exists_birkhoffJamesLifting_of_hasSemilinearIsometricLifting m n s d h)
  · exact hasSemilinearIsometricLifting_of_constant_noncommutative_parity m n s d

/-- With at most one noncommutative block every locally implemented actual
action has a BJ lifting. This includes all-scalar finite products. -/
theorem exists_birkhoffJamesLifting_of_at_most_one_noncommutative_block
    (h : ∀ a b, 2 ≤ m a → 2 ≤ m b → a = b) :
    ∃ T : ProductAlgebra m ≃ ProductAlgebra n,
      IsBirkhoffJamesLifting (productFilterAction m n s d) T := by
  apply (exists_birkhoffJamesLifting_iff_constant_noncommutative_parity m n s d).2
  intro a b ha hb
  rw [h a b ha hb]

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
