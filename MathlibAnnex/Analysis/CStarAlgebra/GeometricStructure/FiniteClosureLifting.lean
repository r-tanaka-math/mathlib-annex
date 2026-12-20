/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductLocalForm
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteParityDimension

/-!
# Liftings and intrinsic parity for an arbitrary finite-product map

The local data and permutation in this file are conclusions of the original
closure hypotheses. The explicit-product criterion is applied only after the
proved equality with the given map. Its inverse is the inverse of the very
same assembled real isometry. No parity is assigned to scalar components.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe i j

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
  (m : ι → ℕ) (n : κ → ℕ) [∀ a, NeZero (m a)] [∀ b, NeZero (n b)]
  (h : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m) ≃
    MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n))

/-- The specified map's real-linear lifting, with literal forward and inverse
images of all maximal filters and their right kernels. -/
theorem exists_realLinearIsometryEquiv_lifting_of_preservesClosures
    (hh : PreservesClosures h) :
    ∃ S : ProductAlgebra m ≃ₗᵢ[ℝ] ProductAlgebra n,
      IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv ∧
      IsKernelLifting h.symm S.symm.toEquiv ∧ IsFilterLifting h.symm S.symm.toEquiv := by
  obtain ⟨s, d, heq, _⟩ := exists_eq_productFilterAction_of_preservesClosures m n h hh
  let S := assembleReal m n s d
  have hK : IsKernelLifting h S.toEquiv := by
    rw [heq]
    exact assembleReal_isKernelLifting m n s d
  have hF : IsFilterLifting h S.toEquiv := by
    rw [heq]
    exact assembleReal_isFilterLifting m n s d
  exact ⟨S, hK, hF, hK.symm, hF.symm⟩

/-- The real lift already follows from the reduced original hypotheses. -/
theorem exists_realLinearIsometryEquiv_lifting_of_productPairDegeneracy
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra n)) h)
    (hp : PreservesProductPairDegeneracy m n h) :
    ∃ S : ProductAlgebra m ≃ₗᵢ[ℝ] ProductAlgebra n,
      IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv ∧
      IsKernelLifting h.symm S.symm.toEquiv ∧ IsFilterLifting h.symm S.symm.toEquiv :=
  exists_realLinearIsometryEquiv_lifting_of_preservesClosures m n h
    (preservesClosures_of_productPairDegeneracy m n h hj hp)

/-- Intrinsic parity is a function only on the noncommutative blocks. -/
def productComponentParity (hh : PreservesClosures h) (a : {a : ι // 2 ≤ m a}) : Bool :=
  (productLocalData m n h hh a.val).parity

/-- Two choices realizing the same action and block permutation give the
same local projective action. -/
theorem rayAction_eq_of_productFilterAction_eq (s : ι ≃ κ)
    (d e : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))))
    (heq : productFilterAction m n s d = productFilterAction m n s e) (a : ι) :
    (d a).rayAction = (e a).rayAction := by
  apply Equiv.ext
  intro p
  have hp := congrArg (fun f : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m) ≃
      MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) =>
      f (productCoefficientFilter m ⟨a, p⟩)) heq
  rw [productFilterAction_apply, productFilterAction_apply] at hp
  have hi := productCoefficientFilter_injective n hp
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hi

/-- Parity is independent of all unitary/antiunitary choices, in every
noncommutative block including size two. -/
theorem parity_eq_of_productFilterAction_eq (s : ι ≃ κ)
    (d e : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))))
    (heq : productFilterAction m n s d = productFilterAction m n s e)
    (a : ι) (ha : 2 ≤ m a) : (d a).parity = (e a).parity := by
  let frame : Fin 2 → Hilbert (m a) :=
    (EuclideanSpace.basisFun (Fin (m a)) ℂ) ∘ Fin.castLE ha
  have hframe : Orthonormal ℂ frame :=
    (EuclideanSpace.basisFun (Fin (m a)) ℂ).orthonormal.comp
      (Fin.castLE ha) (Fin.castLE_injective ha)
  exact LocalOperatorImplementation.parity_eq_of_rayAction_eq frame hframe (d a) (e a)
    (rayAction_eq_of_productFilterAction_eq m n s d e heq a)

/-- Arbitrary bijective kernel lifting with forward complex BJ preservation
has precisely the intrinsic parity obstruction. -/
theorem exists_forward_kernel_lifting_iff_productComponentParity_constant
    (hh : PreservesClosures h) :
    (∃ T : ProductAlgebra m ≃ ProductAlgebra n,
      IsKernelLifting h T ∧
        ∀ x y, BirkhoffJamesOrthogonal ℂ x y →
          BirkhoffJamesOrthogonal ℂ (T x) (T y)) ↔
      ∀ a b : {a : ι // 2 ≤ m a},
        productComponentParity m n h hh a = productComponentParity m n h hh b := by
  have hc := exists_forward_kernel_lifting_iff_constant_noncommutative_parity m n
    (productBlockEquiv m n h hh.1) (productLocalData m n h hh)
  rw [← eq_productFilterAction_of_preservesClosures m n h hh] at hc
  refine hc.trans ⟨?_, ?_⟩
  · intro hp a b
    exact hp a.val b.val a.property b.property
  · intro hp a b ha hb
    exact hp ⟨a, ha⟩ ⟨b, hb⟩

/-- The original two-direction BJ lifting has the same criterion. -/
theorem exists_birkhoffJamesLifting_iff_productComponentParity_constant
    (hh : PreservesClosures h) :
    (∃ T : ProductAlgebra m ≃ ProductAlgebra n, IsBirkhoffJamesLifting h T) ↔
      ∀ a b : {a : ι // 2 ≤ m a},
        productComponentParity m n h hh a = productComponentParity m n h hh b := by
  have hc := exists_birkhoffJamesLifting_iff_constant_noncommutative_parity m n
    (productBlockEquiv m n h hh.1) (productLocalData m n h hh)
  rw [← eq_productFilterAction_of_preservesClosures m n h hh] at hc
  refine hc.trans ⟨?_, ?_⟩
  · intro hp a b
    exact hp a.val b.val a.property b.property
  · intro hp a b ha hb
    exact hp ⟨a, ha⟩ ⟨b, hb⟩

/-- The third formulation uses literal kernel and filter images for h.
The forward-only arbitrary-bijection formulation is not substituted for it. -/
theorem exists_semilinear_isometric_lifting_iff_productComponentParity_constant
    (hh : PreservesClosures h) :
    ((∃ S : ProductAlgebra m ≃ₗᵢ[ℂ] ProductAlgebra n,
        IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv) ∨
      (∃ S : ProductAlgebra m ≃ₗᵢ⋆[ℂ] ProductAlgebra n,
        IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv)) ↔
      ∀ a b : {a : ι // 2 ≤ m a},
        productComponentParity m n h hh a = productComponentParity m n h hh b := by
  have hc := hasSemilinearIsometricLifting_iff_constant_noncommutative_parity m n
    (productBlockEquiv m n h hh.1) (productLocalData m n h hh)
  unfold HasSemilinearIsometricLifting at hc
  rw [← eq_productFilterAction_of_preservesClosures m n h hh] at hc
  refine hc.trans ⟨?_, ?_⟩
  · intro hp a b
    exact hp a.val b.val a.property b.property
  · intro hp a b ha hb
    exact hp ⟨a, ha⟩ ⟨b, hb⟩

/-- With at most one noncommutative source block every arbitrary simultaneous
map, not only a caller-specified product action, has a BJ lifting. -/
theorem exists_birkhoffJamesLifting_of_preservesClosures_of_at_most_one_noncommutative_block
    (hh : PreservesClosures h)
    (hnc : ∀ a b, 2 ≤ m a → 2 ≤ m b → a = b) :
    ∃ T : ProductAlgebra m ≃ ProductAlgebra n, IsBirkhoffJamesLifting h T := by
  apply (exists_birkhoffJamesLifting_iff_productComponentParity_constant m n h hh).2
  intro a b
  have hab : a = b := Subtype.ext (hnc a.val b.val a.property b.property)
  rw [hab]

/-- The full quantifier over all actual simultaneous self-homeomorphisms. -/
theorem forall_preservesClosures_exists_birkhoffJamesLifting_iff
    {ι : Type i} [Fintype ι] [Nonempty ι]
    (k : ι → ℕ) [∀ a, NeZero (k a)] :
    (∀ e : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra k) ≃
        MaximalBirkhoffJamesFilter ℂ (ProductAlgebra k),
      PreservesClosures e → ∃ T : ProductAlgebra k ≃ ProductAlgebra k,
        IsBirkhoffJamesLifting e T) ↔
      ∀ a b, 2 ≤ k a → 2 ≤ k b → a = b := by
  constructor
  · intro hall a b ha hb
    by_contra hab
    obtain ⟨e, he, _, hno⟩ :=
      exists_closure_automorphism_not_exists_forward_birkhoffJames_kernel_lifting_of_two_noncommutative_blocks
        k a b hab ha hb
    obtain ⟨T, hT⟩ := hall e he
    exact hno ⟨T, hT.1, fun x y hxy => (hT.2 x y).2 hxy⟩
  · intro hnc e he
    exact exists_birkhoffJamesLifting_of_preservesClosures_of_at_most_one_noncommutative_block
      k k e he hnc

/-- Any simultaneous map on a smaller product has a BJ lifting. Thus the
dimension-eight bound applies to an arbitrary prescribed bad map. -/
theorem eight_le_finrank_of_not_exists_birkhoffJamesLifting
    {ι : Type i} [Fintype ι] [Nonempty ι]
    (k : ι → ℕ) [∀ a, NeZero (k a)]
    (e : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra k) ≃
      MaximalBirkhoffJamesFilter ℂ (ProductAlgebra k))
    (he : PreservesClosures e)
    (hno : ¬ ∃ T : ProductAlgebra k ≃ ProductAlgebra k, IsBirkhoffJamesLifting e T) :
    8 ≤ Module.finrank ℂ (ProductAlgebra k) := by
  by_contra hd
  have hnc : ∀ a b, 2 ≤ k a → 2 ≤ k b → a = b := by
    intro a b ha hb
    by_contra hab
    exact hd (eight_le_finrank_of_two_noncommutative_blocks k a b hab ha hb)
  exact hno
    (exists_birkhoffJamesLifting_of_preservesClosures_of_at_most_one_noncommutative_block
      k k e he hnc)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
