/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorParity

/-!
# The same finite-block action on actual filters, kernels, and closures

The equivalence is defined on the whole actual maximal-filter carrier through
the proved exhaustive coordinates. Its real-linear lifting transports the
literal carrier and kernel of every point. The generic lifting theorems then
supply both raw closure identities on every subset, including the empty set.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

universe i j

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
  (m : ι → ℕ) (n : κ → ℕ) [∀ a, NeZero (m a)] [∀ b, NeZero (n b)]
  (s : ι ≃ κ)
  (d : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))))

/-- The specified block permutation and specified local ray actions. -/
def productCoordinateAction : ProductCoordinate m ≃ ProductCoordinate n :=
  s.sigmaCongr (fun a => (d a).rayAction)

@[simp] theorem productCoordinateAction_apply (a : ι) (p : RayPair (m a)) :
    productCoordinateAction m n s d ⟨a, p⟩ = ⟨s a, (d a).rayAction p⟩ := rfl

/-- An actual maximal-filter equivalence, not a substitute coordinate model. -/
def productFilterAction : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m) ≃
    MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) :=
  (productCoordinateEquiv m).symm.trans
    ((productCoordinateAction m n s d).trans (productCoordinateEquiv n))

@[simp] theorem productFilterAction_apply (a : ι) (p : RayPair (m a)) :
    productFilterAction m n s d (productCoefficientFilter m ⟨a, p⟩) =
      productCoefficientFilter n ⟨s a, (d a).rayAction p⟩ := by
  change productCoordinateEquiv n
    (productCoordinateAction m n s d
      ((productCoordinateEquiv m).symm (productCoordinateEquiv m ⟨a, p⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Equality of each local ray action preserves the same actual global
maximal-filter equivalence, even if scalar-component parities are changed. -/
theorem productFilterAction_eq_of_rayAction_eq
    (e : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))))
    (he : ∀ a, (d a).rayAction = (e a).rayAction) :
    productFilterAction m n s d = productFilterAction m n s e := by
  apply Equiv.ext
  intro U
  obtain ⟨⟨a, p⟩, rfl⟩ := (productCoordinateEquiv m).surjective U
  rw [productCoordinateEquiv_apply, productFilterAction_apply, productFilterAction_apply, he a]

private theorem targetCoefficient_eq_unit (a : ι) (p : RayPair (m a)) :
    productCoefficientFilter n ⟨s a, (d a).rayAction p⟩ =
      coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n (s a))
        (evaluation_isIrreducible n (s a)) ((d a).inputUnit p) ((d a).outputUnit p)
        ((d a).norm_inputUnit p) ((d a).norm_outputUnit p) := by
  rw [(d a).rayAction_eq_mk_unit]
  change (coefficientFilterProjectivizationEquiv (evaluationRepresentation n (s a))
    (evaluation_isIrreducible n (s a)) _).val = _
  rw [coefficientFilterProjectivizationEquiv_mk_of_norm_eq_one _ _ _ _
    ((d a).norm_inputUnit p) ((d a).norm_outputUnit p)]
  rfl

/-- Exact membership for the same actual source and target maximal filters. -/
theorem assembleReal_mem_filterAction_iff (a : ι) (p : RayPair (m a))
    (x : ProductAlgebra m) :
    assembleReal m n s d x ∈
      (productFilterAction m n s d (productCoefficientFilter m ⟨a, p⟩) : Set _) ↔
      x ∈ (productCoefficientFilter m ⟨a, p⟩ : Set _) := by
  rw [productFilterAction_apply, targetCoefficient_eq_unit]
  change ‖inner ℂ ((d a).outputUnit p)
    (assembleReal m n s d x (s a) ((d a).inputUnit p))‖ = ‖assembleReal m n s d x‖ ↔ _
  rw [assembleReal_apply, (assembleReal m n s d).norm_map]
  change ‖inner ℂ ((d a).outputVector (if (d a).swapBit then p.1.unitRepresentative
      else p.2.unitRepresentative))
    ((d a).realIsometry (x a) ((d a).inputVector
      (if (d a).swapBit then p.2.unitRepresentative else p.1.unitRepresentative)))‖ = ‖x‖ ↔ _
  rw [(d a).norm_coefficient_realIsometry]
  rfl

/-- Exact coefficient-zero membership, using the same global operator map. -/
theorem assembleReal_mem_kernelAction_iff (a : ι) (p : RayPair (m a))
    (x : ProductAlgebra m) :
    assembleReal m n s d x ∈ birkhoffJamesKernel ℂ
      (productFilterAction m n s d (productCoefficientFilter m ⟨a, p⟩) : Set _) ↔
      x ∈ birkhoffJamesKernel ℂ (productCoefficientFilter m ⟨a, p⟩ : Set _) := by
  rw [productFilterAction_apply, targetCoefficient_eq_unit,
    birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter,
    kernel_productCoefficientFilter]
  change inner ℂ ((d a).outputUnit p)
    (assembleReal m n s d x (s a) ((d a).inputUnit p)) = 0 ↔ _
  rw [assembleReal_apply]
  exact (d a).coefficient_eq_zero_realIsometry_iff (x a)
    p.1.unitRepresentative p.2.unitRepresentative

/-- All literal filter carriers are transported, including points in any
block and all projective representatives. -/
theorem assembleReal_isFilterLifting :
    IsFilterLifting (productFilterAction m n s d) (assembleReal m n s d).toEquiv := by
  intro U
  obtain ⟨⟨a, p⟩, rfl⟩ := (productCoordinateEquiv m).surjective U
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (assembleReal_mem_filterAction_iff m n s d a p x).2 hx
  · intro hy
    refine ⟨(assembleReal m n s d).symm y, ?_, (assembleReal m n s d).apply_symm_apply y⟩
    apply (assembleReal_mem_filterAction_iff m n s d a p _).1
    simpa only [LinearIsometryEquiv.apply_symm_apply, productCoordinateEquiv_apply] using! hy

/-- All literal right BJ kernels are transported by the same bijection. -/
theorem assembleReal_isKernelLifting :
    IsKernelLifting (productFilterAction m n s d) (assembleReal m n s d).toEquiv := by
  intro U
  obtain ⟨⟨a, p⟩, rfl⟩ := (productCoordinateEquiv m).surjective U
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (assembleReal_mem_kernelAction_iff m n s d a p x).2 hx
  · intro hy
    refine ⟨(assembleReal m n s d).symm y, ?_, (assembleReal m n s d).apply_symm_apply y⟩
    apply (assembleReal_mem_kernelAction_iff m n s d a p _).1
    simpa only [LinearIsometryEquiv.apply_symm_apply, productCoordinateEquiv_apply] using! hy

/-- Both raw closures of every subset, for the same specified action. -/
theorem productFilterAction_preservesClosures : PreservesClosures (productFilterAction m n s d) :=
  ⟨(assembleReal_isKernelLifting m n s d).isClosureEquiv_joinClosure,
    (assembleReal_isFilterLifting m n s d).isClosureEquiv_meetClosure⟩

/-- A useful literal membership consequence of arbitrary bijective kernel
lifting. This does not use continuity, additivity, or BJ preservation. -/
theorem kernelLifting_membership_iff
    (T : ProductAlgebra m ≃ ProductAlgebra n)
    (hT : IsKernelLifting (productFilterAction m n s d) T)
    (U : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m)) (x : ProductAlgebra m) :
    x ∈ birkhoffJamesKernel ℂ (U : Set _) ↔
      T x ∈ birkhoffJamesKernel ℂ (productFilterAction m n s d U : Set _) := by
  rw [← hT U]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact T.injective hyx ▸ hy

/-- Every arbitrary kernel lifting of this action has the prescribed complete
coefficient-zero action on every vector, not only on selected unit vectors. -/
theorem coefficientZeroAction_of_isKernelLifting
    (T : ProductAlgebra m ≃ ProductAlgebra n)
    (hT : IsKernelLifting (productFilterAction m n s d) T)
    (z : ProductAlgebra m) (a : ι) (x y : Hilbert (m a)) :
    inner ℂ y (z a x) = 0 ↔
      inner ℂ ((d a).outputVector (if (d a).swapBit then x else y))
        (T z (s a) ((d a).inputVector (if (d a).swapBit then y else x))) = 0 := by
  by_cases hx : x = 0
  · cases hb : (d a).swapBit <;> simp [hx, hb]
  by_cases hy : y = 0
  · cases hb : (d a).swapBit <;> simp [hy, hb]
  have hmem := kernelLifting_membership_iff m n s d T hT
    (productCoefficientFilter m ⟨a,
      (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy)⟩) z
  rw [mem_kernel_productCoefficientFilter_mk, productFilterAction_apply,
    (d a).rayAction_mk, mem_kernel_productCoefficientFilter_mk] at hmem
  exact hmem

/-- A common even parity gives a BJ lifting of this same actual filter map. -/
theorem assembleComplex_isBirkhoffJamesLifting (hparity : ∀ a, (d a).parity = false) :
    IsBirkhoffJamesLifting (productFilterAction m n s d)
      (assembleComplex m n s d hparity).toEquiv := by
  have heq : (assembleComplex m n s d hparity).toEquiv = (assembleReal m n s d).toEquiv := by
    apply Equiv.ext
    intro x
    funext b
    obtain ⟨a, rfl⟩ := s.surjective b
    change assembleComplex m n s d hparity x (s a) = assembleReal m n s d x (s a)
    rw [assembleComplex_apply, assembleReal_apply]
  refine ⟨?_, fun x y => assembleComplex_birkhoffJames_iff m n s d hparity x y⟩
  rw [heq]
  exact assembleReal_isKernelLifting m n s d

/-- A common odd parity gives a conjugate-linear BJ lifting of the same map. -/
theorem assembleConjugate_isBirkhoffJamesLifting (hparity : ∀ a, (d a).parity = true) :
    IsBirkhoffJamesLifting (productFilterAction m n s d)
      (assembleConjugate m n s d hparity).toEquiv := by
  have heq : (assembleConjugate m n s d hparity).toEquiv = (assembleReal m n s d).toEquiv := by
    apply Equiv.ext
    intro x
    funext b
    obtain ⟨a, rfl⟩ := s.surjective b
    change assembleConjugate m n s d hparity x (s a) = assembleReal m n s d x (s a)
    rw [assembleConjugate_apply, assembleReal_apply]
  refine ⟨?_, fun x y => assembleConjugate_birkhoffJames_iff m n s d hparity x y⟩
  rw [heq]
  exact assembleReal_isKernelLifting m n s d

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
