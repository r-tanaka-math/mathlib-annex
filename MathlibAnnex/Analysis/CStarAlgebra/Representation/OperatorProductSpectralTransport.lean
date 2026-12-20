/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectral
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorJordanStarProjection

/-!
# The same Jordan map on continuous functional-calculus kernel projections

Antiunitary conjugation is bundled as a real star-algebra homomorphism.
On self-adjoint inputs it is the same complex-linear Jordan map already
used in the coefficient product. Real continuous functional calculus and
the actual orthogonal kernel projections are therefore transported.

The closed-set kernel-support formula, including its separate empty-set
value, is preserved by the same map and its literal inverse. This is not
a construction of a full Borel calculus or a converse multiplier criterion.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometryEquiv

universe u v
variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Diagonal antiunitary conjugation is multiplicative and real-linear.
The underlying values remain the existing `operatorCongrConj`. -/
def operatorCongrConjRealStarAlgHom (U : H ≃ₗᵢ⋆[ℂ] K) :
    (H →L[ℂ] H) →⋆ₐ[ℝ] (K →L[ℂ] K) where
  toAlgHom := AlgHom.ofLinearMap
    { toFun := U.operatorCongrConj U
      map_add' := map_add (U.operatorCongrConj U)
      map_smul' := by
        intro r X
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),
          (U.operatorCongrConj U).map_smulₛₗ, starRingEnd_apply]
        simp }
    U.operatorCongrConj_self_one
    (fun X Y => (U.operatorCongrConj_mul U U X Y).symm)
  map_star' := fun X => (U.star_operatorCongrConj U X).symm

@[simp]
theorem operatorCongrConjRealStarAlgHom_apply (U : H ≃ₗᵢ⋆[ℂ] K)
    (X : H →L[ℂ] H) :
    U.operatorCongrConjRealStarAlgHom X = U.operatorCongrConj U X := rfl

/-- Real CFC on the same multiplicative antiunitary conjugation. -/
theorem operatorCongrConj_cfc (U : H ≃ₗᵢ⋆[ℂ] K)
    (f : ℝ → ℝ) (hf : Continuous f) (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) :
    U.operatorCongrConj U (cfc f X) = cfc f (U.operatorCongrConj U X) := by
  exact U.operatorCongrConjRealStarAlgHom.map_cfc f X hf.continuousOn
    (U.operatorCongrConj U).continuous hX
    (hX.map U.operatorCongrConjRealStarAlgHom)

/-- The adjoint in the complex-linear antiunitary Jordan map disappears
on both actual self-adjoint inputs of this real CFC formula. -/
theorem operatorJordanConj_cfc (U : H ≃ₗᵢ⋆[ℂ] K)
    (f : ℝ → ℝ) (hf : Continuous f) (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) :
    U.operatorJordanConj (cfc f X) = cfc f (U.operatorJordanConj X) := by
  rw [U.operatorJordanConj_eq_operatorCongrConj_of_isSelfAdjoint _ IsSelfAdjoint.cfc,
    U.operatorJordanConj_eq_operatorCongrConj_of_isSelfAdjoint X hX]
  exact U.operatorCongrConj_cfc f hf X hX

/-- Both fixed local Jordan branches commute with real continuous CFC. -/
theorem operatorJordan_cfc
    (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K))
    (f : ℝ → ℝ) (hf : Continuous f) (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) :
    operatorJordan U (cfc f X) = cfc f (operatorJordan U X) := by
  cases U with
  | inl U =>
      change U.operatorCongr U (cfc f X) = cfc f (U.operatorCongr U X)
      simp only [U.operatorCongr_self_eq_conjStarAlgEquiv]
      exact StarAlgHomClass.map_cfc U.conjStarAlgEquiv f X hf.continuousOn
        (by
          have hc : Continuous (fun T : H →L[ℂ] H => U.operatorCongr U T) :=
            (U.operatorCongr U).continuous
          simpa only [U.operatorCongr_self_eq_conjStarAlgEquiv] using hc)
        hX (hX.map U.conjStarAlgEquiv)
  | inr U => exact U.operatorJordanConj_cfc f hf X hX

theorem isSelfAdjoint_operatorJordan_iff
    (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) (X : H →L[ℂ] H) :
    IsSelfAdjoint (operatorJordan U X) ↔ IsSelfAdjoint X := by
  rw [isSelfAdjoint_iff, isSelfAdjoint_iff, ← operatorJordan_star]
  exact (operatorJordan U).injective.eq_iff

local instance operatorKernelHasOrthogonalProjection (X : H →L[ℂ] H) :
    X.ker.HasOrthogonalProjection := by
  letI : CompleteSpace X.ker := X.isClosed_ker.completeSpace_coe
  infer_instance

/-- The literal unitary conjugation sends the actual orthogonal kernel
projection to that of the same conjugated operator. -/
theorem operatorCongr_ker_starProjection (U : H ≃ₗᵢ[ℂ] K) (X : H →L[ℂ] H) :
    U.operatorCongr U X.ker.starProjection = (U.operatorCongr U X).ker.starProjection := by
  have hp : IsStarProjection (U.operatorCongr U X.ker.starProjection) := by
    simpa only [U.operatorCongr_self_eq_conjStarAlgEquiv] using
      (isStarProjection_starProjection (U := X.ker)).map U.conjStarAlgEquiv
  have hq : IsStarProjection (U.operatorCongr U X).ker.starProjection :=
    isStarProjection_starProjection
  have hr : (U.operatorCongr U X.ker.starProjection).range =
      (U.operatorCongr U X).ker := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      change U (X (U.symm (U (X.ker.starProjection (U.symm z))))) = 0
      rw [U.symm_apply_apply]
      have hz := X.ker.starProjection_apply_mem (U.symm z)
      change X (X.ker.starProjection (U.symm z)) = 0 at hz
      rw [hz, map_zero]
    · intro hy
      refine ⟨y, ?_⟩
      change U (X.ker.starProjection (U.symm y)) = y
      have hz : X (U.symm y) = 0 := by
        apply U.injective
        change U (X (U.symm y)) = 0 at hy
        simpa only [map_zero] using hy
      rw [(Submodule.starProjection_eq_self_iff (K := X.ker)).mpr hz, U.apply_symm_apply]
  apply le_antisymm
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range hp hq).mpr
    rw [hr, Submodule.range_starProjection]
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range hq hp).mpr
    rw [hr, Submodule.range_starProjection]

/-- The same actual kernel statement for multiplicative antiunitary
conjugation. Its real star-hom bundle supplies projection preservation. -/
theorem operatorCongrConj_ker_starProjection (U : H ≃ₗᵢ⋆[ℂ] K)
    (X : H →L[ℂ] H) :
    U.operatorCongrConj U X.ker.starProjection =
      (U.operatorCongrConj U X).ker.starProjection := by
  have hp : IsStarProjection (U.operatorCongrConj U X.ker.starProjection) :=
    (isStarProjection_starProjection (U := X.ker)).map U.operatorCongrConjRealStarAlgHom
  have hq : IsStarProjection (U.operatorCongrConj U X).ker.starProjection :=
    isStarProjection_starProjection
  have hr : (U.operatorCongrConj U X.ker.starProjection).range =
      (U.operatorCongrConj U X).ker := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      change U (X (U.symm (U (X.ker.starProjection (U.symm z))))) = 0
      rw [U.symm_apply_apply]
      have hz := X.ker.starProjection_apply_mem (U.symm z)
      change X (X.ker.starProjection (U.symm z)) = 0 at hz
      rw [hz, map_zero]
    · intro hy
      refine ⟨y, ?_⟩
      change U (X.ker.starProjection (U.symm y)) = y
      have hz : X (U.symm y) = 0 := by
        apply U.injective
        change U (X (U.symm y)) = 0 at hy
        simpa only [map_zero] using hy
      rw [(Submodule.starProjection_eq_self_iff (K := X.ker)).mpr hz, U.apply_symm_apply]
  apply le_antisymm
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range hp hq).mpr
    rw [hr, Submodule.range_starProjection]
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range hq hp).mpr
    rw [hr, Submodule.range_starProjection]

/-- Kernel transport for the same complex-linear Jordan map. The
self-adjointness assumption is retained in the antiunitary branch. -/
theorem operatorJordan_ker_starProjection
    (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) :
    operatorJordan U X.ker.starProjection = (operatorJordan U X).ker.starProjection := by
  cases U with
  | inl U => exact U.operatorCongr_ker_starProjection X
  | inr U =>
      change U.operatorJordanConj X.ker.starProjection = (U.operatorJordanConj X).ker.starProjection
      rw [U.operatorJordanConj_eq_operatorCongrConj_of_isSelfAdjoint _
        (isStarProjection_starProjection (U := X.ker)).isSelfAdjoint,
        U.operatorJordanConj_eq_operatorCongrConj_of_isSelfAdjoint X hX]
      exact U.operatorCongrConj_ker_starProjection X

end LinearIsometryEquiv

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe uι uκ uH uK
variable {ι : Type uι} {κ : Type uκ} {H : ι → Type uH} {K : κ → Type uK}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
variable [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
  [∀ j, CompleteSpace (K j)]
variable (e : ι ≃ κ)
  (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))

theorem forall_isSelfAdjoint_jordanEquiv_iff (X : OperatorBoundedProduct H) :
    (∀ j, IsSelfAdjoint (jordanEquiv e U X j)) ↔ ∀ i, IsSelfAdjoint (X i) := by
  constructor
  · intro h i
    have hi := h (e i)
    rw [jordanEquiv_apply_apply, LinearIsometryEquiv.isSelfAdjoint_operatorJordan_iff] at hi
    exact hi
  · intro h j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [jordanEquiv_apply_apply, LinearIsometryEquiv.isSelfAdjoint_operatorJordan_iff]
    exact h i

/-- Actual kernel projection values for every self-adjoint coordinate. -/
theorem jordanEquiv_kernelProjection (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    jordanEquiv e U (kernelProjection X) = kernelProjection (jordanEquiv e U X) := by
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [jordanEquiv_apply_apply, kernelProjection_apply]
  exact LinearIsometryEquiv.operatorJordan_ker_starProjection (U i) (X i) (hX i)

/-- The reverse kernel formula uses the literal inverse of the same map. -/
theorem jordanEquiv_symm_kernelProjection (Y : OperatorBoundedProduct K)
    (hY : ∀ j, IsSelfAdjoint (Y j)) :
    (jordanEquiv e U).symm (kernelProjection Y) =
      kernelProjection ((jordanEquiv e U).symm Y) := by
  have hi : ∀ i, IsSelfAdjoint ((jordanEquiv e U).symm Y i) :=
    (forall_isSelfAdjoint_jordanEquiv_iff e U _).mp
      (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hY)
  apply (jordanEquiv e U).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    jordanEquiv_kernelProjection e U _ hi,
    LinearIsometryEquiv.apply_symm_apply]

/-- Functional-kernel projections are transported without constructing
an unbounded coordinate family `f(X)` in the bounded product. -/
theorem jordanEquiv_functionalKernelProjection (f : ℝ → ℝ) (hf : Continuous f)
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) :
    jordanEquiv e U (functionalKernelProjection f X) =
      functionalKernelProjection f (jordanEquiv e U X) := by
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [jordanEquiv_apply_apply, functionalKernelProjection_apply]
  simpa only [LinearIsometryEquiv.operatorJordan_cfc (U i) f hf (X i) (hX i)] using!
    LinearIsometryEquiv.operatorJordan_ker_starProjection (U i) (cfc f (X i))
      IsSelfAdjoint.cfc

/-- Literal inverse of the same product Jordan map on functional kernels. -/
theorem jordanEquiv_symm_functionalKernelProjection (f : ℝ → ℝ) (hf : Continuous f)
    (Y : OperatorBoundedProduct K) (hY : ∀ j, IsSelfAdjoint (Y j)) :
    (jordanEquiv e U).symm (functionalKernelProjection f Y) =
      functionalKernelProjection f ((jordanEquiv e U).symm Y) := by
  have hi : ∀ i, IsSelfAdjoint ((jordanEquiv e U).symm Y i) :=
    (forall_isSelfAdjoint_jordanEquiv_iff e U _).mp
      (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hY)
  apply (jordanEquiv e U).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    jordanEquiv_functionalKernelProjection e U f hf _ hi,
    LinearIsometryEquiv.apply_symm_apply]

/-- The actual closed-set kernel-support formula uses the same map.
The empty-set branch is proved separately and stays zero. -/
theorem jordanEquiv_closedSpectralProjection (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) (F : Set ℝ) :
    jordanEquiv e U (closedSpectralProjection X F) =
      closedSpectralProjection (jordanEquiv e U X) F := by
  by_cases hF : F.Nonempty
  · rw [closedSpectralProjection_eq_functionalKernelProjection X hF,
      closedSpectralProjection_eq_functionalKernelProjection _ hF]
    exact jordanEquiv_functionalKernelProjection e U
      (fun t => Metric.infDist t F) (Metric.continuous_infDist_pt F) X hX
  · simp only [closedSpectralProjection, hF, ↓reduceIte]
    exact (jordanEquiv e U).map_zero

/-- Actual inverse values of the same closed-set formula. -/
theorem jordanEquiv_symm_closedSpectralProjection (Y : OperatorBoundedProduct K)
    (hY : ∀ j, IsSelfAdjoint (Y j)) (F : Set ℝ) :
    (jordanEquiv e U).symm (closedSpectralProjection Y F) =
      closedSpectralProjection ((jordanEquiv e U).symm Y) F := by
  have hi : ∀ i, IsSelfAdjoint ((jordanEquiv e U).symm Y i) :=
    (forall_isSelfAdjoint_jordanEquiv_iff e U _).mp
      (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hY)
  apply (jordanEquiv e U).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    jordanEquiv_closedSpectralProjection e U _ hi F,
    LinearIsometryEquiv.apply_symm_apply]

/-- The whole range indexed by actual closed real sets is transported.
No Borel projection family is substituted for this displayed family. -/
theorem image_closedSpectralProjection_family (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    jordanEquiv e U '' {P | ∃ F : Set ℝ, IsClosed F ∧ P = closedSpectralProjection X F} =
      {Q | ∃ F : Set ℝ, IsClosed F ∧ Q = closedSpectralProjection (jordanEquiv e U X) F} := by
  ext Q
  constructor
  · rintro ⟨P, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨F, hF, jordanEquiv_closedSpectralProjection e U X hX F⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨closedSpectralProjection X F, ⟨F, hF, rfl⟩,
      jordanEquiv_closedSpectralProjection e U X hX F⟩

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
