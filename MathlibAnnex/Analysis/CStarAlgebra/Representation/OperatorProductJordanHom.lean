/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.JordanHom.FunctionalCalculus
import MathlibAnnex.Analysis.CStarAlgebra.Lp
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductWeakStar
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductNormality

/-!
# Arbitrary normal Jordan homomorphisms of actual operator products

Normality means continuity on the actual weak duals, and is separate from
the algebraic Jordan homomorphism. There is no bijectivity, isometry, or
local spatial data in the definition. Bijectivity is used only for the
separate inverse-normality theorem.

The standard unital `lp` instance is used when its fibers are nonzero.
An empty index type is allowed. Canonical coefficient fibers satisfy this
condition by their existing irreducibility proof; their adapter does not
add it as a new caller assumption.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false
set_option backward.synthInstance.canonInstances false
noncomputable section

universe uι uκ uH uK
variable {ι : Type uι} {κ : Type uκ} {H : ι → Type uH} {K : κ → Type uK}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, Nontrivial (H i)]
variable [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
  [∀ j, CompleteSpace (K j)] [∀ j, Nontrivial (K j)]

open MathlibAnnex.Analysis.CStarAlgebra

namespace JordanStarHom

/-- Weak-star continuity on the actual predual, with no assertion about
the ranges of multipliers or original algebras in its definition. -/
def IsNormal (f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K)) : Prop :=
  OperatorBoundedProduct.IsNormalMap f.toContinuousLinearMap

/-- A bijective normal Jordan homomorphism has a normal literal inverse. -/
theorem IsNormal.inverse
    {f : JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K)}
    (hf : f.IsNormal) (hbij : Function.Bijective f) : (f.inverse hbij).IsNormal := by
  have hi := OperatorBoundedProduct.IsNormalMap.inverse hf hbij
  have heq : (ContinuousLinearEquiv.ofBijective f.toContinuousLinearMap
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)).symm.toContinuousLinearMap = (f.inverse hbij).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    apply hbij.injective
    rw [toContinuousLinearMap_apply, apply_inverse]
    exact (ContinuousLinearEquiv.ofBijective f.toContinuousLinearMap
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)).apply_symm_apply y
  change OperatorBoundedProduct.IsNormalMap (f.inverse hbij).toContinuousLinearMap
  rwa [heq] at hi

end JordanStarHom

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

/-- Coordinate evaluation as a unital homomorphism for the existing
standard unit instance. -/
def coordinateStarAlgHom (i : ι) : OperatorBoundedProduct H →⋆ₐ[ℂ] (H i →L[ℂ] H i) where
  toFun X := X i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
theorem coordinateStarAlgHom_apply (i : ι) (X : OperatorBoundedProduct H) :
    coordinateStarAlgHom i X = X i := rfl

theorem isSelfAdjoint_iff_forall (X : OperatorBoundedProduct H) :
    IsSelfAdjoint X ↔ ∀ i, IsSelfAdjoint (X i) := by
  constructor
  · intro h i
    exact h.map (coordinateStarAlgHom i)
  · intro h
    apply lp.ext
    funext i
    exact (h i).star_eq

/-- Coordinate evaluation commutes with the same real CFC. -/
theorem cfc_apply (g : ℝ → ℝ) (hg : Continuous g) (X : OperatorBoundedProduct H)
    (hX : IsSelfAdjoint X) (i : ι) : cfc g X i = cfc g (X i) := by
  exact StarAlgHomClass.map_cfc (coordinateStarAlgHom i) g X hg.continuousOn
    (lp.evalCLM ℂ (fun j => H j →L[ℂ] H j) ⊤ i).continuous hX (hX.map (coordinateStarAlgHom i))

/-- The previous local construction, bundled without altering its value. -/
def jordanHom (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i))) :
    JordanStarHom ℂ (OperatorBoundedProduct H) (OperatorBoundedProduct K) :=
  JordanStarHom.ofLinearMap (jordanEquiv e U).toLinearEquiv.toLinearMap
    (by simpa only [← identity_eq_one] using! jordanEquiv_identity e U)
    (jordanEquiv_star e U) (jordanEquiv_mul_add_mul e U)

@[simp]
theorem jordanHom_apply (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (X : OperatorBoundedProduct H) : jordanHom e U X = jordanEquiv e U X := rfl

theorem jordanHom_bijective (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i))) :
    Function.Bijective (jordanHom e U) := (jordanEquiv e U).bijective

/-- This inverse is the literal inverse of the same local construction. -/
theorem jordanHom_inverse_apply (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (Y : OperatorBoundedProduct K) :
    (jordanHom e U).inverse (jordanHom_bijective e U) Y = (jordanEquiv e U).symm Y := by
  apply (jordanEquiv e U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (jordanHom e U).apply_inverse (jordanHom_bijective e U) Y

/-- The existing actual preadjoint supplies normality of this same map. -/
theorem jordanHom_isNormal (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i))) :
    (jordanHom e U).IsNormal := by
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  have heq : (weakDualMap (jordanHom e U).toContinuousLinearMap :
      WeakDual ℂ (predual H) → WeakDual ℂ (predual K)) = jordanWeakStarEquiv e U := by
    funext f
    obtain ⟨X, hX⟩ := (predualEquiv (H := H)).surjective (WeakDual.toStrongDual f)
    have hf : f = StrongDual.toWeakDual (predualEquiv X) :=
      WeakDual.toStrongDual.injective hX.symm
    rw [hf, weakDualMap_apply_predualEquiv, jordanWeakStarEquiv_same_map]
    rfl
  change Continuous (weakDualMap (jordanHom e U).toContinuousLinearMap)
  rw [heq]
  exact continuous_jordanWeakStarEquiv e U

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
