/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Algebra.Star.JordanHom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Positivity and automatic continuity of Jordan star homomorphisms

Continuity is a theorem, not an extra input. Positivity follows by writing
a positive element as the square of its actual positive square root. The
fixed Mathlib boundedness theorem for positive linear maps then supplies
the continuous linear map. Bijective maps have a continuous literal inverse.
Zero algebras are allowed throughout.
-/

set_option autoImplicit false
noncomputable section

namespace JordanStarHom

universe u v
variable {A : Type u} {B : Type v}
variable [CStarAlgebra A] [CStarAlgebra B]

section Ordered

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- Positivity is forced by the star and square identities. -/
theorem map_nonneg (f : JordanStarHom ℂ A B) {a : A} (ha : 0 ≤ a) : 0 ≤ f a := by
  rw [← CFC.sqrt_mul_sqrt_self a ha, f.map_mul_self]
  have hs : IsSelfAdjoint (f (CFC.sqrt a)) :=
    f.map_isSelfAdjoint (CFC.sqrt_nonneg a).isSelfAdjoint
  simpa only [hs.star_eq] using star_mul_self_nonneg (f (CFC.sqrt a))

theorem monotone (f : JordanStarHom ℂ A B) : Monotone f := by
  intro a b hab
  have hp := f.map_nonneg (sub_nonneg.mpr hab)
  simpa only [map_sub, sub_nonneg] using hp

/-- The same map as a positive linear map. -/
def toPositiveLinearMap (f : JordanStarHom ℂ A B) : A →ₚ[ℂ] B where
  toLinearMap := f.toLinearMap
  monotone' := f.monotone

@[simp]
theorem toPositiveLinearMap_apply (f : JordanStarHom ℂ A B) (a : A) :
    f.toPositiveLinearMap a = f a := rfl

end Ordered

/-- The norm bound is supplied by the existing positive-map theorem. -/
theorem exists_norm_apply_le (f : JordanStarHom ℂ A B) :
    ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C * ‖a‖ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨C, hC⟩ := f.toPositiveLinearMap.exists_norm_apply_le
  exact ⟨C, hC⟩

/-- Automatic boundedness, with no new continuity assumption. -/
def toContinuousLinearMap (f : JordanStarHom ℂ A B) : A →L[ℂ] B :=
  f.toLinearMap.mkContinuousOfExistsBound f.exists_norm_apply_le

@[simp]
theorem toContinuousLinearMap_apply (f : JordanStarHom ℂ A B) (a : A) :
    f.toContinuousLinearMap a = f a := rfl

theorem continuous (f : JordanStarHom ℂ A B) : Continuous f :=
  f.toContinuousLinearMap.continuous

/-- The inverse is continuous for the same reason as the forward map. -/
theorem continuous_inverse (f : JordanStarHom ℂ A B) (hf : Function.Bijective f) :
    Continuous (f.inverse hf) := (f.inverse hf).continuous

/-- The continuous linear equivalence has the same algebraic inverse. -/
def continuousLinearEquivOfBijective (f : JordanStarHom ℂ A B)
    (hf : Function.Bijective f) : A ≃L[ℂ] B where
  toLinearEquiv := f.linearEquivOfBijective hf
  continuous_toFun := f.continuous
  continuous_invFun := f.continuous_inverse hf

@[simp]
theorem continuousLinearEquivOfBijective_apply (f : JordanStarHom ℂ A B)
    (hf : Function.Bijective f) (a : A) : f.continuousLinearEquivOfBijective hf a = f a := rfl

@[simp]
theorem continuousLinearEquivOfBijective_symm_apply (f : JordanStarHom ℂ A B)
    (hf : Function.Bijective f) (b : B) :
    (f.continuousLinearEquivOfBijective hf).symm b = f.inverse hf b := rfl

/-- The actual bijective Jordan map and its already defined inverse form
a norm-topological homeomorphism. -/
def homeomorphOfBijective (f : JordanStarHom ℂ A B) (hf : Function.Bijective f) : A ≃ₜ B where
  toEquiv := (f.linearEquivOfBijective hf).toEquiv
  continuous_toFun := f.continuous
  continuous_invFun := f.continuous_inverse hf

@[simp]
theorem homeomorphOfBijective_apply (f : JordanStarHom ℂ A B)
    (hf : Function.Bijective f) (a : A) : f.homeomorphOfBijective hf a = f a := rfl

@[simp]
theorem homeomorphOfBijective_symm_apply (f : JordanStarHom ℂ A B)
    (hf : Function.Bijective f) (b : B) :
    (f.homeomorphOfBijective hf).symm b = f.inverse hf b := rfl

/-- Actual images of norm-closed sets stay closed for a bijective map. -/
theorem isClosed_image (f : JordanStarHom ℂ A B) (hf : Function.Bijective f)
    {s : Set A} (hs : IsClosed s) : IsClosed (f '' s) :=
  (f.homeomorphOfBijective hf).isClosedMap s hs

section Ordered

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- The literal inverse is an order inverse as well. -/
def orderIsoOfBijective (f : JordanStarHom ℂ A B) (hf : Function.Bijective f) : A ≃o B where
  toEquiv := (f.linearEquivOfBijective hf).toEquiv
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      change f a ≤ f b at h
      simpa only [f.inverse_apply hf] using (f.inverse hf).monotone h
    · exact fun h => f.monotone h

@[simp]
theorem orderIsoOfBijective_apply (f : JordanStarHom ℂ A B)
    (hf : Function.Bijective f) (a : A) : f.orderIsoOfBijective hf a = f a := rfl

end Ordered

end JordanStarHom
