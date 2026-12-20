/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.Bidual
import MathlibAnnex.Analysis.CStarAlgebra.Enveloping.Representation
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The multiplier extension of an actual nondegenerate representation

The extension is evaluated on `DoubleCentralizer.bidualValue`; its existence
is not assumed.  Nondegeneracy proves uniqueness from the original-algebra
action.  Faithfulness of the original representation is required only for
faithfulness and norm equality of the extension.  The zero Hilbert space and
zero original algebra are allowed.
-/

set_option autoImplicit false
noncomputable section
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operators are determined by multiplication on the left by a
nondegenerate representation of the original algebra. -/
theorem eq_of_forall_representation_mul_eq
    (pi : NonUnitalCStarRepresentation A H) (hnd : pi.IsNondegenerate)
    {X Y : H →L[ℂ] H} (h : ∀ a : A, pi a * X = pi a * Y) : X = Y := by
  apply ContinuousLinearMap.ext
  intro xi
  apply sub_eq_zero.mp
  apply hnd
  intro a
  have he := congrArg (fun T : H →L[ℂ] H => T xi) (h a)
  change pi a (X xi) = pi a (Y xi) at he
  rw [map_sub, he, sub_self]

variable [PartialOrder A] [StarOrderedRing A]

/-- The actual represented operator associated with a native multiplier. -/
def multiplierExtensionValue (pi : NonUnitalCStarRepresentation A H)
    (m : DoubleCentralizer ℂ A) : H →L[ℂ] H :=
  extension pi m.bidualValue

/-- The extended operator has the prescribed left action on every actual
represented element. -/
theorem multiplierExtensionValue_mul (pi : NonUnitalCStarRepresentation A H)
    (m : DoubleCentralizer ℂ A) (a : A) :
    pi.multiplierExtensionValue m * pi a = pi (m.fst a) := by
  rw [multiplierExtensionValue, ← extension_canonical pi a,
    ← extension_arensProduct, DoubleCentralizer.bidualValue_mul_canonical,
    extension_canonical]

/-- The right action comes from the same multiplier, not a second choice. -/
theorem mul_multiplierExtensionValue (pi : NonUnitalCStarRepresentation A H)
    (m : DoubleCentralizer ℂ A) (a : A) :
    pi a * pi.multiplierExtensionValue m = pi (m.snd a) := by
  rw [multiplierExtensionValue, ← extension_canonical pi a,
    ← extension_arensProduct, DoubleCentralizer.canonical_mul_bidualValue,
    extension_canonical]

@[simp]
theorem multiplierExtensionValue_coeHom (pi : NonUnitalCStarRepresentation A H) (a : A) :
    pi.multiplierExtensionValue (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a) = pi a := by
  rw [multiplierExtensionValue, DoubleCentralizer.bidualValue_coeHom, extension_canonical]

@[simp]
theorem multiplierExtensionValue_zero (pi : NonUnitalCStarRepresentation A H) :
    pi.multiplierExtensionValue 0 = 0 := by
  rw [multiplierExtensionValue, DoubleCentralizer.bidualValue_zero, map_zero]

theorem multiplierExtensionValue_add (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (m n : DoubleCentralizer ℂ A) :
    pi.multiplierExtensionValue (m + n) =
      pi.multiplierExtensionValue m + pi.multiplierExtensionValue n := by
  apply pi.eq_of_forall_representation_mul_eq hnd
  intro a
  rw [mul_add, pi.mul_multiplierExtensionValue, pi.mul_multiplierExtensionValue,
    pi.mul_multiplierExtensionValue]
  change pi (m.snd a + n.snd a) = pi (m.snd a) + pi (n.snd a)
  exact map_add pi _ _

theorem multiplierExtensionValue_smul (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (c : ℂ) (m : DoubleCentralizer ℂ A) :
    pi.multiplierExtensionValue (c • m) = c • pi.multiplierExtensionValue m := by
  apply pi.eq_of_forall_representation_mul_eq hnd
  intro a
  rw [mul_smul_comm, pi.mul_multiplierExtensionValue, pi.mul_multiplierExtensionValue]
  change pi (c • m.snd a) = c • pi (m.snd a)
  exact map_smul pi c _

theorem multiplierExtensionValue_mul_mul (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (m n : DoubleCentralizer ℂ A) :
    pi.multiplierExtensionValue (m * n) =
      pi.multiplierExtensionValue m * pi.multiplierExtensionValue n := by
  apply pi.eq_of_forall_representation_mul_eq hnd
  intro a
  rw [← mul_assoc, pi.mul_multiplierExtensionValue, pi.mul_multiplierExtensionValue,
    pi.mul_multiplierExtensionValue]
  rfl

theorem multiplierExtensionValue_star (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (m : DoubleCentralizer ℂ A) :
    pi.multiplierExtensionValue (star m) = star (pi.multiplierExtensionValue m) := by
  apply pi.eq_of_forall_representation_mul_eq hnd
  intro a
  calc
    pi a * pi.multiplierExtensionValue (star m) = pi ((star m).snd a) :=
      pi.mul_multiplierExtensionValue _ a
    _ = star (pi (m.fst (star a))) := by rw [DoubleCentralizer.star_snd, map_star]
    _ = star (pi.multiplierExtensionValue m * pi (star a)) := by
      rw [pi.multiplierExtensionValue_mul]
    _ = pi a * star (pi.multiplierExtensionValue m) := by simp only [star_mul, map_star, star_star]

@[simp]
theorem multiplierExtensionValue_one (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) : pi.multiplierExtensionValue 1 = 1 := by
  rw [multiplierExtensionValue, DoubleCentralizer.bidualValue_one]
  exact extension_bidualUnit_of_isNondegenerate pi hnd

/-- The multiplier extension on the same represented Hilbert space. Its
unit law is separately recorded so that the original domain stays nonunital. -/
def multiplierExtension (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) :
    DoubleCentralizer ℂ A →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun := pi.multiplierExtensionValue
  map_zero' := pi.multiplierExtensionValue_zero
  map_add' := pi.multiplierExtensionValue_add hnd
  map_mul' := pi.multiplierExtensionValue_mul_mul hnd
  map_smul' := pi.multiplierExtensionValue_smul hnd
  map_star' := pi.multiplierExtensionValue_star hnd

@[simp]
theorem multiplierExtension_apply (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (m : DoubleCentralizer ℂ A) :
    pi.multiplierExtension hnd m = extension pi m.bidualValue := rfl

@[simp]
theorem multiplierExtension_coeHom (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (a : A) :
    pi.multiplierExtension hnd (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a) = pi a :=
  pi.multiplierExtensionValue_coeHom a

@[simp]
theorem multiplierExtension_one (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) : pi.multiplierExtension hnd 1 = 1 :=
  pi.multiplierExtensionValue_one hnd

/-- Uniqueness uses the actual right-action equation, so the construction
does not depend on a hidden choice of bidual representative. -/
theorem multiplierExtension_eq_of_right_action (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (m : DoubleCentralizer ℂ A) (X : H →L[ℂ] H)
    (hX : ∀ a : A, pi a * X = pi (m.snd a)) :
    pi.multiplierExtension hnd m = X := by
  apply pi.eq_of_forall_representation_mul_eq hnd
  intro a
  exact (pi.mul_multiplierExtensionValue m a).trans (hX a).symm

theorem multiplierExtension_injective (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (hpi : Function.Injective pi) :
    Function.Injective (pi.multiplierExtension hnd) := by
  intro m n h
  apply DoubleCentralizer.ext ℂ A
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro a
    apply hpi
    change pi.multiplierExtensionValue m = pi.multiplierExtensionValue n at h
    rw [← pi.multiplierExtensionValue_mul, ← pi.multiplierExtensionValue_mul, h]
  · apply ContinuousLinearMap.ext
    intro a
    apply hpi
    change pi.multiplierExtensionValue m = pi.multiplierExtensionValue n at h
    rw [← pi.mul_multiplierExtensionValue, ← pi.mul_multiplierExtensionValue, h]

theorem norm_multiplierExtension (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (hpi : Function.Injective pi) (m : DoubleCentralizer ℂ A) :
    ‖pi.multiplierExtension hnd m‖ = ‖m‖ :=
  NonUnitalStarAlgHom.norm_map _ (pi.multiplierExtension_injective hnd hpi) m

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
