/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorBoundedProduct
import MathlibAnnex.Analysis.CStarAlgebra.TensorAveraging.RepresentedBidualStar

/-!
# The represented bidual map into an actual bounded operator product

The existing represented extension is assembled over an arbitrary family.
Its norm bound supplies membership in the actual `lp` carrier. We retain
the existing Arens product and bidual star, and prove the canonical inclusion
diagram and weak-star to coordinate-WOT continuity.

Surjectivity onto all bounded families and the atomic central projection
are separate mathematical assertions, not fields of this construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v w
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {ι : Type v} {H : ι → Type w}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- The actual Banach-bidual map, with no extension datum as an argument. -/
def bidualExtension (pi : ∀ i, NonUnitalCStarRepresentation A (H i)) :
    StrongDual ℂ (StrongDual ℂ A) →L[ℂ] OperatorBoundedProduct H :=
  LinearMap.mkContinuous
    { toFun := fun F : StrongDual ℂ (StrongDual ℂ A) =>
        (⟨fun i => extension (pi i) F, memℓp_infty (E := fun i => H i →L[ℂ] H i)
          (f := fun i => extension (pi i) F) ⟨‖F‖, by
            rintro _ ⟨i, rfl⟩
            exact norm_extension_apply_le (pi i) F⟩⟩ : OperatorBoundedProduct H)
      map_add' := by
        intro F G
        apply lp.ext
        funext i
        change extension (pi i) (F + G) = extension (pi i) F + extension (pi i) G
        exact (extension (pi i)).map_add F G
      map_smul' := by
        intro c F
        apply lp.ext
        funext i
        change extension (pi i) (c • F) = c • extension (pi i) F
        exact (extension (pi i)).map_smul c F }
    1 (fun F => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg F) fun i => norm_extension_apply_le (pi i) F)

@[simp]
theorem bidualExtension_apply (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (F : StrongDual ℂ (StrongDual ℂ A)) (i : ι) :
    bidualExtension pi F i = extension (pi i) F := rfl

theorem norm_bidualExtension_apply_le (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (F : StrongDual ℂ (StrongDual ℂ A)) : ‖bidualExtension pi F‖ ≤ ‖F‖ :=
  lp.norm_le_of_forall_le (norm_nonneg F) fun i => norm_extension_apply_le (pi i) F

/-- The original algebra is embedded using the literal chosen representations. -/
@[simp]
theorem bidualExtension_canonical (pi : ∀ i, NonUnitalCStarRepresentation A (H i)) (a : A) :
    bidualExtension pi (NormedSpace.inclusionInDoubleDual ℂ A a) = ofRepresentations pi a := by
  apply lp.ext
  funext i
  exact extension_canonical (pi i) a

theorem bidualExtension_arensProduct (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (F G : StrongDual ℂ (StrongDual ℂ A)) :
    bidualExtension pi (arensProduct F G) = bidualExtension pi F * bidualExtension pi G := by
  apply lp.ext
  funext i
  exact extension_arensProduct (pi i) F G

@[simp]
theorem bidualExtension_bidualStar (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    bidualExtension pi (bidualStar F) = star (bidualExtension pi F) := by
  apply lp.ext
  funext i
  exact extension_bidualStar (pi i) F

/-- Every coordinate coefficient is evaluation at a fixed source functional. -/
@[simp]
theorem coefficient_bidualExtension (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (F : StrongDual ℂ (StrongDual ℂ A)) (i : ι) (xi : H i) (g : StrongDual ℂ (H i)) :
    g (bidualExtension pi F i xi) = F (coefficient (pi i) xi g) :=
  coefficient_extension (pi i) F xi g

/-- This records the actual annihilator kernel, without identifying it with
the complement of an atomic central projection. -/
theorem bidualExtension_eq_zero_iff (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    bidualExtension pi F = 0 ↔
      ∀ i : ι, ∀ xi : H i, ∀ g : StrongDual ℂ (H i), F (coefficient (pi i) xi g) = 0 := by
  constructor
  · intro h i
    apply (extension_eq_zero_iff (pi i) F).mp
    exact congrArg (fun X : OperatorBoundedProduct H => X i) h
  · intro h
    apply lp.ext
    funext i
    exact (extension_eq_zero_iff (pi i) F).mpr (h i)

theorem mem_range_bidualExtension_iff (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (X : OperatorBoundedProduct H) :
    X ∈ Set.range (bidualExtension pi) ↔
      ∃ F : StrongDual ℂ (StrongDual ℂ A), ∀ i : ι, extension (pi i) F = X i := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F, fun _ => rfl⟩
  · rintro ⟨F, hF⟩
    exact ⟨F, lp.ext (funext hF)⟩

/-- The topology here is the existing WOT on each actual operator space. -/
theorem bidualExtension_coordinate_weakStar_wotContinuous
    (pi : ∀ i, NonUnitalCStarRepresentation A (H i)) (i : ι) :
    Continuous (fun F : WeakDual ℂ (StrongDual ℂ A) =>
      ContinuousLinearMapWOT.ofCLM (bidualExtension pi (WeakDual.toStrongDual F) i)) :=
  extension_weakStar_wotContinuous (pi i)

/-- Continuity into the product of the existing coordinate WOT spaces. It
does not equip the normed bounded product with a manufactured predual. -/
theorem bidualExtension_weakStar_piWotContinuous
    (pi : ∀ i, NonUnitalCStarRepresentation A (H i)) :
    Continuous (fun F : WeakDual ℂ (StrongDual ℂ A) =>
      fun i : ι => ContinuousLinearMapWOT.ofCLM
        (bidualExtension pi (WeakDual.toStrongDual F) i)) := by
  apply continuous_pi
  intro i
  exact bidualExtension_coordinate_weakStar_wotContinuous pi i

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
