/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Double centralizers from an isometric image idealizer

An operator which preserves the actual image of an isometric nonunital
star-algebra homomorphism on both sides induces a double centralizer of the
original algebra. The left and right values are the unique preimages under
the given homomorphism. Their operator norms are bounded by the norm of the
given operator.

This construction allows zero algebras and does not adjoin a unit to the
original algebra. It does not assert that every multiplier is represented
by an ambient idealizer element, or that the ambient idealizer action is
faithful.
-/

set_option autoImplicit false
noncomputable section

namespace NonUnitalStarAlgHom

universe u v
variable {A : Type u} {D : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- The two-sided idealizer of the actual image of `f`, expressed using
original-algebra preimages rather than a closure of the image. -/
def rangeIdealizer (f : A →⋆ₙₐ[ℂ] D) : Set D :=
  {X | (∀ a : A, ∃ b : A, f b = X * f a) ∧
    (∀ a : A, ∃ b : A, f b = f a * X)}

theorem mem_rangeIdealizer_iff (f : A →⋆ₙₐ[ℂ] D) (X : D) :
    X ∈ f.rangeIdealizer ↔
      (∀ a : A, ∃ b : A, f b = X * f a) ∧
      (∀ a : A, ∃ b : A, f b = f a * X) := Iff.rfl

/-- Every actual image element idealizes the same image. -/
theorem map_mem_rangeIdealizer (f : A →⋆ₙₐ[ℂ] D) (a : A) :
    f a ∈ f.rangeIdealizer :=
  ⟨fun b => ⟨a * b, map_mul f a b⟩,
    fun b => ⟨b * a, map_mul f b a⟩⟩

theorem zero_mem_rangeIdealizer (f : A →⋆ₙₐ[ℂ] D) :
    (0 : D) ∈ f.rangeIdealizer := by
  constructor <;> intro a <;> exact ⟨0, by simp⟩

/-- The original-algebra left action of a specified idealizer element. -/
def idealizerLeft (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) : A →L[ℂ] A :=
  (show A →ₗ[ℂ] A from
    { toFun := fun a => Classical.choose (hX.1 a)
      map_add' := by
        intro a b
        apply hf.injective
        rw [Classical.choose_spec (hX.1 (a + b))]
        simp only [map_add, Classical.choose_spec (hX.1 a), Classical.choose_spec (hX.1 b), mul_add]
      map_smul' := by
        intro c a
        change Classical.choose (hX.1 (c • a)) = c • Classical.choose (hX.1 a)
        apply hf.injective
        rw [Classical.choose_spec (hX.1 (c • a))]
        simp only [map_smul, Classical.choose_spec (hX.1 a), mul_smul_comm] }).mkContinuous ‖X‖ (by
    intro a
    change ‖Classical.choose (hX.1 a)‖ ≤ ‖X‖ * ‖a‖
    calc
      ‖Classical.choose (hX.1 a)‖ = ‖f (Classical.choose (hX.1 a))‖ :=
        (NonUnitalStarAlgHom.norm_map f hf.injective _).symm
      _ = ‖X * f a‖ := congrArg norm (Classical.choose_spec (hX.1 a))
      _ ≤ ‖X‖ * ‖f a‖ := norm_mul_le _ _
      _ = ‖X‖ * ‖a‖ := by rw [NonUnitalStarAlgHom.norm_map f hf.injective])

/-- The original-algebra right action of the same idealizer element. -/
def idealizerRight (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) : A →L[ℂ] A :=
  (show A →ₗ[ℂ] A from
    { toFun := fun a => Classical.choose (hX.2 a)
      map_add' := by
        intro a b
        apply hf.injective
        rw [Classical.choose_spec (hX.2 (a + b))]
        simp only [map_add, Classical.choose_spec (hX.2 a), Classical.choose_spec (hX.2 b), add_mul]
      map_smul' := by
        intro c a
        change Classical.choose (hX.2 (c • a)) = c • Classical.choose (hX.2 a)
        apply hf.injective
        rw [Classical.choose_spec (hX.2 (c • a))]
        simp only [map_smul, Classical.choose_spec (hX.2 a), smul_mul_assoc] }).mkContinuous ‖X‖ (by
    intro a
    change ‖Classical.choose (hX.2 a)‖ ≤ ‖X‖ * ‖a‖
    calc
      ‖Classical.choose (hX.2 a)‖ = ‖f (Classical.choose (hX.2 a))‖ :=
        (NonUnitalStarAlgHom.norm_map f hf.injective _).symm
      _ = ‖f a * X‖ := congrArg norm (Classical.choose_spec (hX.2 a))
      _ ≤ ‖f a‖ * ‖X‖ := norm_mul_le _ _
      _ = ‖X‖ * ‖a‖ := by rw [NonUnitalStarAlgHom.norm_map f hf.injective, mul_comm])

@[simp]
theorem map_idealizerLeft (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a : A) :
    f (f.idealizerLeft hf X hX a) = X * f a :=
  Classical.choose_spec (hX.1 a)

@[simp]
theorem map_idealizerRight (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a : A) :
    f (f.idealizerRight hf X hX a) = f a * X :=
  Classical.choose_spec (hX.2 a)

/-- The chosen left value is determined by its actual image, independently
of any choice of preimage witness. -/
theorem idealizerLeft_apply_eq_iff (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a b : A) :
    f.idealizerLeft hf X hX a = b ↔ f b = X * f a := by
  constructor
  · intro hab
    rw [← hab]
    exact f.map_idealizerLeft hf X hX a
  · intro hb
    exact hf.injective ((f.map_idealizerLeft hf X hX a).trans hb.symm)

theorem idealizerRight_apply_eq_iff (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a b : A) :
    f.idealizerRight hf X hX a = b ↔ f b = f a * X := by
  constructor
  · intro hab
    rw [← hab]
    exact f.map_idealizerRight hf X hX a
  · intro hb
    exact hf.injective ((f.map_idealizerRight hf X hX a).trans hb.symm)

theorem existsUnique_left_preimage_of_mem_rangeIdealizer
    (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f) (X : D)
    (hX : X ∈ f.rangeIdealizer) (a : A) :
    ∃! b : A, f b = X * f a := by
  refine ⟨f.idealizerLeft hf X hX a, f.map_idealizerLeft hf X hX a, ?_⟩
  intro b hb
  exact hf.injective (hb.trans (f.map_idealizerLeft hf X hX a).symm)

theorem existsUnique_right_preimage_of_mem_rangeIdealizer
    (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f) (X : D)
    (hX : X ∈ f.rangeIdealizer) (a : A) :
    ∃! b : A, f b = f a * X := by
  refine ⟨f.idealizerRight hf X hX a, f.map_idealizerRight hf X hX a, ?_⟩
  intro b hb
  exact hf.injective (hb.trans (f.map_idealizerRight hf X hX a).symm)

theorem norm_idealizerLeft_apply_le (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a : A) :
    ‖f.idealizerLeft hf X hX a‖ ≤ ‖X‖ * ‖a‖ := by
  calc
    ‖f.idealizerLeft hf X hX a‖ = ‖f (f.idealizerLeft hf X hX a)‖ :=
      (NonUnitalStarAlgHom.norm_map f hf.injective _).symm
    _ = ‖X * f a‖ := by rw [f.map_idealizerLeft]
    _ ≤ ‖X‖ * ‖f a‖ := norm_mul_le _ _
    _ = ‖X‖ * ‖a‖ := by rw [NonUnitalStarAlgHom.norm_map f hf.injective]

theorem norm_idealizerRight_apply_le (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a : A) :
    ‖f.idealizerRight hf X hX a‖ ≤ ‖X‖ * ‖a‖ := by
  calc
    ‖f.idealizerRight hf X hX a‖ = ‖f (f.idealizerRight hf X hX a)‖ :=
      (NonUnitalStarAlgHom.norm_map f hf.injective _).symm
    _ = ‖f a * X‖ := by rw [f.map_idealizerRight]
    _ ≤ ‖f a‖ * ‖X‖ := norm_mul_le _ _
    _ = ‖X‖ * ‖a‖ := by rw [NonUnitalStarAlgHom.norm_map f hf.injective, mul_comm]

theorem norm_idealizerLeft_le (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) :
    ‖f.idealizerLeft hf X hX‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
    (f.norm_idealizerLeft_apply_le hf X hX)

theorem norm_idealizerRight_le (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) :
    ‖f.idealizerRight hf X hX‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
    (f.norm_idealizerRight_apply_le hf X hX)

theorem idealizerLeft_mul (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a b : A) :
    f.idealizerLeft hf X hX (a * b) = f.idealizerLeft hf X hX a * b := by
  apply hf.injective
  simp only [f.map_idealizerLeft, map_mul, mul_assoc]

theorem idealizerRight_mul (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a b : A) :
    f.idealizerRight hf X hX (a * b) = a * f.idealizerRight hf X hX b := by
  apply hf.injective
  simp only [f.map_idealizerRight, map_mul, mul_assoc]

/-- Both sides use the same ambient `X`; associativity therefore supplies
the native double-centralizer compatibility. -/
theorem idealizer_central (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a b : A) :
    f.idealizerRight hf X hX a * b = a * f.idealizerLeft hf X hX b := by
  apply hf.injective
  simp only [map_mul, f.map_idealizerRight, f.map_idealizerLeft, mul_assoc]

end NonUnitalStarAlgHom

namespace DoubleCentralizer

universe u v
variable {A : Type u} {D : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- A specified actual image-idealizer element acts as a native multiplier
of the original algebra. -/
def ofIdealizer (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) : DoubleCentralizer ℂ A where
  fst := f.idealizerLeft hf X hX
  snd := f.idealizerRight hf X hX
  central := f.idealizer_central hf X hX

@[simp]
theorem ofIdealizer_fst (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) :
    (ofIdealizer f hf X hX).fst = f.idealizerLeft hf X hX := rfl

@[simp]
theorem ofIdealizer_snd (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) :
    (ofIdealizer f hf X hX).snd = f.idealizerRight hf X hX := rfl

@[simp]
theorem map_ofIdealizer_fst (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a : A) :
    f ((ofIdealizer f hf X hX).fst a) = X * f a :=
  f.map_idealizerLeft hf X hX a

@[simp]
theorem map_ofIdealizer_snd (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (a : A) :
    f ((ofIdealizer f hf X hX).snd a) = f a * X :=
  f.map_idealizerRight hf X hX a

/-- Uniqueness concerns the original-algebra double centralizer; distinct
ambient operators may still induce the same action on the image. -/
theorem ofIdealizer_eq (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) (m : DoubleCentralizer ℂ A)
    (hleft : ∀ a : A, f (m.fst a) = X * f a)
    (hright : ∀ a : A, f (m.snd a) = f a * X) :
    ofIdealizer f hf X hX = m := by
  apply DoubleCentralizer.ext ℂ A _ _
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro a
    exact hf.injective ((map_ofIdealizer_fst f hf X hX a).trans (hleft a).symm)
  · apply ContinuousLinearMap.ext
    intro a
    exact hf.injective ((map_ofIdealizer_snd f hf X hX a).trans (hright a).symm)

theorem norm_ofIdealizer_le (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer) :
    ‖ofIdealizer f hf X hX‖ ≤ ‖X‖ := by
  calc
    ‖ofIdealizer f hf X hX‖ = ‖(ofIdealizer f hf X hX).fst‖ :=
      (DoubleCentralizer.norm_fst _).symm
    _ ≤ ‖X‖ := f.norm_idealizerLeft_le hf X hX

/-- On actual original-algebra elements the construction is exactly the
native multiplier embedding, with the same left and right actions. -/
@[simp]
theorem ofIdealizer_map (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f) (a : A) :
    ofIdealizer f hf (f a) (f.map_mem_rangeIdealizer a) =
      DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a := by
  apply ofIdealizer_eq f hf (f a) (f.map_mem_rangeIdealizer a)
  · intro b
    change f (a * b) = f a * f b
    exact map_mul f a b
  · intro b
    change f (b * a) = f b * f a
    exact map_mul f b a

@[simp]
theorem ofIdealizer_zero (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f) :
    ofIdealizer f hf 0 f.zero_mem_rangeIdealizer = 0 := by
  apply ofIdealizer_eq f hf 0 f.zero_mem_rangeIdealizer
  · intro a
    change f (0 : A) = (0 : D) * f a
    simp
  · intro a
    change f (0 : A) = f a * (0 : D)
    simp

/-- An actual two-sided identity on the represented image gives the native
unit multiplier, without requiring the original algebra to have a unit. -/
theorem ofIdealizer_eq_one_of_mul_eq (f : A →⋆ₙₐ[ℂ] D) (hf : Isometry f)
    (X : D) (hX : X ∈ f.rangeIdealizer)
    (hleft : ∀ a : A, X * f a = f a)
    (hright : ∀ a : A, f a * X = f a) :
    ofIdealizer f hf X hX = 1 := by
  apply ofIdealizer_eq f hf X hX
  · intro a
    change f a = X * f a
    exact (hleft a).symm
  · intro a
    change f a = f a * X
    exact (hright a).symm

end DoubleCentralizer
