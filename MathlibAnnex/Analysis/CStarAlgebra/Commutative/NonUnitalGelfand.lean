/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import MathlibAnnex.Topology.ContinuousMap.ZeroAtPoint

/-!
# A concrete Gelfand model for nonunital commutative C⋆-algebras

The space is the character space of the actual unitization with the scalar
quotient character removed. The forward map is the unital Gelfand transform
of `Unitization.inr a`, restricted to this open complement. The inverse extends
by zero, applies the inverse of the same unital Gelfand transform, and takes
the second coordinate. No nonzero, unital, separable, or dimension hypothesis
is needed for the equivalence; a nonzero algebra gives a nonempty space.
-/

set_option autoImplicit false
noncomputable section
open Set WeakDual
open scoped ZeroAtInfty

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u
variable (A : Type u) [NonUnitalCommCStarAlgebra A]

/-- The scalar quotient character of the actual unitization. -/
def unitizationScalarCharacter : characterSpace ℂ (Unitization ℂ A) :=
  CharacterSpace.equivAlgHom.symm (Unitization.fstHom ℂ A)

@[simp] theorem unitizationScalarCharacter_apply (a : Unitization ℂ A) :
    unitizationScalarCharacter A a = a.fst := rfl

@[simp] theorem gelfandStarTransform_apply_scalarCharacter (a : Unitization ℂ A) :
    gelfandStarTransform (Unitization ℂ A) a (unitizationScalarCharacter A) =
      a.fst := rfl

/-- The locally compact character space of the original nonunital algebra. -/
abbrev NonUnitalGelfandSpace :=
  ({unitizationScalarCharacter A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A)))

instance nonUnitalGelfandSpace_locallyCompactSpace :
    LocallyCompactSpace (NonUnitalGelfandSpace A) :=
  (isClosed_singleton (x := unitizationScalarCharacter A)).isOpen_compl.locallyCompactSpace

/-- The image of the original algebra is exactly the continuous functions
vanishing at the scalar quotient character, as an equality of actual sets. -/
theorem range_gelfandStarTransform_inr :
    Set.range (fun a : A => gelfandStarTransform (Unitization ℂ A)
      (a : Unitization ℂ A)) =
      {f : C(characterSpace ℂ (Unitization ℂ A), ℂ) |
        f (unitizationScalarCharacter A) = 0} := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro hf
    let a := (gelfandStarTransform (Unitization ℂ A)).symm f
    have ha : a.fst = 0 := by
      change gelfandStarTransform (Unitization ℂ A) a
        (unitizationScalarCharacter A) = 0
      dsimp only [a]
      rw [StarAlgEquiv.apply_symm_apply]
      exact hf
    refine ⟨a.snd, ?_⟩
    have hcoe : (a.snd : Unitization ℂ A) = a :=
      Unitization.ext (by simpa using ha.symm) rfl
    change gelfandStarTransform (Unitization ℂ A) (a.snd : Unitization ℂ A) = f
    rw [hcoe]
    exact (gelfandStarTransform (Unitization ℂ A)).apply_symm_apply f

/-- The same range identity, bundled as a star equivalence onto the closed
point-vanishing subalgebra. -/
def gelfandStarTransformZeroAtScalarCharacter :
    A ≃⋆ₐ[ℂ] ContinuousMap.zeroAtPointSubalgebra (unitizationScalarCharacter A) where
  toFun a := ⟨gelfandStarTransform (Unitization ℂ A) (a : Unitization ℂ A), by simp⟩
  invFun f := ((gelfandStarTransform (Unitization ℂ A)).symm f.val).snd
  left_inv a := by simp
  right_inv f := by
    apply Subtype.ext
    let a := (gelfandStarTransform (Unitization ℂ A)).symm f.val
    have ha : a.fst = 0 := by
      change gelfandStarTransform (Unitization ℂ A) a
        (unitizationScalarCharacter A) = 0
      dsimp only [a]
      rw [StarAlgEquiv.apply_symm_apply]
      exact f.property
    have hcoe : (a.snd : Unitization ℂ A) = a :=
      Unitization.ext (by simpa using ha.symm) rfl
    change gelfandStarTransform (Unitization ℂ A) (a.snd : Unitization ℂ A) = f.val
    rw [hcoe]
    exact (gelfandStarTransform (Unitization ℂ A)).apply_symm_apply f.val
  map_add' a b := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp
  map_star' a := by
    apply Subtype.ext
    simp
    exact map_star (gelfandStarTransform (Unitization ℂ A)) (a : Unitization ℂ A)
  map_smul' c a := by apply Subtype.ext; simp

/-- The nonunital Gelfand equivalence with its explicit restriction/extension
inverse. The construction also handles the zero algebra (empty spectrum). -/
def nonUnitalGelfandStarTransform : A ≃⋆ₐ[ℂ] C₀(NonUnitalGelfandSpace A, ℂ) :=
  (gelfandStarTransformZeroAtScalarCharacter A).trans
    (ContinuousMap.zeroAtPointStarAlgEquiv (unitizationScalarCharacter A))

@[simp] theorem nonUnitalGelfandStarTransform_apply
    (a : A) (φ : NonUnitalGelfandSpace A) :
    nonUnitalGelfandStarTransform A a φ = φ.val (a : Unitization ℂ A) := by
  change ContinuousMap.restrictSubPoint (unitizationScalarCharacter A)
    (gelfandStarTransform (Unitization ℂ A) (a : Unitization ℂ A)) φ = _
  simp only [ContinuousMap.restrictSubPoint_apply,
    gelfandStarTransform_apply_scalarCharacter, Unitization.fst_inr, sub_zero] <;> rfl

@[simp] theorem nonUnitalGelfandStarTransform_symm_apply
    (f : C₀(NonUnitalGelfandSpace A, ℂ)) :
    (nonUnitalGelfandStarTransform A).symm f =
      ((gelfandStarTransform (Unitization ℂ A)).symm
        (ContinuousMap.extendZeroAtPoint (unitizationScalarCharacter A) f)).snd := rfl

theorem norm_nonUnitalGelfandStarTransform (a : A) :
    ‖nonUnitalGelfandStarTransform A a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (nonUnitalGelfandStarTransform A) a

theorem norm_nonUnitalGelfandStarTransform_symm
    (f : C₀(NonUnitalGelfandSpace A, ℂ)) :
    ‖(nonUnitalGelfandStarTransform A).symm f‖ = ‖f‖ :=
  StarAlgEquiv.norm_map (nonUnitalGelfandStarTransform A).symm f

/-- Nonzeroness is used only for nonemptiness of the locally compact space. -/
instance nonUnitalGelfandSpace_nonempty [Nontrivial A] :
    Nonempty (NonUnitalGelfandSpace A) := by
  classical
  by_contra h
  letI : IsEmpty (NonUnitalGelfandSpace A) := not_nonempty_iff.mp h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  apply ha
  apply (nonUnitalGelfandStarTransform A).injective
  exact ZeroAtInftyContinuousMap.eq_of_empty _ _

theorem nonUnitalGelfandSpace_isEmpty_iff :
    IsEmpty (NonUnitalGelfandSpace A) ↔ Subsingleton A := by
  constructor
  · intro h
    letI := h
    exact ⟨fun a b => (nonUnitalGelfandStarTransform A).injective
      (ZeroAtInftyContinuousMap.eq_of_empty _ _)⟩
  · intro h
    letI : Subsingleton A := h
    refine ⟨fun φ => ?_⟩
    apply φ.property
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have hx : x.snd = (0 : A) := Subsingleton.elim _ _
    have hx' : x = Unitization.inl x.fst := by
      apply Unitization.ext
      · rfl
      · simpa using hx
    rw [hx']
    change φ.val (algebraMap ℂ (Unitization ℂ A) x.fst) = x.fst
    exact AlgHomClass.commutes φ.val x.fst

end MathlibAnnex.Analysis.CStarAlgebra
