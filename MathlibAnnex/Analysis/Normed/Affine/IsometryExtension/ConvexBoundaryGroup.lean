import MathlibAnnex.Analysis.Normed.Affine.IsometryExtension.ConvexBoundary
/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka, OpenAI
-/
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Restricting affine isometries to the frontier of a preserved set

The subgroup and the restriction homomorphism require no convexity,
compactness, or finite-dimensional assumption. Their maps are the actual
restrictions of the given affine isometries. The last three declarations
express the group-isomorphism construction with an ordinary extension
hypothesis. The concrete group equivalence below instantiates this hypothesis
with the received convex-boundary extension source.

This file is an uncompiled source candidate.
-/

open Set

universe u

def MathlibAnnex.AffineIsometryEquiv.setStabilizer
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) :
    Subgroup (X ≃ᵃⁱ[ℝ] X) where
  carrier := {T | T '' C = C}
  one_mem' := by
    change (id : X → X) '' C = C
    exact image_id C
  mul_mem' := by
    intro T S hT hS
    change (T ∘ S) '' C = C
    rw [Set.image_comp (T : X → X) (S : X → X) C, hS, hT]
  inv_mem' := by
    intro T hT
    change T.symm '' C = C
    calc
      T.symm '' C = T.symm '' (T '' C) := congrArg (fun A => T.symm '' A) hT.symm
      _ = C := by
        rw [image_image]
        simp only [Function.comp_def, T.symm_apply_apply, image_id']

theorem MathlibAnnex.AffineIsometryEquiv.mem_setStabilizer
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (T : X ≃ᵃⁱ[ℝ] X) :
    T ∈ MathlibAnnex.AffineIsometryEquiv.setStabilizer C ↔ T '' C = C := by
  rfl

namespace MathlibAnnex.AffineIsometryEquiv

private theorem mem_frontier_of_mem_setStabilizer
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (T : setStabilizer C) {a : X} (ha : a ∈ frontier C) :
    (T : X ≃ᵃⁱ[ℝ] X) a ∈ frontier C := by
  have hTC : (T : X ≃ᵃⁱ[ℝ] X) '' C = C := T.property
  have hfrontier : (T : X ≃ᵃⁱ[ℝ] X) '' frontier C = frontier C := calc
    (T : X ≃ᵃⁱ[ℝ] X) '' frontier C =
        frontier ((T : X ≃ᵃⁱ[ℝ] X) '' C) :=
      (T : X ≃ᵃⁱ[ℝ] X).toHomeomorph.image_frontier C
    _ = frontier C := congrArg frontier hTC
  rw [← hfrontier]
  exact ⟨a, ha, rfl⟩

end MathlibAnnex.AffineIsometryEquiv

noncomputable def MathlibAnnex.AffineIsometryEquiv.frontierRestriction
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) :
    MathlibAnnex.AffineIsometryEquiv.setStabilizer C →*
      (frontier C ≃ᵢ frontier C) where
  toFun T :=
    { toEquiv :=
        { toFun := fun a =>
            ⟨(T : X ≃ᵃⁱ[ℝ] X) a,
              MathlibAnnex.AffineIsometryEquiv.mem_frontier_of_mem_setStabilizer
                C T a.property⟩
          invFun := fun a =>
            ⟨(T : X ≃ᵃⁱ[ℝ] X).symm a,
              MathlibAnnex.AffineIsometryEquiv.mem_frontier_of_mem_setStabilizer
                C T⁻¹ a.property⟩
          left_inv := by
            intro a
            apply Subtype.ext
            exact (T : X ≃ᵃⁱ[ℝ] X).symm_apply_apply a
          right_inv := by
            intro a
            apply Subtype.ext
            exact (T : X ≃ᵃⁱ[ℝ] X).apply_symm_apply a }
      isometry_toFun := by
        intro a b
        exact (T : X ≃ᵃⁱ[ℝ] X).isometry a b }
  map_one' := by
    apply _root_.IsometryEquiv.ext
    intro a
    apply Subtype.ext
    rfl
  map_mul' := by
    intro T S
    apply _root_.IsometryEquiv.ext
    intro a
    apply Subtype.ext
    rfl

theorem MathlibAnnex.AffineIsometryEquiv.frontierRestriction_apply
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X)
    (T : MathlibAnnex.AffineIsometryEquiv.setStabilizer C) (a : frontier C) :
    (MathlibAnnex.AffineIsometryEquiv.frontierRestriction C T a : X) =
      (T : X ≃ᵃⁱ[ℝ] X) (a : X) := by
  rfl

namespace MathlibAnnex.AffineIsometryEquiv

/-- Unique affine extension, when supplied as an ordinary hypothesis, makes
the concrete restriction homomorphism bijective. -/
theorem frontierRestriction_bijective_of_extension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X)
    (hext : ∀ Δ : frontier C ≃ᵢ frontier C,
      ∃ T : X ≃ᵃⁱ[ℝ] X,
        (∀ a : frontier C, T (a : X) = (Δ a : X)) ∧
        T '' C = C ∧
        ∀ S : X ≃ᵃⁱ[ℝ] X,
          (∀ a : frontier C, S (a : X) = (Δ a : X)) → S = T) :
    Function.Bijective (frontierRestriction C) := by
  constructor
  · intro T S hTS
    obtain ⟨U, hU, hUC, huniq⟩ := hext (frontierRestriction C T)
    have hT : ∀ a : frontier C,
        (T : X ≃ᵃⁱ[ℝ] X) (a : X) = (frontierRestriction C T a : X) :=
      fun a => rfl
    have hS : ∀ a : frontier C,
        (S : X ≃ᵃⁱ[ℝ] X) (a : X) = (frontierRestriction C T a : X) := by
      intro a
      have hval := congrArg (fun Δ : frontier C ≃ᵢ frontier C => (Δ a : X)) hTS
      exact hval.symm
    apply Subtype.ext
    exact (huniq T hT).trans (huniq S hS).symm
  · intro Δ
    obtain ⟨T, hT, hTC, huniq⟩ := hext Δ
    refine ⟨⟨T, hTC⟩, ?_⟩
    apply _root_.IsometryEquiv.ext
    intro a
    apply Subtype.ext
    exact hT a

/-- The group equivalence induced by the actual frontier restriction, under
the explicit unique-extension hypothesis. -/
noncomputable def frontierRestrictionEquivOfExtension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X)
    (hext : ∀ Δ : frontier C ≃ᵢ frontier C,
      ∃ T : X ≃ᵃⁱ[ℝ] X,
        (∀ a : frontier C, T (a : X) = (Δ a : X)) ∧
        T '' C = C ∧
        ∀ S : X ≃ᵃⁱ[ℝ] X,
          (∀ a : frontier C, S (a : X) = (Δ a : X)) → S = T) :
    setStabilizer C ≃* (frontier C ≃ᵢ frontier C) :=
  { Equiv.ofBijective (frontierRestriction C)
      (frontierRestriction_bijective_of_extension C hext) with
    map_mul' := (frontierRestriction C).map_mul }

/-- This evaluation formula fixes the group equivalence to the concrete
restriction map and rules out an unrelated abstract group isomorphism. -/
theorem frontierRestrictionEquivOfExtension_apply
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X)
    (hext : ∀ Δ : frontier C ≃ᵢ frontier C,
      ∃ T : X ≃ᵃⁱ[ℝ] X,
        (∀ a : frontier C, T (a : X) = (Δ a : X)) ∧
        T '' C = C ∧
        ∀ S : X ≃ᵃⁱ[ℝ] X,
          (∀ a : frontier C, S (a : X) = (Δ a : X)) → S = T)
    (T : setStabilizer C) (a : frontier C) :
    (frontierRestrictionEquivOfExtension C hext T a : X) =
      (T : X ≃ᵃⁱ[ℝ] X) (a : X) := by
  rfl

end MathlibAnnex.AffineIsometryEquiv

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

noncomputable def MathlibAnnex.AffineIsometryEquiv.frontierRestrictionEquiv
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X]
    (C : Set X) (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty) :
    MathlibAnnex.AffineIsometryEquiv.setStabilizer C ≃*
      (frontier C ≃ᵢ frontier C) := by
  classical
  exact MathlibAnnex.AffineIsometryEquiv.frontierRestrictionEquivOfExtension C
    (fun Δ => MathlibAnnex.IsometryEquiv.exists_affine_extension_of_convex_frontier
      hCc hCv hCi hCc hCv hCi Δ)

theorem MathlibAnnex.AffineIsometryEquiv.frontierRestrictionEquiv_apply
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X]
    (C : Set X) (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (T : MathlibAnnex.AffineIsometryEquiv.setStabilizer C) (a : frontier C) :
    (MathlibAnnex.AffineIsometryEquiv.frontierRestrictionEquiv
      C hCc hCv hCi T a : X) = (T : X ≃ᵃⁱ[ℝ] X) (a : X) := by
  rfl
