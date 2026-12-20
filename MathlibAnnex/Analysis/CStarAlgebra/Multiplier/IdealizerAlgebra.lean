/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.Idealizer
import Mathlib.Algebra.Star.NonUnitalSubalgebra

/-!
# The algebra of actual image idealizers

This bundles the same two-sided image idealizer used by `ofIdealizer`.
No closure or alternative multiplier predicate is inserted.
-/

set_option autoImplicit false
noncomputable section

namespace NonUnitalStarAlgHom

universe u v
variable {A : Type u} {D : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

theorem add_mem_rangeIdealizer (f : A →⋆ₙₐ[ℂ] D) {X Y : D}
    (hX : X ∈ f.rangeIdealizer) (hY : Y ∈ f.rangeIdealizer) :
    X + Y ∈ f.rangeIdealizer := by
  constructor
  · intro a
    obtain ⟨b, hb⟩ := hX.1 a
    obtain ⟨c, hc⟩ := hY.1 a
    exact ⟨b + c, by rw [map_add, hb, hc, add_mul]⟩
  · intro a
    obtain ⟨b, hb⟩ := hX.2 a
    obtain ⟨c, hc⟩ := hY.2 a
    exact ⟨b + c, by rw [map_add, hb, hc, mul_add]⟩

theorem smul_mem_rangeIdealizer (f : A →⋆ₙₐ[ℂ] D) (c : ℂ) {X : D}
    (hX : X ∈ f.rangeIdealizer) : c • X ∈ f.rangeIdealizer := by
  constructor
  · intro a
    obtain ⟨b, hb⟩ := hX.1 a
    exact ⟨c • b, by rw [map_smul, hb, smul_mul_assoc]⟩
  · intro a
    obtain ⟨b, hb⟩ := hX.2 a
    exact ⟨c • b, by rw [map_smul, hb, mul_smul_comm]⟩

theorem mul_mem_rangeIdealizer (f : A →⋆ₙₐ[ℂ] D) {X Y : D}
    (hX : X ∈ f.rangeIdealizer) (hY : Y ∈ f.rangeIdealizer) :
    X * Y ∈ f.rangeIdealizer := by
  constructor
  · intro a
    obtain ⟨b, hb⟩ := hY.1 a
    obtain ⟨c, hc⟩ := hX.1 b
    exact ⟨c, by rw [hc, hb, mul_assoc]⟩
  · intro a
    obtain ⟨b, hb⟩ := hX.2 a
    obtain ⟨c, hc⟩ := hY.2 b
    exact ⟨c, by rw [hc, hb, mul_assoc]⟩

theorem star_mem_rangeIdealizer (f : A →⋆ₙₐ[ℂ] D) {X : D}
    (hX : X ∈ f.rangeIdealizer) : star X ∈ f.rangeIdealizer := by
  constructor
  · intro a
    obtain ⟨b, hb⟩ := hX.2 (star a)
    refine ⟨star b, ?_⟩
    rw [map_star, hb, star_mul, map_star, star_star]
  · intro a
    obtain ⟨b, hb⟩ := hX.1 (star a)
    refine ⟨star b, ?_⟩
    rw [map_star, hb, star_mul, map_star, star_star]

/-- The existing actual range idealizer, with its proved algebra operations. -/
def rangeIdealizerSubalgebra (f : A →⋆ₙₐ[ℂ] D) : NonUnitalStarSubalgebra ℂ D where
  carrier := f.rangeIdealizer
  zero_mem' := f.zero_mem_rangeIdealizer
  add_mem' := by
    intro X Y hX hY
    exact f.add_mem_rangeIdealizer hX hY
  mul_mem' := by
    intro X Y hX hY
    exact f.mul_mem_rangeIdealizer hX hY
  smul_mem' := by
    intro c X hX
    exact f.smul_mem_rangeIdealizer c hX
  star_mem' := by
    intro X hX
    exact f.star_mem_rangeIdealizer hX

@[simp]
theorem mem_rangeIdealizerSubalgebra (f : A →⋆ₙₐ[ℂ] D) (X : D) :
    X ∈ f.rangeIdealizerSubalgebra ↔ X ∈ f.rangeIdealizer := Iff.rfl

end NonUnitalStarAlgHom
