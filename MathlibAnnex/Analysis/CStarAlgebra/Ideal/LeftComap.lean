/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.ClosedLeft
import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Inverse images of actual norm-closed left ideals -/

set_option autoImplicit false
open scoped CStarAlgebra
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- Inverse image under an actual nonunital star-algebra homomorphism.
Continuity is supplied by the native C-star homomorphism API. -/
def comap (L : ClosedLeftIdeal B) (f : A →⋆ₙₐ[ℂ] B) : ClosedLeftIdeal A where
  toSubmodule := L.toSubmodule.comap (f : A →ₗ[ℂ] B)
  mul_mem_left' a b hb := by
    change f (a * b) ∈ L
    rw [map_mul]
    exact L.mul_mem_left (f a) hb
  isClosed' := L.isClosed.preimage (map_continuous f)

@[simp]
theorem mem_comap (L : ClosedLeftIdeal B) (f : A →⋆ₙₐ[ℂ] B) (a : A) :
    a ∈ L.comap f ↔ f a ∈ L := Iff.rfl

@[simp]
theorem comap_comp (L : ClosedLeftIdeal C) (g : B →⋆ₙₐ[ℂ] C)
    (f : A →⋆ₙₐ[ℂ] B) : L.comap (g.comp f) = (L.comap g).comap f := by
  ext a
  rfl

@[simp]
theorem comap_top (f : A →⋆ₙₐ[ℂ] B) :
    (⊤ : ClosedLeftIdeal B).comap f = ⊤ := by
  ext a
  simp only [mem_comap, mem_top, iff_true]

theorem comap_mono (f : A →⋆ₙₐ[ℂ] B) {L K : ClosedLeftIdeal B} (h : L ≤ K) :
    L.comap f ≤ K.comap f := fun _ ha => h ha

end MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal
