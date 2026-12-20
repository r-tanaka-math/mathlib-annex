/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Defs

/-!
# Compatible inverse maps with componentwise coordinate interchange

The two maps on each component are actual equivalences. The inverse pair
uses their actual inverses, interchanged precisely on the specified components.
No topology or restriction on the set of interchanged components is involved.
The set-family result is a general composition lemma; an application to pure
state hulls must independently supply the four forward hull-preservation laws.
-/

set_option autoImplicit false

universe u v w

namespace Equiv

variable {I : Type u} {X : I → Type v} {Y : I → Type w}

/-- The first compatible inverse: `F⁻¹` without interchange and `G⁻¹` with it. -/
def sigmaSwapInverseLeft (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) :
    (Σ i, Y i) ≃ (Σ i, X i) :=
  Equiv.sigmaCongrRight fun i => if swap i then (G i).symm else (F i).symm

/-- The second compatible inverse: `G⁻¹` without interchange and `F⁻¹` with it. -/
def sigmaSwapInverseRight (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) :
    (Σ i, Y i) ≃ (Σ i, X i) :=
  Equiv.sigmaCongrRight fun i => if swap i then (F i).symm else (G i).symm

/-- The actual component-preserving composite `H ∘ F`. -/
def sigmaSwapCompositeLeft (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) :
    (Σ i, X i) ≃ (Σ i, X i) :=
  (Equiv.sigmaCongrRight F).trans (sigmaSwapInverseLeft F G swap)

/-- The actual component-preserving composite `K ∘ G`. -/
def sigmaSwapCompositeRight (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) :
    (Σ i, X i) ≃ (Σ i, X i) :=
  (Equiv.sigmaCongrRight G).trans (sigmaSwapInverseRight F G swap)

@[simp] theorem sigmaSwapInverseLeft_apply
    (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) (i : I) (y : Y i) :
    sigmaSwapInverseLeft F G swap ⟨i, y⟩ =
      ⟨i, if swap i then (G i).symm y else (F i).symm y⟩ := by
  cases h : swap i <;> simp [sigmaSwapInverseLeft, h]

@[simp] theorem sigmaSwapInverseRight_apply
    (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) (i : I) (y : Y i) :
    sigmaSwapInverseRight F G swap ⟨i, y⟩ =
      ⟨i, if swap i then (F i).symm y else (G i).symm y⟩ := by
  cases h : swap i <;> simp [sigmaSwapInverseRight, h]

/-- `Q = P⁻¹` for the same four componentwise maps. -/
theorem sigmaSwapCompositeRight_eq_symm
    (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) :
    sigmaSwapCompositeRight F G swap = (sigmaSwapCompositeLeft F G swap).symm := by
  apply Equiv.ext
  rintro ⟨i, x⟩
  cases h : swap i <;>
    simp [Equiv.sigmaCongrRight, sigmaSwapCompositeLeft, sigmaSwapCompositeRight,
      sigmaSwapInverseLeft, sigmaSwapInverseRight, h]

/-- `F⁻¹ = Q ∘ H`; the inverse is expressed using forward compositions of
the same four maps, including on interchanged components. -/
theorem sigmaCongrRight_symm_eq_swapInverseLeft_trans
    (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) :
    (Equiv.sigmaCongrRight F).symm =
      (sigmaSwapInverseLeft F G swap).trans (sigmaSwapCompositeRight F G swap) := by
  apply Equiv.ext
  rintro ⟨i, y⟩
  cases h : swap i <;>
    simp [Equiv.sigmaCongrRight, sigmaSwapCompositeRight, sigmaSwapInverseLeft, sigmaSwapInverseRight, h]

/-- `G⁻¹ = P ∘ K`, with the compatible reverse witnesses. -/
theorem sigmaCongrRight_symm_eq_swapInverseRight_trans
    (F G : ∀ i, X i ≃ Y i) (swap : I → Bool) :
    (Equiv.sigmaCongrRight G).symm =
      (sigmaSwapInverseRight F G swap).trans (sigmaSwapCompositeLeft F G swap) := by
  apply Equiv.ext
  rintro ⟨i, y⟩
  cases h : swap i <;>
    simp [Equiv.sigmaCongrRight, sigmaSwapCompositeLeft, sigmaSwapInverseLeft, sigmaSwapInverseRight, h]

/-- Four forward set-family preservation laws imply exact family image
equalities for both original maps. This uses the displayed compatible inverse
formulas and does not assume reverse preservation of either original map. -/
theorem image_family_eq_of_componentwise_swap
    (F G : ∀ i, X i ≃ Y i) (swap : I → Bool)
    (CA : Set (Set (Σ i, X i))) (CB : Set (Set (Σ i, Y i)))
    (hF : Set.MapsTo (Set.image (Equiv.sigmaCongrRight F)) CA CB)
    (hG : Set.MapsTo (Set.image (Equiv.sigmaCongrRight G)) CA CB)
    (hH : Set.MapsTo (Set.image (sigmaSwapInverseLeft F G swap)) CB CA)
    (hK : Set.MapsTo (Set.image (sigmaSwapInverseRight F G swap)) CB CA) :
    Set.image (Set.image (Equiv.sigmaCongrRight F)) CA = CB ∧
      Set.image (Set.image (Equiv.sigmaCongrRight G)) CA = CB := by
  have hP : Set.MapsTo (Set.image (sigmaSwapCompositeLeft F G swap)) CA CA := by
    intro S hS
    change (fun x => sigmaSwapInverseLeft F G swap (Equiv.sigmaCongrRight F x)) '' S ∈ CA
    simpa only [Set.image_image] using hH (hF hS)
  have hQ : Set.MapsTo (Set.image (sigmaSwapCompositeRight F G swap)) CA CA := by
    intro S hS
    change (fun x => sigmaSwapInverseRight F G swap (Equiv.sigmaCongrRight G x)) '' S ∈ CA
    simpa only [Set.image_image] using hK (hG hS)
  have hFinv : Set.MapsTo (Set.image (Equiv.sigmaCongrRight F).symm) CB CA := by
    intro S hS
    rw [sigmaCongrRight_symm_eq_swapInverseLeft_trans F G swap]
    change (fun x => sigmaSwapCompositeRight F G swap (sigmaSwapInverseLeft F G swap x)) '' S ∈ CA
    simpa only [Set.image_image] using hQ (hH hS)
  have hGinv : Set.MapsTo (Set.image (Equiv.sigmaCongrRight G).symm) CB CA := by
    intro S hS
    rw [sigmaCongrRight_symm_eq_swapInverseRight_trans F G swap]
    change (fun x => sigmaSwapCompositeLeft F G swap (sigmaSwapInverseRight F G swap x)) '' S ∈ CA
    simpa only [Set.image_image] using hP (hK hS)
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨S, hS, rfl⟩
      exact hF hS
    · intro S hS
      refine ⟨(Equiv.sigmaCongrRight F).symm '' S, hFinv hS, ?_⟩
      simp only [Set.image_image, Equiv.apply_symm_apply, Set.image_id']
  · apply Set.Subset.antisymm
    · rintro _ ⟨S, hS, rfl⟩
      exact hG hS
    · intro S hS
      refine ⟨(Equiv.sigmaCongrRight G).symm '' S, hGinv hS, ?_⟩
      simp only [Set.image_image, Equiv.apply_symm_apply, Set.image_id']

end Equiv
