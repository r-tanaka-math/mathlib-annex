/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.EssentialIdeal
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.LeftComap
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplier
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedIdealEquiv

/-!
# Recovering the original ideal from its actual atomic action

Among the norm-closed left ideals of `DoubleCentralizer ℂ A`, the original
copy of `A` is the smallest one whose action in every original irreducible
coordinate is nondegenerate.  This is a statement about the specified
original representations, and is stronger information than essentiality
inside the multiplier algebra alone.

The proof pulls the given ideal back to `A`, uses its already constructed
actual q-closed annihilator projection, and applies nondegeneracy.  No
irreducible component of the multiplier quotient is silently treated as
an original component of `A`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

open Set
open MathlibAnnex.Analysis.CStarAlgebra
open MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace DoubleCentralizer

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Pullback of a specified multiplier left ideal to the actual original
algebra.  The underlying carrier is precisely the inverse image by `coeHom`. -/
def originalPreimage (L : ClosedLeftIdeal (DoubleCentralizer ℂ A)) : ClosedLeftIdeal A :=
  L.comap (coeHom (𝕜 := ℂ) (A := A))

@[simp]
theorem mem_originalPreimage (L : ClosedLeftIdeal (DoubleCentralizer ℂ A)) (a : A) :
    a ∈ (originalPreimage L) ↔ coeHom (𝕜 := ℂ) (A := A) a ∈ L := Iff.rfl

/-- The q-closed projection of the actual inverse-image ideal is
annihilated by every multiplier in the specified ideal. -/
theorem multiplierEmbedding_mul_qClosedProjection_originalPreimage_eq_zero
    (L : ClosedLeftIdeal (DoubleCentralizer ℂ A))
    {m : DoubleCentralizer ℂ A} (hm : m ∈ L) :
    (coefficientMultiplierEmbedding (A := A)) m * (originalPreimage L).qClosedProjection = 0 := by
  apply eq_of_forall_coefficientProductEmbedding_mul_eq (A := A)
  intro a
  have ham : m.snd a ∈ (originalPreimage L) := by
    change coeHom (𝕜 := ℂ) (A := A) (m.snd a) ∈ L
    rw [← coeHom_mul]
    exact L.mul_mem_left (coeHom a) hm
  calc
    (coefficientProductEmbedding (A := A)) a *
        ((coefficientMultiplierEmbedding (A := A)) m * (originalPreimage L).qClosedProjection) =
      ((coefficientProductEmbedding (A := A)) a * (coefficientMultiplierEmbedding (A := A)) m) *
        (originalPreimage L).qClosedProjection := (mul_assoc _ _ _).symm
    _ = (coefficientProductEmbedding (A := A)) (m.snd a) * (originalPreimage L).qClosedProjection := by
      rw [mul_coefficientMultiplierEmbedding m a]
    _ = 0 :=
      (mem_iff_coefficientProductEmbedding_mul_qClosedProjection_eq_zero
        (originalPreimage L) (m.snd a)).mp ham
    _ = (coefficientProductEmbedding (A := A)) a * 0 := (mul_zero _).symm

/-- A multiplier left ideal with zero common right annihilator in the
specified original atomic product contains the original algebra. -/
theorem originalClosedLeftIdeal_le_of_atomic_annihilator_eq_zero
    (L : ClosedLeftIdeal (DoubleCentralizer ℂ A))
    (hL : ∀ X : CoefficientOperatorProduct A,
      (∀ m ∈ L, (coefficientMultiplierEmbedding (A := A)) m * X = 0) → X = 0) :
    originalClosedLeftIdeal (A := A) ≤ L := by
  have hq : (originalPreimage L).qClosedProjection = 0 := hL _ (fun _ hm =>
    multiplierEmbedding_mul_qClosedProjection_originalPreimage_eq_zero L hm)
  rintro m ⟨a, rfl⟩
  change a ∈ (originalPreimage L)
  apply (mem_iff_coefficientProductEmbedding_mul_qClosedProjection_eq_zero
    (originalPreimage L) a).mpr
  rw [hq, mul_zero]

/-- The zero-annihilator condition is equivalent to containing the
specified original ideal.  Arbitrary essential ideals of `M(A)` are not
substituted for this atomic condition. -/
theorem originalClosedLeftIdeal_le_iff_atomic_annihilator_eq_zero
    (L : ClosedLeftIdeal (DoubleCentralizer ℂ A)) :
    originalClosedLeftIdeal (A := A) ≤ L ↔
      ∀ X : CoefficientOperatorProduct A,
        (∀ m ∈ L, (coefficientMultiplierEmbedding (A := A)) m * X = 0) → X = 0 := by
  constructor
  · intro h X hX
    apply eq_of_forall_coefficientProductEmbedding_mul_eq (A := A)
    intro a
    have hm : coeHom (𝕜 := ℂ) (A := A) a ∈ L := h ⟨a, rfl⟩
    simpa only [coefficientMultiplierEmbedding_coeHom, mul_zero] using hX _ hm
  · exact originalClosedLeftIdeal_le_of_atomic_annihilator_eq_zero L

/-- The corresponding formulation uses the literal coordinate operators
and all vectors, including zero vectors. -/
theorem originalClosedLeftIdeal_le_of_coordinate_nondegenerate
    (L : ClosedLeftIdeal (DoubleCentralizer ℂ A))
    (hL : ∀ (i : CoefficientComponentIndex A) (xi : CoefficientComponentHilbert i),
      (∀ m ∈ L, (coefficientMultiplierEmbedding (A := A)) m i xi = 0) → xi = 0) :
    originalClosedLeftIdeal (A := A) ≤ L := by
  apply originalClosedLeftIdeal_le_of_atomic_annihilator_eq_zero L
  intro X hX
  apply lp.ext
  funext i
  apply ContinuousLinearMap.ext
  intro xi
  exact hL i (X i xi) (fun m hm => congrArg
    (fun Z : CoefficientOperatorProduct A => Z i xi) (hX m hm))

/-- Conversely any ideal containing the original copy has a
nondegenerate action on every actual original component. -/
theorem originalClosedLeftIdeal_le_iff_coordinate_nondegenerate
    (L : ClosedLeftIdeal (DoubleCentralizer ℂ A)) :
    originalClosedLeftIdeal (A := A) ≤ L ↔
      ∀ (i : CoefficientComponentIndex A) (xi : CoefficientComponentHilbert i),
        (∀ m ∈ L, (coefficientMultiplierEmbedding (A := A)) m i xi = 0) → xi = 0 := by
  constructor
  · intro h i xi hxi
    apply isNondegenerate_of_isIrreducible
      (coefficientComponentRepresentation i) (isIrreducible_coefficientComponentRepresentation i)
    intro a
    have hm : coeHom (𝕜 := ℂ) (A := A) a ∈ L := h ⟨a, rfl⟩
    simpa only [coefficientMultiplierEmbedding_coeHom,
      coefficientProductEmbedding_apply] using hxi _ hm
  · exact originalClosedLeftIdeal_le_of_coordinate_nondegenerate L

end DoubleCentralizer
