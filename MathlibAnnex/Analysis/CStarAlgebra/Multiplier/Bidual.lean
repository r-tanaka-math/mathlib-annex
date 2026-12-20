/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.Multiplier
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.EnvelopingEquivalence

/-!
# Native double centralizers in the actual Banach bidual

The element associated with a native double centralizer is `L**(1)` in the
literal strong double dual.  Its left and right actions on the original
algebra are proved from centrality.  No unit, nontriviality, or separability
of the original algebra is required.
-/

set_option autoImplicit false
noncomputable section

open MathlibAnnex.WeakCompact MathlibAnnex.RepresentedBidual
open MathlibAnnex.Analysis.CStarAlgebra

namespace DoubleCentralizer

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- A left centralizer is a right module map. This follows from the native
two-sided centrality condition, including in the zero algebra. -/
theorem fst_mul (m : DoubleCentralizer ℂ A) (a b : A) :
    m.fst (a * b) = m.fst a * b := by
  let z := m.fst (a * b) - m.fst a * b
  have hz : star z * z = 0 := by
    dsimp only [z] at *
    rw [mul_sub, ← m.central _ (a * b), ← mul_assoc,
      m.central _ a, mul_assoc, sub_self]
  have hn : ‖z‖ * ‖z‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

/-- The right centralizer is a left module map, with the native orientation. -/
theorem snd_mul (m : DoubleCentralizer ℂ A) (a b : A) :
    m.snd (a * b) = a * m.snd b := by
  let z := m.snd (a * b) - a * m.snd b
  have hz : z * star z = 0 := by
    dsimp only [z] at *
    rw [sub_mul, m.central (a * b), mul_assoc,
      ← m.central b, ← mul_assoc, sub_self]
  have hn : ‖z‖ * ‖z‖ = 0 := by
    calc
      ‖z‖ * ‖z‖ = ‖star (star z) * star z‖ := by
        rw [CStarRing.norm_star_mul_self, norm_star]
      _ = 0 := by rw [star_star, hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

variable [PartialOrder A] [StarOrderedRing A]

/-- The actual bidual value of a native multiplier. -/
def bidualValue (m : DoubleCentralizer ℂ A) : StrongDual ℂ (StrongDual ℂ A) :=
  bidualMap m.fst (bidualUnit (A := A))

@[simp]
theorem bidualValue_apply (m : DoubleCentralizer ℂ A) (f : StrongDual ℂ A) :
    m.bidualValue f = bidualUnit (A := A) (f.comp m.fst) := rfl

/-- Multiplication on the right by an actual element recovers the native
left action. -/
theorem bidualValue_mul_canonical (m : DoubleCentralizer ℂ A) (a : A) :
    arensProduct m.bidualValue (NormedSpace.inclusionInDoubleDual ℂ A a) =
      NormedSpace.inclusionInDoubleDual ℂ A (m.fst a) := by
  let R : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip a
  have hLR : R.comp m.fst = m.fst.comp R := by
    ext b
    exact (m.fst_mul b a).symm
  calc
    arensProduct m.bidualValue (NormedSpace.inclusionInDoubleDual ℂ A a) =
        bidualMap R (bidualMap m.fst (bidualUnit (A := A))) :=
      arensProduct_canonical_right _ a
    _ = bidualMap (R.comp m.fst) (bidualUnit (A := A)) := by
      rw [bidualMap_comp, ContinuousLinearMap.comp_apply]
    _ = bidualMap (m.fst.comp R) (bidualUnit (A := A)) := by rw [hLR]
    _ = bidualMap m.fst
        (arensProduct (bidualUnit (A := A)) (NormedSpace.inclusionInDoubleDual ℂ A a)) := by
      rw [arensProduct_canonical_right, bidualMap_comp, ContinuousLinearMap.comp_apply]
    _ = NormedSpace.inclusionInDoubleDual ℂ A (m.fst a) := by
      rw [arensProduct_bidualUnit_left, bidualMap_canonical]

/-- Multiplication on the left by the same actual element recovers the
native right action, without reversing the idealizer convention. -/
theorem canonical_mul_bidualValue (m : DoubleCentralizer ℂ A) (a : A) :
    arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a) m.bidualValue =
      NormedSpace.inclusionInDoubleDual ℂ A (m.snd a) := by
  have hL : (ContinuousLinearMap.mul ℂ A a).comp m.fst =
      ContinuousLinearMap.mul ℂ A (m.snd a) := by
    ext b
    exact (m.central a b).symm
  calc
    arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a) m.bidualValue =
        bidualMap (ContinuousLinearMap.mul ℂ A a)
          (bidualMap m.fst (bidualUnit (A := A))) := arensProduct_canonical_left a _
    _ = bidualMap ((ContinuousLinearMap.mul ℂ A a).comp m.fst)
        (bidualUnit (A := A)) := by
      rw [bidualMap_comp, ContinuousLinearMap.comp_apply]
    _ = bidualMap (ContinuousLinearMap.mul ℂ A (m.snd a))
        (bidualUnit (A := A)) := by rw [hL]
    _ = arensProduct (NormedSpace.inclusionInDoubleDual ℂ A (m.snd a))
        (bidualUnit (A := A)) := (arensProduct_canonical_left _ _).symm
    _ = NormedSpace.inclusionInDoubleDual ℂ A (m.snd a) := arensProduct_bidualUnit_right _

@[simp]
theorem bidualValue_zero : (0 : DoubleCentralizer ℂ A).bidualValue = 0 := by
  ext f
  simp [bidualValue, bidualMap_apply, zero_fst]

@[simp]
theorem bidualValue_one : (1 : DoubleCentralizer ℂ A).bidualValue = bidualUnit (A := A) := by
  ext f
  rfl

@[simp]
theorem bidualValue_coeHom (a : A) :
    (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a).bidualValue =
      NormedSpace.inclusionInDoubleDual ℂ A a := by
  change bidualMap (ContinuousLinearMap.mul ℂ A a) (bidualUnit (A := A)) = _
  rw [← arensProduct_canonical_left, arensProduct_bidualUnit_right]

/-- The literal bidual realization is faithful because its action recovers
both native components. -/
theorem bidualValue_injective :
    Function.Injective (bidualValue (A := A)) := by
  intro m n h
  apply DoubleCentralizer.ext ℂ A
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro a
    apply (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℂ) (E := A)).injective
    change NormedSpace.inclusionInDoubleDual ℂ A (m.fst a) = NormedSpace.inclusionInDoubleDual ℂ A (n.fst a)
    rw [← bidualValue_mul_canonical, ← bidualValue_mul_canonical, h]
  · apply ContinuousLinearMap.ext
    intro a
    apply (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℂ) (E := A)).injective
    change NormedSpace.inclusionInDoubleDual ℂ A (m.snd a) = NormedSpace.inclusionInDoubleDual ℂ A (n.snd a)
    rw [← canonical_mul_bidualValue, ← canonical_mul_bidualValue, h]

end DoubleCentralizer
