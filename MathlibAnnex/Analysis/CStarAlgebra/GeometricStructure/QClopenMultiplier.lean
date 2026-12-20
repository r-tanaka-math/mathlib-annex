/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionOrder
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplier
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.LeftClosedSum

/-!
# Recognition of q-clopen projections as actual native multipliers

Two complementary q-closed projection families give complementary closed
left ideals in the original algebra. Their algebraic sum is closed by a
quantitative splitting estimate, and their supremum is the whole algebra
by the actual hull/annihilator correspondence. Thus multiplication by the
given projection preserves the original image on the right; star gives
the left side. The native double centralizer is the existing `ofIdealizer`.

This proves projection recognition, including its actual multiplier value.
It does not replace recognition for an arbitrary self-adjoint element
whose closed spectral projections need not be q-open.
-/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped NNReal
namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Complementary q-closed right annihilators generate the whole original
algebra. No two-sided ideal is substituted for either left ideal. -/
theorem coefficientProjectionLeftIdeal_sup_complement_eq_top
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)) :
    coefficientProjectionLeftIdeal q ⊔
      coefficientProjectionLeftIdeal
        (OperatorBoundedProduct.identity
          (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q) = ⊤ := by
  let e := OperatorBoundedProduct.identity
    (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i)
  let L := coefficientProjectionLeftIdeal q
  let K := coefficientProjectionLeftIdeal (e - q)
  let r := (L ⊔ K).qClosedProjection
  have hr : IsQClosedProjection r := (L ⊔ K).isQClosedProjection_qClosedProjection
  have hL : coefficientProjectionLeftIdeal q ≤ coefficientProjectionLeftIdeal r := by
    change L ≤ coefficientProjectionLeftIdeal (L ⊔ K).qClosedProjection
    rw [coefficientProjectionLeftIdeal_qClosedProjection]
    exact le_sup_left
  have hK : coefficientProjectionLeftIdeal (e - q) ≤ coefficientProjectionLeftIdeal r := by
    change K ≤ coefficientProjectionLeftIdeal (L ⊔ K).qClosedProjection
    rw [coefficientProjectionLeftIdeal_qClosedProjection]
    exact le_sup_right
  have hle := forall_le_of_coefficientProjectionLeftIdeal_le hr.isStarProjection hq hL
  have hcle := forall_le_of_coefficientProjectionLeftIdeal_le hr.isStarProjection hc hK
  have hrzero : r = 0 := by
    apply lp.ext
    funext i
    have hri := hr.isStarProjection.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i)
    have hqi := hq.isStarProjection.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i)
    have hci := hc.isStarProjection.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i)
    have hp : q i * r i = r i := (hri.le_iff_mul_eq_right hqi).mp (hle i)
    have hp' : (1 - q i) * r i = r i :=
      (hri.le_iff_mul_eq_right hci).mp (hcle i)
    calc
      r i = (1 - q i) * r i := hp'.symm
      _ = r i - q i * r i := by rw [sub_mul, one_mul]
      _ = 0 := by rw [hp, sub_self]
  change L ⊔ K = ⊤
  rw [← coefficientProjectionLeftIdeal_qClosedProjection (L ⊔ K)]
  change coefficientProjectionLeftIdeal r = ⊤
  rw [hrzero, coefficientProjectionLeftIdeal_zero]

/-- The exact decomposition lies in the original algebra. The two
components are in the displayed complementary annihilator ideals. -/
theorem exists_add_mem_coefficientProjectionLeftIdeal_complement
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q))
    (a : A) :
    ∃ x ∈ coefficientProjectionLeftIdeal q,
      ∃ y ∈ coefficientProjectionLeftIdeal
        (OperatorBoundedProduct.identity
          (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q),
        x + y = a := by
  let e := OperatorBoundedProduct.identity
    (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i)
  let L := coefficientProjectionLeftIdeal q
  let K := coefficientProjectionLeftIdeal (e - q)
  let C : ℝ≥0 := max ‖q‖₊ ‖e - q‖₊
  have hC : ∀ (x : L.toSubmodule) (y : K.toSubmodule),
      max ‖(x : A)‖ ‖(y : A)‖ ≤ C * ‖(x : A) + (y : A)‖ := by
    intro x y
    have hx : (coefficientProductEmbedding (A := A)) (x : A) * q = 0 :=
      (mem_coefficientProjectionLeftIdeal q x).mp x.property
    have hy : (coefficientProductEmbedding (A := A)) (y : A) * (e - q) = 0 :=
      (mem_coefficientProjectionLeftIdeal (e - q) y).mp y.property
    have hx' : (coefficientProductEmbedding (A := A)) (x : A) * (e - q) =
        (coefficientProductEmbedding (A := A)) (x : A) := by
      rw [mul_sub, OperatorBoundedProduct.mul_identity, hx, sub_zero]
    have hy' : (coefficientProductEmbedding (A := A)) (y : A) * q =
        (coefficientProductEmbedding (A := A)) (y : A) := by
      rw [mul_sub, OperatorBoundedProduct.mul_identity] at hy
      exact (sub_eq_zero.mp hy).symm
    have hsumx : (coefficientProductEmbedding (A := A)) ((x : A) + (y : A)) * (e - q) =
        (coefficientProductEmbedding (A := A)) (x : A) := by
      let E := coefficientProductEmbedding (A := A)
      have he := congrArg (fun v : CoefficientOperatorProduct A => v * (e - q))
        (E.map_add' (x : A) (y : A))
      have hd := add_mul (E x) (E y) (e - q)
      exact he.trans (hd.trans ((congrArg₂ (· + ·) hx' hy).trans (add_zero _)))
    have hsumy : (coefficientProductEmbedding (A := A)) ((x : A) + (y : A)) * q =
        (coefficientProductEmbedding (A := A)) (y : A) := by
      let E := coefficientProductEmbedding (A := A)
      have he := congrArg (fun v : CoefficientOperatorProduct A => v * q)
        (E.map_add' (x : A) (y : A))
      have hd := add_mul (E x) (E y) q
      exact he.trans (hd.trans ((congrArg₂ (· + ·) hx hy').trans (zero_add _)))
    have hcq : ‖q‖ ≤ (C : ℝ) := by exact_mod_cast (le_max_left ‖q‖₊ ‖e - q‖₊)
    have hcc : ‖e - q‖ ≤ (C : ℝ) := by exact_mod_cast (le_max_right ‖q‖₊ ‖e - q‖₊)
    apply max_le
    · calc
        ‖(x : A)‖ = ‖(coefficientProductEmbedding (A := A)) ((x : A) + (y : A)) * (e - q)‖ := by
          rw [hsumx, norm_coefficientProductEmbedding]
        _ ≤ ‖(coefficientProductEmbedding (A := A)) ((x : A) + (y : A))‖ * ‖e - q‖ := norm_mul_le _ _
        _ ≤ C * ‖(x : A) + (y : A)‖ := by
          rw [norm_coefficientProductEmbedding, mul_comm]
          exact mul_le_mul_of_nonneg_right hcc (norm_nonneg _)
    · calc
        ‖(y : A)‖ = ‖(coefficientProductEmbedding (A := A)) ((x : A) + (y : A)) * q‖ := by
          rw [hsumy, norm_coefficientProductEmbedding]
        _ ≤ ‖(coefficientProductEmbedding (A := A)) ((x : A) + (y : A))‖ * ‖q‖ := norm_mul_le _ _
        _ ≤ C * ‖(x : A) + (y : A)‖ := by
          rw [norm_coefficientProductEmbedding, mul_comm]
          exact mul_le_mul_of_nonneg_right hcq (norm_nonneg _)
  apply (ClosedLeftIdeal.mem_sup_iff_of_norm_add_bound L K C hC a).mp
  rw [coefficientProjectionLeftIdeal_sup_complement_eq_top q hq hc]
  exact ClosedLeftIdeal.mem_top a

/-- Right multiplication by the specified q-clopen projection has an
actual original-algebra value, not merely a bidual value. -/
theorem exists_coefficientProductEmbedding_eq_mul_qclopen
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q))
    (a : A) :
    ∃ b : A, (coefficientProductEmbedding (A := A)) b = (coefficientProductEmbedding (A := A)) a * q := by
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    exists_add_mem_coefficientProjectionLeftIdeal_complement q hq hc a
  have hx' := (mem_coefficientProjectionLeftIdeal q x).mp hx
  have hy' := (mem_coefficientProjectionLeftIdeal _ y).mp hy
  rw [mul_sub, OperatorBoundedProduct.mul_identity] at hy'
  refine ⟨y, ?_⟩
  let E := coefficientProductEmbedding (A := A)
  have he := congrArg (fun v : CoefficientOperatorProduct A => v * q) (E.map_add' x y)
  have hd := add_mul (E x) (E y) q
  have hv := (congrArg (fun v => v + (E y * q)) hx').trans (zero_add _)
  exact (sub_eq_zero.mp hy').trans (he.trans (hd.trans hv)).symm

/-- Star converts the same right action into the actual left action. -/
theorem exists_coefficientProductEmbedding_eq_qclopen_mul
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q))
    (a : A) :
    ∃ b : A, (coefficientProductEmbedding (A := A)) b = q * (coefficientProductEmbedding (A := A)) a := by
  obtain ⟨b, hb⟩ := exists_coefficientProductEmbedding_eq_mul_qclopen q hq hc (star a)
  refine ⟨star b, ?_⟩
  let E := coefficientProductEmbedding (A := A)
  have he := (E.map_star' b).trans (congrArg star hb)
  have hu := star_mul (E (star a)) q
  have ht := (congrArg star (E.map_star' a)).trans (star_star (E a))
  exact he.trans (hu.trans (congrArg₂ (· * ·) hq.isStarProjection.isSelfAdjoint.star_eq ht))

/-- Q-clopen recognition proves actual two-sided idealizer membership. -/
theorem qclopen_mem_coefficientProductEmbedding_rangeIdealizer
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)) :
    q ∈ (coefficientProductEmbedding (A := A)).rangeIdealizer :=
  ⟨exists_coefficientProductEmbedding_eq_qclopen_mul q hq hc,
    exists_coefficientProductEmbedding_eq_mul_qclopen q hq hc⟩

/-- The multiplier is the existing native double-centralizer construction,
not an axiom or a choice of an unspecified equivalent representation. -/
def qclopenMultiplier (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)) :
    DoubleCentralizer ℂ A :=
  DoubleCentralizer.ofIdealizer (coefficientProductEmbedding (A := A))
    (NonUnitalStarAlgHom.isometry _ coefficientProductEmbedding_injective)
    q (qclopen_mem_coefficientProductEmbedding_rangeIdealizer q hq hc)

@[simp]
theorem coefficientMultiplierEmbedding_qclopenMultiplier
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)) :
    (coefficientMultiplierEmbedding (A := A)) (qclopenMultiplier q hq hc) = q :=
  coefficientMultiplierEmbedding_ofIdealizer q
    (qclopen_mem_coefficientProductEmbedding_rangeIdealizer q hq hc)

theorem qclopen_mem_range_coefficientMultiplierEmbedding
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)) :
    q ∈ Set.range (coefficientMultiplierEmbedding (A := A)) :=
  ⟨qclopenMultiplier q hq hc, coefficientMultiplierEmbedding_qclopenMultiplier q hq hc⟩

/-- The recognized native multiplier is itself a star projection. -/
theorem isStarProjection_qclopenMultiplier
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q)) :
    IsStarProjection (qclopenMultiplier q hq hc) := by
  constructor
  · apply coefficientMultiplierEmbedding_injective (A := A)
    let v := qclopenMultiplier q hq hc
    have he := coefficientMultiplierEmbedding_qclopenMultiplier q hq hc
    have hm := (coefficientMultiplierEmbedding (A := A)).map_mul' v v
    exact hm.trans ((congrArg₂ (· * ·) he he).trans
      (hq.isStarProjection.isIdempotentElem.eq.trans he.symm))
  · apply coefficientMultiplierEmbedding_injective (A := A)
    have he := coefficientMultiplierEmbedding_qclopenMultiplier q hq hc
    have hs := (coefficientMultiplierEmbedding (A := A)).map_star' (qclopenMultiplier q hq hc)
    exact hs.trans ((congrArg star he).trans (hq.isStarProjection.isSelfAdjoint.star_eq.trans he.symm))

/-- Any other native multiplier with this same actual value is equal to
the constructed inverse, so the value does not depend on a witness choice. -/
theorem qclopenMultiplier_eq_of_embedding_eq
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (hc : IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) - q))
    (m : DoubleCentralizer ℂ A) (hm : (coefficientMultiplierEmbedding (A := A)) m = q) :
    qclopenMultiplier q hq hc = m := by
  apply coefficientMultiplierEmbedding_injective (A := A)
  rw [coefficientMultiplierEmbedding_qclopenMultiplier, hm]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
