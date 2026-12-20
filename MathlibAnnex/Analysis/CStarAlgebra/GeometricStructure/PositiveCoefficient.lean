/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MatrixCoefficient
import MathlibAnnex.Analysis.InnerProductSpace.MatrixCoefficient.Positive

/-!
# Positive diagonal coefficients in nonunital representations

The algebra order is the canonical spectral order, introduced locally in
each statement and proof. No additional order class, unit, irreducibility,
faithfulness, or nonzero-vector premise is imposed. The power `a²` is written
as `a * a`, which is meaningful in the genuinely nonunital algebra.

These are the positive vector-state vanishing identities used by the zero-set
argument. They do not assert the later pure-state transport or left-ideal hull
theorems.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positivity of a nonunital represented element is derived from its actual
star-square factorization. The order is local and canonical. -/
theorem isPositive_apply_of_nonneg (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ a : A, 0 ≤ a → (pi a).IsPositive := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (pi b)

/-- A nonunital representation sends the actual positive square root to
the actual positive square root of its image. -/
theorem map_cfc_sqrt_of_nonneg (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ a : A, 0 ≤ a → pi (CFC.sqrt a) = CFC.sqrt (pi a) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha
  have hroot : 0 ≤ pi (CFC.sqrt a) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_apply_of_nonneg pi (CFC.sqrt a) (CFC.sqrt_nonneg a))
  have hsquare : pi (CFC.sqrt a) * pi (CFC.sqrt a) = pi a := by
    rw [← map_mul, CFC.sqrt_mul_sqrt_self a ha]
  exact (CFC.sqrt_unique hsquare hroot).symm

/-- The nonunital Gram identity detects the actual represented vector kernel
without any positivity hypothesis on the original element. -/
theorem matrixCoefficient_self_star_mul_self_eq_zero_iff
    (pi : NonUnitalCStarRepresentation A H) (a : A) (xi : H) :
    matrixCoefficient pi xi xi (star a * a) = 0 ↔ pi a xi = 0 := by
  rw [matrixCoefficient_star_mul]
  exact inner_self_eq_zero

/-- A self-adjoint element has the same star-square and ordinary-square
diagonal coefficient. This statement uses multiplication, not a unit. -/
theorem matrixCoefficient_self_mul_self_eq_zero_iff
    (pi : NonUnitalCStarRepresentation A H) (a : A)
    (ha : IsSelfAdjoint a) (xi : H) :
    matrixCoefficient pi xi xi (a * a) = 0 ↔ pi a xi = 0 := by
  simpa only [ha.star_eq] using
    matrixCoefficient_self_star_mul_self_eq_zero_iff pi a xi

/-- Positive diagonal vanishing is vanishing of the represented actual
algebra square root at the same vector. -/
theorem matrixCoefficient_self_eq_zero_iff_sqrt_apply_eq_zero
    (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ (a : A), 0 ≤ a → ∀ xi : H,
      matrixCoefficient pi xi xi a = 0 ↔ pi (CFC.sqrt a) xi = 0 := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha xi
  rw [map_cfc_sqrt_of_nonneg pi a ha]
  exact (isPositive_apply_of_nonneg pi a ha).inner_apply_eq_zero_iff_sqrt_apply_eq_zero xi

/-- For a positive element, diagonal vanishing also detects the represented
element itself. The square-root step is supplied by the operator theorem. -/
theorem matrixCoefficient_self_eq_zero_iff_apply_eq_zero
    (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ (a : A), 0 ≤ a → ∀ xi : H,
      matrixCoefficient pi xi xi a = 0 ↔ pi a xi = 0 := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha xi
  exact (isPositive_apply_of_nonneg pi a ha).inner_apply_eq_zero_iff_apply_eq_zero xi

/-- The represented algebra square root and element have the same actual
vector kernel. This is a separate assertion from diagonal vanishing. -/
theorem sqrt_apply_eq_zero_iff_apply_eq_zero
    (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ (a : A), 0 ≤ a → ∀ xi : H,
      pi (CFC.sqrt a) xi = 0 ↔ pi a xi = 0 := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha xi
  rw [map_cfc_sqrt_of_nonneg pi a ha]
  exact (isPositive_apply_of_nonneg pi a ha).sqrt_apply_eq_zero_iff_apply_eq_zero xi

/-- For positive `a`, the two diagonal zero sets for `a` and `a²` agree. -/
theorem matrixCoefficient_self_eq_zero_iff_mul_self_eq_zero
    (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ (a : A), 0 ≤ a → ∀ xi : H,
      matrixCoefficient pi xi xi a = 0 ↔
        matrixCoefficient pi xi xi (a * a) = 0 := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha xi
  exact (matrixCoefficient_self_eq_zero_iff_apply_eq_zero pi a ha xi).trans
    (matrixCoefficient_self_mul_self_eq_zero_iff pi a ha.isSelfAdjoint xi).symm

/-- The zero set is the carrier of the existing represented operator kernel. -/
theorem setOf_matrixCoefficient_self_eq_zero_eq_ker
    (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ (a : A), 0 ≤ a →
      {xi : H | matrixCoefficient pi xi xi a = 0} = ((pi a).ker : Set H) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha
  ext xi
  exact matrixCoefficient_self_eq_zero_iff_apply_eq_zero pi a ha xi

/-- The vector zero sets for a positive element and its square agree,
including the zero element and the zero representation. -/
theorem setOf_matrixCoefficient_self_eq_zero_eq_mul_self
    (pi : NonUnitalCStarRepresentation A H) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∀ (a : A), 0 ≤ a →
      {xi : H | matrixCoefficient pi xi xi a = 0} =
        {xi : H | matrixCoefficient pi xi xi (a * a) = 0} := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha
  ext xi
  exact matrixCoefficient_self_eq_zero_iff_mul_self_eq_zero pi a ha xi

/-- The zero element gives the entire actual vector carrier. -/
@[simp]
theorem setOf_matrixCoefficient_self_zero_eq_univ
    (pi : NonUnitalCStarRepresentation A H) :
    {xi : H | matrixCoefficient pi xi xi 0 = 0} = Set.univ := by
  ext xi
  simp only [Set.mem_setOf_eq, matrixCoefficient_apply, map_zero,
    ContinuousLinearMap.zero_apply, inner_zero_right, Set.mem_univ, iff_self]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
