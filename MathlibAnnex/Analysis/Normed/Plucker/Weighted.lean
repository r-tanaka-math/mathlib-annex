-- W00 frozen definition seed. Owner A; NOT_ELABORATED / NOT_COMPILED.
-- New definitions only. This is not a theorem proof or a qualification receipt.
import MathlibAnnex.Analysis.Convex.PluckerBody
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace MathlibAnnex

namespace Matrix

/-- Maximal minors multiplied by an independent real weight. -/
def volumeScaledMaximalMinors {n N : ℕ} (w : ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) :
    MaximalMinorIndex n (Fin N) → ℝ :=
  w • maximalMinors (LinearMap.toMatrix' A.toLinearMap)

end Matrix

namespace PluckerBody

/-- Both signs of independently weighted maximal minors of contractions. -/
def weightedGenerators {n : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) (N : ℕ) :
    Set (Matrix.MaximalMinorIndex n (Fin N) → ℝ) :=
  {z | ∃ A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ),
    M.IsContraction A ∧
      (z = Matrix.volumeScaledMaximalMinors w A ∨
        z = -Matrix.volumeScaledMaximalMinors w A)}

/-- The convex hull of the independently weighted signed raw generators. -/
def weightedBody {n : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ) (N : ℕ) :
    Set (Matrix.MaximalMinorIndex n (Fin N) → ℝ) :=
  convexHull ℝ (weightedGenerators M w N)

end PluckerBody

namespace Plucker

/-- Derivative maximal minors with an explicit scalar weight. -/
def weightedDerivativeGenerator {n N : ℕ} (w : ℝ)
    (F : (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    Matrix.MaximalMinorIndex n (Fin N) → ℝ :=
  Matrix.volumeScaledMaximalMinors w (fderiv ℝ F x)

/-- The average over a set, weighted by that set's coordinate volume. -/
def derivativeAverageOn {n N : ℕ} (C : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin N → ℝ)) :
    Matrix.MaximalMinorIndex n (Fin N) → ℝ :=
  ⨍ x in C, weightedDerivativeGenerator (volume C).toReal F x ∂volume

end Plucker
end MathlibAnnex
