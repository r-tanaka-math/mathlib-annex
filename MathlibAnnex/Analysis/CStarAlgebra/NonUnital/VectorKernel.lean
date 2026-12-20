/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.PureStateGNS
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LeftIdealHull

/-!
# Actual vector kernels as closed left ideals

The carrier is `pi a xi = 0`, and never `pi a = 0`. The general construction
does not assume that the representation is faithful, irreducible, or nonzero,
or that the vector has norm one. The GNS specialization uses the same canonical
vector and the same original-algebra action constructed from a pure state.
-/

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace NonUnitalCStarRepresentation

/-- The null left ideal of a diagonal coefficient, with its actual vector
kernel identified by `mem_vectorKernel`. -/
def vectorKernel (pi : NonUnitalCStarRepresentation A H) (xi : H) :
    ClosedLeftIdeal A :=
  positiveFunctionalNullIdeal (matrixCoefficient pi xi xi)
    (matrixCoefficient_self_nonnegative pi xi)

@[simp]
theorem mem_vectorKernel (pi : NonUnitalCStarRepresentation A H) (xi : H) (a : A) :
    a ∈ vectorKernel pi xi ↔ pi a xi = 0 :=
  matrixCoefficient_self_star_mul_self_eq_zero_iff pi a xi

theorem coe_vectorKernel (pi : NonUnitalCStarRepresentation A H) (xi : H) :
    (vectorKernel pi xi : Set A) = {a : A | pi a xi = 0} := by
  ext a
  exact mem_vectorKernel pi xi a

@[simp]
theorem vectorKernel_zero (pi : NonUnitalCStarRepresentation A H) :
    vectorKernel pi (0 : H) = ⊤ := by
  apply ClosedLeftIdeal.ext
  intro a
  simp only [mem_vectorKernel, map_zero, ClosedLeftIdeal.mem_top, iff_self]

@[simp]
theorem vectorKernel_zero_representation (xi : H) :
    vectorKernel (0 : NonUnitalCStarRepresentation A H) xi = ⊤ := by
  apply ClosedLeftIdeal.ext
  intro a
  simp only [mem_vectorKernel, NonUnitalStarAlgHom.zero_apply,
    ContinuousLinearMap.zero_apply, ClosedLeftIdeal.mem_top, iff_self]

/-- A genuine intertwiner transports the pointed kernel on the original
algebra. Different Hilbert universes are allowed. -/
theorem vectorKernel_eq_of_intertwines
    (pi : NonUnitalCStarRepresentation A H) (rho : NonUnitalCStarRepresentation A K)
    (U : H ≃ₗᵢ[ℂ] K)
    (hU : ∀ (a : A) (x : H), U (pi a x) = rho a (U x)) (xi : H) :
    vectorKernel rho (U xi) = vectorKernel pi xi := by
  apply ClosedLeftIdeal.ext
  intro a
  rw [mem_vectorKernel, mem_vectorKernel, ← hU a xi]
  constructor
  · intro h
    apply U.injective
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

theorem vectorKernel_eq_nullIdeal_vectorPureState
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) :
    vectorKernel pi xi = (vectorPureState pi hpi xi hxi).nullIdeal := by
  rfl

/-- Hull membership of an actual vector pure state is pointed annihilation
of the ideal. No claim of operator annihilation is made. -/
theorem vectorPureState_mem_pureStateHull_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) (I : ClosedLeftIdeal A) :
    vectorPureState pi hpi xi hxi ∈ I.pureStateHull ↔
      ∀ a : A, a ∈ I → pi a xi = 0 := by
  change (∀ a : A, a ∈ I → matrixCoefficient pi xi xi (star a * a) = 0) ↔ _
  constructor
  · intro h a ha
    exact (matrixCoefficient_self_star_mul_self_eq_zero_iff pi a xi).mp (h a ha)
  · intro h a ha
    exact (matrixCoefficient_self_star_mul_self_eq_zero_iff pi a xi).mpr (h a ha)

end NonUnitalCStarRepresentation

namespace PureNonUnitalState

/-- The functional null left ideal equals the vector kernel in the actual
canonical GNS model, with the same vector and representation. -/
theorem nullIdeal_eq_vectorKernel_gnsRepresentation (omega : PureNonUnitalState A) :
    omega.nullIdeal =
      NonUnitalCStarRepresentation.vectorKernel omega.gnsRepresentation omega.gnsVector := by
  apply ClosedLeftIdeal.ext
  intro a
  rw [mem_nullIdeal, NonUnitalCStarRepresentation.mem_vectorKernel]
  exact omega.apply_star_mul_self_eq_zero_iff a

theorem mem_pureStateHull_iff_gnsRepresentation_apply_eq_zero
    (omega : PureNonUnitalState A) (I : ClosedLeftIdeal A) :
    omega ∈ I.pureStateHull ↔
      ∀ a : A, a ∈ I → omega.gnsRepresentation a omega.gnsVector = 0 := by
  constructor
  · intro h a ha
    exact (omega.apply_star_mul_self_eq_zero_iff a).mp (h a ha)
  · intro h a ha
    exact (omega.apply_star_mul_self_eq_zero_iff a).mpr (h a ha)

end PureNonUnitalState

end MathlibAnnex.Analysis.CStarAlgebra
