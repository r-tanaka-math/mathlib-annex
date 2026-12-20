/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.PureState
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.CyclicDensity
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PositiveCoefficient

/-!
# The actual GNS representation of a nonunital pure state

We restrict the GNS representation of the canonical unitization extension.
The original algebra has a dense orbit at the same unit vector. The arbitrary
representation comparison has an actual pointed unitary intertwiner, allows
different Hilbert universes, and keeps its inverse formula.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

open Set
open scoped ComplexOrder InnerProduct

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace PureNonUnitalState

/-- The genuine Mathlib GNS Hilbert space of the canonical extended state. -/
abbrev GNS (omega : PureNonUnitalState A) :=
  (positiveLinearMapOfMemStateSpace (unitizationExtension omega.val)
    (unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace)).GNS

/-- The canonical unit vector, with the same chosen extended state. -/
def gnsVector (omega : PureNonUnitalState A) : omega.GNS :=
  stateGNSVector (unitizationExtension omega.val)
    (unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace)

/-- The actual action of the original, possibly nonunital algebra. -/
def gnsRepresentation (omega : PureNonUnitalState A) :
    NonUnitalCStarRepresentation A omega.GNS :=
  (positiveLinearMapOfMemStateSpace (unitizationExtension omega.val)
    (unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace)).gnsStarAlgHom.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)

@[simp]
theorem norm_gnsVector (omega : PureNonUnitalState A) : ‖omega.gnsVector‖ = 1 :=
  norm_stateGNSVector _ _

theorem gnsVector_ne_zero (omega : PureNonUnitalState A) : omega.gnsVector ≠ 0 := by
  intro h
  have hn := omega.norm_gnsVector
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

@[simp]
theorem inner_gnsRepresentation_gnsVector (omega : PureNonUnitalState A) (a : A) :
    inner ℂ omega.gnsVector (omega.gnsRepresentation a omega.gnsVector) = omega.val a := by
  change inner ℂ (stateGNSVector (unitizationExtension omega.val) (unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace))
    ((positiveLinearMapOfMemStateSpace (unitizationExtension omega.val)
      (unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace)).gnsStarAlgHom (Unitization.inr a : Unitization ℂ A)
      (stateGNSVector (unitizationExtension omega.val) (unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace))) = omega.val a
  rw [inner_gnsStarAlgHom_stateGNSVector, unitizationExtension_inr]

theorem matrixCoefficient_gnsRepresentation (omega : PureNonUnitalState A) :
    NonUnitalCStarRepresentation.matrixCoefficient omega.gnsRepresentation
      omega.gnsVector omega.gnsVector = omega.val := by
  ext a
  exact omega.inner_gnsRepresentation_gnsVector a

/-- Nonzeroness is derived from the recovered norm-one functional. -/
theorem isNonzero_gnsRepresentation (omega : PureNonUnitalState A) :
    omega.gnsRepresentation.IsNonzero := by
  change ∃ a : A, omega.gnsRepresentation a ≠ 0
  by_contra! hz
  apply omega.ne_zero
  rw [← omega.matrixCoefficient_gnsRepresentation]
  ext a
  simp only [NonUnitalCStarRepresentation.matrixCoefficient_apply, hz a,
    ContinuousLinearMap.zero_apply, inner_zero_right]

/-- Purity is used only through the proved unital GNS theorem; restriction
uses its independently proved nonzero original action. -/
theorem isIrreducible_gnsRepresentation (omega : PureNonUnitalState A) :
    omega.gnsRepresentation.IsIrreducible := by
  let Phi := unitizationExtension omega.val
  let hPhi := unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace
  let f := positiveLinearMapOfMemStateSpace Phi hPhi
  let rho : Representation (Unitization ℂ A) f.GNS := f.gnsStarAlgHom
  letI : Nontrivial omega.GNS := ⟨⟨omega.gnsVector, 0, omega.gnsVector_ne_zero⟩⟩
  have hrho : rho.IsIrreducible := by
    apply (Representation.isIrreducible_iff_starAlgHom rho).2
    exact MathlibAnnex.CStarAlgebra.isIrreducible_pureState_gnsStarAlgHom Phi hPhi
      (isPureState_unitizationExtension omega.val omega.mem_stateSpace omega.property)
  exact NonUnitalCStarRepresentation.isIrreducible_restriction_of_isIrreducible_unitization
    rho hrho omega.isNonzero_gnsRepresentation

end PureNonUnitalState

namespace NonUnitalCStarRepresentation

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Every nonzero vector is cyclic for the original nonunital action. -/
theorem denseRange_apply_of_isIrreducible
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : xi ≠ 0) : DenseRange (fun a : A => pi a xi) := by
  obtain ⟨a, ha⟩ : ∃ a : A, pi a xi ≠ 0 := by
    by_contra! hz
    have hf : matrixCoefficient pi xi xi = 0 := by
      ext a
      simp only [matrixCoefficient_apply, hz a, inner_zero_right,
        ContinuousLinearMap.zero_apply]
    have hn := norm_matrixCoefficient_of_isIrreducible pi hpi xi xi
    rw [hf, norm_zero] at hn
    exact (mul_ne_zero (norm_ne_zero_iff.mpr hxi) (norm_ne_zero_iff.mpr hxi)) hn.symm
  exact denseRange_apply_of_isIrreducible_of_apply_ne_zero pi hpi ha

omit [PartialOrder A] [StarOrderedRing A] in
/-- The original algebra has no nonzero common vector kernel. -/
theorem isNondegenerate_of_isIrreducible
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    pi.IsNondegenerate := by
  intro xi hzero
  by_contra hxi
  have hf : matrixCoefficient pi xi xi = 0 := by
    ext a
    simp only [matrixCoefficient_apply, hzero a, inner_zero_right,
      ContinuousLinearMap.zero_apply]
  have hn := norm_matrixCoefficient_of_isIrreducible pi hpi xi xi
  rw [hf, norm_zero] at hn
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hxi) (norm_ne_zero_iff.mpr hxi)) hn.symm

/-- The unital vector functional is the canonical extension of the actual
nonunital vector state. -/
theorem vectorFunctional_unitization_eq_extension
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) :
    Representation.vectorFunctional pi.unitization xi =
      unitizationExtension (vectorPureState pi hpi xi hxi).val := by
  apply eq_unitizationExtension_of_restriction_eq
    (vectorPureState pi hpi xi hxi).val
    (Representation.vectorFunctional pi.unitization xi)
    (vectorFunctional_mem_stateSpace pi.unitization xi hxi)
  ext a
  simp only [unitizationRestriction_apply, Representation.vectorFunctional_apply,
    unitization_inr, vectorPureState_apply]

/-- An actual pointed unitary into the GNS space, with intertwining on every
vector, rather than just on the cyclic vector. -/
theorem exists_vectorPureStateGNS_unitary
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) :
    ∃ U : H ≃ₗᵢ[ℂ] (vectorPureState pi hpi xi hxi).GNS,
      U xi = (vectorPureState pi hpi xi hxi).gnsVector ∧
      ∀ (a : A) (x : H),
        U (pi a x) = (vectorPureState pi hpi xi hxi).gnsRepresentation a (U x) := by
  let omega := vectorPureState pi hpi xi hxi
  let Phi := unitizationExtension omega.val
  let hPhi := unitizationExtension_mem_stateSpace omega.val omega.mem_stateSpace
  let f := positiveLinearMapOfMemStateSpace Phi hPhi
  have hxi0 : xi ≠ 0 := by
    intro hz
    have hn := hxi
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hcyclic := Representation.denseRange_orbitMap_of_isIrreducible pi.unitization
    (isIrreducible_unitization pi hpi) hxi0
  have hgram (z : Unitization ℂ A) :
      inner ℂ xi (pi.unitization z xi) =
        inner ℂ omega.gnsVector (f.gnsStarAlgHom z omega.gnsVector) := by
    change Representation.vectorFunctional pi.unitization xi z =
      inner ℂ (stateGNSVector Phi hPhi) (f.gnsStarAlgHom z (stateGNSVector Phi hPhi))
    rw [vectorFunctional_unitization_eq_extension pi hpi xi hxi]
    exact (inner_gnsStarAlgHom_stateGNSVector Phi hPhi z).symm
  obtain ⟨U, hU, -⟩ := StarAlgHom.existsUnique_pointedCyclicTransport
    pi.unitization f.gnsStarAlgHom xi omega.gnsVector hcyclic
    (denseRange_gnsStarAlgHom_stateGNSVector Phi hPhi) hgram
  refine ⟨U, hU.2.1, ?_⟩
  intro a x
  simpa only [unitization_inr, ContinuousLinearMap.comp_apply] using!
    congrArg (fun T => T x) (hU.2.2 (Unitization.inr a))

/-- The unpointed equivalence is a consequence of the actual pointed map. -/
theorem vectorPureState_unitaryEquivalent_gns
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) :
    pi.UnitaryEquivalent (vectorPureState pi hpi xi hxi).gnsRepresentation := by
  obtain ⟨U, -, hU⟩ := exists_vectorPureStateGNS_unitary pi hpi xi hxi
  exact ⟨U, hU⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- The inverse of a pointed intertwiner acts on the same original elements. -/
theorem symm_intertwines_of_intertwines
    (pi : NonUnitalCStarRepresentation A H) (rho : NonUnitalCStarRepresentation A K)
    (U : H ≃ₗᵢ[ℂ] K)
    (hU : ∀ (a : A) (x : H), U (pi a x) = rho a (U x))
    (a : A) (y : K) : U.symm (rho a y) = pi a (U.symm y) := by
  apply U.injective
  rw [U.apply_symm_apply, hU, U.apply_symm_apply]

/-- Every arbitrary-target irreducible representation is represented by the
GNS of an actual pure state in the algebra's universe. -/
theorem exists_pureNonUnitalState_unitaryEquivalent_gns
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    ∃ omega : PureNonUnitalState A, pi.UnitaryEquivalent omega.gnsRepresentation := by
  letI : Nontrivial H := nontrivial_of_isNonzero pi hpi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let xi := NormedSpace.normalize x
  have hxi : ‖xi‖ = 1 := NormedSpace.norm_normalize hx
  exact ⟨vectorPureState pi hpi xi hxi,
    vectorPureState_unitaryEquivalent_gns pi hpi xi hxi⟩

end NonUnitalCStarRepresentation

namespace PureNonUnitalState

theorem denseRange_gnsRepresentation (omega : PureNonUnitalState A) :
    DenseRange (fun a : A => omega.gnsRepresentation a omega.gnsVector) :=
  NonUnitalCStarRepresentation.denseRange_apply_of_isIrreducible _
    omega.isIrreducible_gnsRepresentation omega.gnsVector omega.gnsVector_ne_zero

theorem isNondegenerate_gnsRepresentation (omega : PureNonUnitalState A) :
    omega.gnsRepresentation.IsNondegenerate :=
  NonUnitalCStarRepresentation.isNondegenerate_of_isIrreducible _
    omega.isIrreducible_gnsRepresentation

/-- Taking the actual GNS vector state recovers the original subtype value. -/
@[simp]
theorem vectorPureState_gnsRepresentation (omega : PureNonUnitalState A) :
    NonUnitalCStarRepresentation.vectorPureState omega.gnsRepresentation
      omega.isIrreducible_gnsRepresentation omega.gnsVector omega.norm_gnsVector = omega := by
  apply Subtype.ext
  exact omega.matrixCoefficient_gnsRepresentation

/-- A star-square vanishes exactly on the actual cyclic vector kernel. -/
theorem apply_star_mul_self_eq_zero_iff (omega : PureNonUnitalState A) (a : A) :
    omega.val (star a * a) = 0 ↔ omega.gnsRepresentation a omega.gnsVector = 0 := by
  conv_lhs => rw [← omega.matrixCoefficient_gnsRepresentation]
  exact NonUnitalCStarRepresentation.matrixCoefficient_self_star_mul_self_eq_zero_iff omega.gnsRepresentation a omega.gnsVector

end PureNonUnitalState

end MathlibAnnex.Analysis.CStarAlgebra
