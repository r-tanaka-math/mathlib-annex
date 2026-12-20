/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.PureStateGNS
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientComponentEquiv

/-!
# Pure states in the actual coefficient components

The base is the existing maximal-filter component quotient, not a quotient by
primitive kernels. Its selected representation contains every ray state in
that unitary-equivalence class. The total coordinate map is proved bijective
on actual pure norm-one positive functionals.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ComplexOrder InnerProduct LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v w
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace NonUnitalCStarRepresentation

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Unit diagonal coefficients are equal precisely when their lines agree.
The scalar left by kernel equality is evaluated on the identity operator,
which need not belong to the represented nonunital algebra. -/
theorem matrixCoefficient_self_eq_iff_span_eq
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    matrixCoefficient pi x x = matrixCoefficient pi y y ↔
      Submodule.span ℂ {x} = Submodule.span ℂ {y} := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  constructor
  · intro h
    exact ((ker_matrixCoefficient_eq_iff_span_eq_and_span_eq pi hpi hx0 hy0 hx0 hy0).1
      (congrArg (fun f : A →L[ℂ] ℂ => f.ker) h)).1
  · intro h
    have hk := (ker_matrixCoefficient_eq_iff_span_eq_and_span_eq pi hpi hx0 hy0 hx0 hy0).2
      ⟨h, h⟩
    obtain ⟨c, -, hc⟩ := (ContinuousLinearMap.ker_eq_ker_iff_exists_ne_zero_smul
      ((matrixCoefficient_ne_zero_iff pi hpi x x).2 ⟨hx0, hx0⟩)).1 hk
    have ho := (matrixCoefficient_eq_smul_iff_operator pi hpi x x y y c).1 hc
    have hi := congrArg (fun f : (H →L[ℂ] H) →L[ℂ] ℂ =>
      f (ContinuousLinearMap.id ℂ H)) ho
    have hc1 : (1 : ℂ) = c := by
      change inner ℂ y y = c • inner ℂ x x at hi
      simpa only [inner_self_eq_norm_sq_to_K, hx, hy, RCLike.ofReal_one, Complex.ofReal_one,
        one_pow, smul_eq_mul, mul_one] using hi
    simpa only [← hc1, one_smul] using hc.symm

theorem vectorPureState_eq_iff_span_eq
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    vectorPureState pi hpi x hx = vectorPureState pi hpi y hy ↔
      Submodule.span ℂ {x} = Submodule.span ℂ {y} := by
  rw [Subtype.ext_iff]
  exact matrixCoefficient_self_eq_iff_span_eq pi hpi x y hx hy

/-- A ray gives a pure state; the chosen unit representative affects no value. -/
def rayPureState (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (p : ℙ ℂ H) : PureNonUnitalState A :=
  vectorPureState pi hpi p.unitRepresentative p.norm_unitRepresentative

theorem rayPureState_mk_of_norm_eq_one
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (x : H) (hx : ‖x‖ = 1) :
    rayPureState pi hpi (Projectivization.mk ℂ x
      (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))) = vectorPureState pi hpi x hx := by
  apply (vectorPureState_eq_iff_span_eq pi hpi _ _ _ _).2
  simp only [Projectivization.span_unitRepresentative, Projectivization.submodule_mk]

theorem rayPureState_injective
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    Function.Injective (rayPureState pi hpi) := by
  intro p q hpq
  exact (Projectivization.span_unitRepresentative_eq_iff p q).1
    ((vectorPureState_eq_iff_span_eq pi hpi _ _ _ _).1 hpq)

/-- Equality of actual vector states across arbitrary Hilbert universes
implies unitary equivalence, through their same actual GNS state. -/
theorem unitaryEquivalent_of_vectorPureState_eq
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation A K) (hrho : rho.IsIrreducible)
    (x : H) (y : K) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : vectorPureState pi hpi x hx = vectorPureState rho hrho y hy) :
    pi.UnitaryEquivalent rho := by
  have hp := vectorPureState_unitaryEquivalent_gns pi hpi x hx
  rw [h] at hp
  exact hp.trans (vectorPureState_unitaryEquivalent_gns rho hrho y hy).symm

variable [Nontrivial A]

/-- The selected actual Hilbert space for a component quotient element. -/
abbrev CoefficientComponentHilbert (q : CoefficientComponentIndex A) :=
  NonUnitalFunctional.CyclicSpace (cyclicCoefficientComponentData A q).functional
    (cyclicCoefficientComponentData A q).functional_ne_zero

def coefficientComponentRepresentation (q : CoefficientComponentIndex A) :
    NonUnitalCStarRepresentation A (CoefficientComponentHilbert q) :=
  NonUnitalFunctional.cyclicRepresentation (cyclicCoefficientComponentData A q).functional
    (cyclicCoefficientComponentData A q).functional_ne_zero

omit [PartialOrder A] [StarOrderedRing A] in
theorem isIrreducible_coefficientComponentRepresentation (q : CoefficientComponentIndex A) :
    (coefficientComponentRepresentation q).IsIrreducible :=
  (cyclicCoefficientComponentData A q).isIrreducible

/-- The component of the state's actual GNS representation. -/
def pureStateComponentIndex (omega : PureNonUnitalState A) : CoefficientComponentIndex A :=
  coefficientComponentIndexMk A (coefficientMaximalBirkhoffJamesFilter
    omega.gnsRepresentation omega.isIrreducible_gnsRepresentation
    omega.gnsVector omega.gnsVector omega.norm_gnsVector omega.norm_gnsVector)

theorem pureStateComponentIndex_vectorPureState
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (x : H) (hx : ‖x‖ = 1) :
    pureStateComponentIndex (vectorPureState pi hpi x hx) =
      coefficientComponentIndexMk A (coefficientMaximalBirkhoffJamesFilter pi hpi x x hx hx) := by
  apply (coefficientComponentIndexMk_coefficient_eq_iff_unitaryEquivalent
    _ _ _ _ _ _ _ _ _ _ _ _).2
  exact (vectorPureState_unitaryEquivalent_gns pi hpi x hx).symm

omit [PartialOrder A] [StarOrderedRing A] in
theorem coefficientComponentIndexMk_selected_coefficient
    (q : CoefficientComponentIndex A) (x y : CoefficientComponentHilbert q)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    coefficientComponentIndexMk A (coefficientMaximalBirkhoffJamesFilter
      (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
      x y hx hy) = q := by
  change coefficientMaximalBirkhoffJamesFilter _ _ x y hx hy ∈ coefficientComponentSet A q
  rw [(cyclicCoefficientComponentData A q).component_eq_family]
  exact ⟨x, y, hx, hy, rfl⟩

/-- The total space of genuine rays over the actual coefficient quotient. -/
abbrev PureStateCoordinates (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] :=
  Σ q : CoefficientComponentIndex A, ℙ ℂ (CoefficientComponentHilbert q)

def pureStateOfCoordinates (p : PureStateCoordinates A) : PureNonUnitalState A :=
  rayPureState (coefficientComponentRepresentation p.1)
    (isIrreducible_coefficientComponentRepresentation p.1) p.2

@[simp]
theorem pureStateComponentIndex_pureStateOfCoordinates (p : PureStateCoordinates A) :
    pureStateComponentIndex (pureStateOfCoordinates p) = p.1 := by
  change pureStateComponentIndex (vectorPureState (coefficientComponentRepresentation p.1)
    (isIrreducible_coefficientComponentRepresentation p.1) p.2.unitRepresentative
    p.2.norm_unitRepresentative) = _
  rw [pureStateComponentIndex_vectorPureState]
  exact coefficientComponentIndexMk_selected_coefficient _ _ _ _ _

theorem pureStateOfCoordinates_injective :
    Function.Injective (pureStateOfCoordinates (A := A)) := by
  rintro ⟨q, p⟩ ⟨r, t⟩ h
  have hbase := congrArg pureStateComponentIndex h
  simp only [pureStateComponentIndex_pureStateOfCoordinates] at hbase
  cases hbase
  have hp := rayPureState_injective (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q) h
  cases hp
  rfl

theorem pureStateOfCoordinates_surjective :
    Function.Surjective (pureStateOfCoordinates (A := A)) := by
  intro omega
  let q := pureStateComponentIndex omega
  let pi := coefficientComponentRepresentation q
  let hpi := isIrreducible_coefficientComponentRepresentation q
  letI : Nontrivial (CoefficientComponentHilbert q) := nontrivial_of_isNonzero pi hpi.1
  obtain ⟨z, hz⟩ := exists_ne (0 : CoefficientComponentHilbert q)
  let x := NormedSpace.normalize z
  have hx : ‖x‖ = 1 := NormedSpace.norm_normalize hz
  have hindex : coefficientComponentIndexMk A (coefficientMaximalBirkhoffJamesFilter
      omega.gnsRepresentation omega.isIrreducible_gnsRepresentation
      omega.gnsVector omega.gnsVector omega.norm_gnsVector omega.norm_gnsVector) =
      coefficientComponentIndexMk A (coefficientMaximalBirkhoffJamesFilter pi hpi x x hx hx) := by
    change q = _
    exact (coefficientComponentIndexMk_selected_coefficient q x x hx hx).symm
  obtain ⟨U, hU⟩ := (coefficientComponentIndexMk_coefficient_eq_iff_unitaryEquivalent
    omega.gnsRepresentation pi omega.isIrreducible_gnsRepresentation hpi
    omega.gnsVector omega.gnsVector x x omega.norm_gnsVector omega.norm_gnsVector hx hx).1 hindex
  have hu : ‖U omega.gnsVector‖ = 1 := (U.norm_map _).trans omega.norm_gnsVector
  refine ⟨⟨q, Projectivization.mk ℂ (U omega.gnsVector)
    (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))⟩, ?_⟩
  change rayPureState pi hpi _ = omega
  rw [rayPureState_mk_of_norm_eq_one pi hpi (U omega.gnsVector) hu]
  apply Subtype.ext
  exact (matrixCoefficient_eq_of_intertwines omega.gnsRepresentation pi U hU
    omega.gnsVector omega.gnsVector).trans omega.matrixCoefficient_gnsRepresentation

/-- A genuine equivalence between all coefficient-component rays and all
actual pure states. Its inverse is taken from the proved bijection. -/
def pureStateCoordinatesEquiv : PureStateCoordinates A ≃ PureNonUnitalState A :=
  Equiv.ofBijective pureStateOfCoordinates
    ⟨pureStateOfCoordinates_injective, pureStateOfCoordinates_surjective⟩

@[simp]
theorem pureStateCoordinatesEquiv_apply (p : PureStateCoordinates A) :
    pureStateCoordinatesEquiv p = pureStateOfCoordinates p := rfl

@[simp]
theorem pureStateCoordinatesEquiv_symm_apply_apply (p : PureStateCoordinates A) :
    pureStateCoordinatesEquiv.symm (pureStateOfCoordinates p) = p :=
  pureStateCoordinatesEquiv.symm_apply_apply p

@[simp]
theorem pureStateCoordinatesEquiv_apply_symm_apply (omega : PureNonUnitalState A) :
    pureStateOfCoordinates (pureStateCoordinatesEquiv.symm omega) = omega :=
  pureStateCoordinatesEquiv.apply_symm_apply omega

theorem pureStateCoordinatesEquiv_symm_fst (omega : PureNonUnitalState A) :
    (pureStateCoordinatesEquiv.symm omega).1 = pureStateComponentIndex omega := by
  rw [← pureStateComponentIndex_pureStateOfCoordinates, pureStateCoordinatesEquiv_apply_symm_apply]

/-- The actual component equality is exactly unitary equivalence of the
pure states' GNS representations, without identifying equal primitive kernels. -/
theorem pureStateComponentIndex_eq_iff_unitaryEquivalent
    (omega tau : PureNonUnitalState A) :
    pureStateComponentIndex omega = pureStateComponentIndex tau ↔
      omega.gnsRepresentation.UnitaryEquivalent tau.gnsRepresentation :=
  coefficientComponentIndexMk_coefficient_eq_iff_unitaryEquivalent
    omega.gnsRepresentation tau.gnsRepresentation
    omega.isIrreducible_gnsRepresentation tau.isIrreducible_gnsRepresentation
    omega.gnsVector omega.gnsVector tau.gnsVector tau.gnsVector
    omega.norm_gnsVector omega.norm_gnsVector tau.norm_gnsVector tau.norm_gnsVector

/-- All unitary classes are indexed by pure states of the original algebra. -/
def pureStateRepresentationSetoid (A : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Setoid (PureNonUnitalState A) where
  r omega tau := omega.gnsRepresentation.UnitaryEquivalent tau.gnsRepresentation
  iseqv := ⟨fun omega => unitaryEquivalent_refl omega.gnsRepresentation,
    fun h => h.symm, fun h k => h.trans k⟩

def pureStateRepresentationClassToComponentIndex :
    Quotient (pureStateRepresentationSetoid A) → CoefficientComponentIndex A :=
  Quotient.lift pureStateComponentIndex fun omega tau h =>
    (pureStateComponentIndex_eq_iff_unitaryEquivalent omega tau).2 h

theorem pureStateRepresentationClassToComponentIndex_bijective :
    Function.Bijective (pureStateRepresentationClassToComponentIndex (A := A)) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro omega tau h
    apply Quotient.sound
    exact (pureStateComponentIndex_eq_iff_unitaryEquivalent omega tau).1 h
  · intro q
    let pi := coefficientComponentRepresentation q
    let hpi := isIrreducible_coefficientComponentRepresentation q
    letI : Nontrivial (CoefficientComponentHilbert q) := nontrivial_of_isNonzero pi hpi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : CoefficientComponentHilbert q)
    let p : PureStateCoordinates A := ⟨q, Projectivization.mk ℂ x hx⟩
    exact ⟨Quotient.mk _ (pureStateOfCoordinates p),
      pureStateComponentIndex_pureStateOfCoordinates p⟩

/-- This equivalence, together with arbitrary-target GNS coverage, indexes
every irreducible unitary class, rather than one representation per kernel. -/
def pureStateRepresentationClassEquiv :
    Quotient (pureStateRepresentationSetoid A) ≃ CoefficientComponentIndex A :=
  Equiv.ofBijective pureStateRepresentationClassToComponentIndex
    pureStateRepresentationClassToComponentIndex_bijective

@[simp]
theorem pureStateRepresentationClassEquiv_mk (omega : PureNonUnitalState A) :
    pureStateRepresentationClassEquiv (Quotient.mk _ omega) = pureStateComponentIndex omega := rfl

end NonUnitalCStarRepresentation
end MathlibAnnex.Analysis.CStarAlgebra
