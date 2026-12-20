/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientComponentImplementation
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LeftIdealHull
import MathlibAnnex.Logic.Equiv.ComponentwiseSwap

/-!
# Four actual pure-state equivalences from the same local realizations

Both forward maps use the original component permutation and the same chosen
pair of Hilbert-space maps. Both reverse maps use their actual inverses, with
the required exchange in swapped components. The definitions are on actual
pure states, via the proved coordinate equivalence.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ComplexOrder LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
variable [Nontrivial A] [Nontrivial B]

/-- The target rays, indexed by the actual source component permutation. -/
def reindexedPureStateCoordinatesEquiv
    (e : CoefficientComponentIndex A ≃ CoefficientComponentIndex B) :
    (Σ q : CoefficientComponentIndex A, ℙ ℂ (CoefficientComponentHilbert (e q))) ≃
      PureNonUnitalState B :=
  (Equiv.sigmaCongr e (fun _ => Equiv.refl _)).trans pureStateCoordinatesEquiv

@[simp]
theorem reindexedPureStateCoordinatesEquiv_apply
    (e : CoefficientComponentIndex A ≃ CoefficientComponentIndex B)
    (q : CoefficientComponentIndex A) (p : ℙ ℂ (CoefficientComponentHilbert (e q))) :
    reindexedPureStateCoordinatesEquiv e ⟨q, p⟩ =
      rayPureState (coefficientComponentRepresentation (e q))
        (isIrreducible_coefficientComponentRepresentation (e q)) p := rfl

variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

/-- The actual map `F`, using the first realization on every component. -/
def leftPureStateEquiv : PureNonUnitalState A ≃ PureNonUnitalState B :=
  (pureStateCoordinatesEquiv.symm.trans
    (Equiv.sigmaCongrRight fun q => (d q).leftRayEquiv)).trans
      (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj))

/-- The actual map `G`, using the second realization on the same component. -/
def rightPureStateEquiv : PureNonUnitalState A ≃ PureNonUnitalState B :=
  (pureStateCoordinatesEquiv.symm.trans
    (Equiv.sigmaCongrRight fun q => (d q).rightRayEquiv)).trans
      (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj))

/-- The map `H` from compatible reverse local witnesses. -/
def leftReversePureStateEquiv : PureNonUnitalState B ≃ PureNonUnitalState A :=
  ((reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj)).symm.trans
    (Equiv.sigmaSwapInverseLeft (fun q => (d q).leftRayEquiv)
      (fun q => (d q).rightRayEquiv) (fun q => (d q).swapsCoordinates))).trans
        pureStateCoordinatesEquiv

/-- The map `K` from the other compatible reverse local witnesses. -/
def rightReversePureStateEquiv : PureNonUnitalState B ≃ PureNonUnitalState A :=
  ((reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj)).symm.trans
    (Equiv.sigmaSwapInverseRight (fun q => (d q).leftRayEquiv)
      (fun q => (d q).rightRayEquiv) (fun q => (d q).swapsCoordinates))).trans
        pureStateCoordinatesEquiv

/-- The actual composite `P = H ∘ F`. -/
def leftPureStateComposite : PureNonUnitalState A ≃ PureNonUnitalState A :=
  (leftPureStateEquiv h hj d).trans (leftReversePureStateEquiv h hj d)

/-- The actual composite `Q = K ∘ G`. -/
def rightPureStateComposite : PureNonUnitalState A ≃ PureNonUnitalState A :=
  (rightPureStateEquiv h hj d).trans (rightReversePureStateEquiv h hj d)

@[simp]
theorem leftPureStateEquiv_coordinates (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) :
    leftPureStateEquiv h hj d (pureStateOfCoordinates ⟨q, p⟩) =
      rayPureState (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        ((d q).leftRayEquiv p) := by
  change reindexedPureStateCoordinatesEquiv _
    (Equiv.sigmaCongrRight (fun q => (d q).leftRayEquiv)
      (pureStateCoordinatesEquiv.symm (pureStateOfCoordinates ⟨q, p⟩))) = _
  rw [pureStateCoordinatesEquiv_symm_apply_apply]
  rfl

@[simp]
theorem rightPureStateEquiv_coordinates (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) :
    rightPureStateEquiv h hj d (pureStateOfCoordinates ⟨q, p⟩) =
      rayPureState (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        ((d q).rightRayEquiv p) := by
  change reindexedPureStateCoordinatesEquiv _
    (Equiv.sigmaCongrRight (fun q => (d q).rightRayEquiv)
      (pureStateCoordinatesEquiv.symm (pureStateOfCoordinates ⟨q, p⟩))) = _
  rw [pureStateCoordinatesEquiv_symm_apply_apply]
  rfl

/-- The reverse formula uses `.symm` of the same local datum. -/
theorem leftReversePureStateEquiv_coordinates (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert (coefficientComponentEquiv h hj q))) :
    leftReversePureStateEquiv h hj d
      (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj) ⟨q, p⟩) =
        pureStateOfCoordinates ⟨q, (d q).symm.leftRayEquiv p⟩ := by
  rw [(d q).symm_leftRayEquiv]
  cases hs : (d q).swapsCoordinates <;>
    simp [-reindexedPureStateCoordinatesEquiv_apply, leftReversePureStateEquiv, Equiv.sigmaSwapInverseLeft, hs,
      pureStateCoordinatesEquiv_apply]

theorem rightReversePureStateEquiv_coordinates (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert (coefficientComponentEquiv h hj q))) :
    rightReversePureStateEquiv h hj d
      (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj) ⟨q, p⟩) =
        pureStateOfCoordinates ⟨q, (d q).symm.rightRayEquiv p⟩ := by
  rw [(d q).symm_rightRayEquiv]
  cases hs : (d q).swapsCoordinates <;>
    simp [-reindexedPureStateCoordinatesEquiv_apply, rightReversePureStateEquiv, Equiv.sigmaSwapInverseRight, hs,
      pureStateCoordinatesEquiv_apply]

theorem rightPureStateComposite_eq_symm :
    rightPureStateComposite h hj d = (leftPureStateComposite h hj d).symm := by
  apply Equiv.ext
  intro omega
  obtain ⟨⟨q, p⟩, rfl⟩ := (pureStateCoordinatesEquiv (A := A)).surjective omega
  cases hs : (d q).swapsCoordinates <;>
    simp [rightPureStateComposite, leftPureStateComposite, leftPureStateEquiv,
      rightPureStateEquiv, leftReversePureStateEquiv, rightReversePureStateEquiv,
      Equiv.sigmaSwapInverseLeft, Equiv.sigmaSwapInverseRight, hs,
      -reindexedPureStateCoordinatesEquiv_apply, -pureStateCoordinatesEquiv_apply,
      Equiv.sigmaCongrRight_symm]

/-- `F⁻¹ = Q ∘ H` as actual equivalences of pure-state carriers. -/
theorem leftPureStateEquiv_symm_eq :
    (leftPureStateEquiv h hj d).symm =
      (leftReversePureStateEquiv h hj d).trans (rightPureStateComposite h hj d) := by
  apply Equiv.ext
  intro omega
  obtain ⟨⟨q, p⟩, rfl⟩ :=
    (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj)).surjective omega
  cases hs : (d q).swapsCoordinates <;>
    simp [rightPureStateComposite, leftPureStateEquiv, rightPureStateEquiv,
      leftReversePureStateEquiv, rightReversePureStateEquiv,
      Equiv.sigmaSwapInverseLeft, Equiv.sigmaSwapInverseRight, hs,
      -reindexedPureStateCoordinatesEquiv_apply, -pureStateCoordinatesEquiv_apply,
      Equiv.sigmaCongrRight_symm]

/-- `G⁻¹ = P ∘ K` for the same four maps. -/
theorem rightPureStateEquiv_symm_eq :
    (rightPureStateEquiv h hj d).symm =
      (rightReversePureStateEquiv h hj d).trans (leftPureStateComposite h hj d) := by
  apply Equiv.ext
  intro omega
  obtain ⟨⟨q, p⟩, rfl⟩ :=
    (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj)).surjective omega
  cases hs : (d q).swapsCoordinates <;>
    simp [leftPureStateComposite, leftPureStateEquiv, rightPureStateEquiv,
      leftReversePureStateEquiv, rightReversePureStateEquiv,
      Equiv.sigmaSwapInverseLeft, Equiv.sigmaSwapInverseRight, hs,
      -reindexedPureStateCoordinatesEquiv_apply, -pureStateCoordinatesEquiv_apply,
      Equiv.sigmaCongrRight_symm]

/-- Separate injectivity and surjectivity records for all four actual maps. -/
theorem pureStateEquivs_bijective :
    Function.Bijective (leftPureStateEquiv h hj d) ∧
    Function.Bijective (rightPureStateEquiv h hj d) ∧
    Function.Bijective (leftReversePureStateEquiv h hj d) ∧
    Function.Bijective (rightReversePureStateEquiv h hj d) :=
  ⟨(leftPureStateEquiv h hj d).bijective, (rightPureStateEquiv h hj d).bijective,
    (leftReversePureStateEquiv h hj d).bijective, (rightReversePureStateEquiv h hj d).bijective⟩

/-- Full original hypotheses actually supply the retained local data. -/
def pureStateEquivPairOfPreservesClosures
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    (PureNonUnitalState A ≃ PureNonUnitalState B) ×
      (PureNonUnitalState A ≃ PureNonUnitalState B) :=
  (leftPureStateEquiv h hh.1 (coefficientComponentLocalImplementation h hh),
    rightPureStateEquiv h hh.1 (coefficientComponentLocalImplementation h hh))

/-- The reduced entrance supplies the same construction without a full
second-closure hypothesis. No lifting of the resulting Jordan map is asserted. -/
def pureStateEquivPairOfPairDegeneracy
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    (PureNonUnitalState A ≃ PureNonUnitalState B) ×
      (PureNonUnitalState A ≃ PureNonUnitalState B) :=
  (leftPureStateEquiv h hj (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg),
    rightPureStateEquiv h hj (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg))

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
