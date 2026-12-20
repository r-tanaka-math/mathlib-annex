/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorExhaustion
import MathlibAnnex.Analysis.CStarAlgebra.Commutative.EvaluationFilters
import MathlibAnnex.Analysis.Normed.GeometricStructure.CompactNormingFamily
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitaryTopology

/-!
# Whole maximal-filter coordinates for continuous matrix fields

The actual carrier is `C(X, Hₙ →L[ℂ] Hₙ)` with its supremum operator norm.
Compact norming parameters prove exhaustion without an irreducible-spectrum
classification premise. The projective field action uses the existing PU
quotient and has the actual pointwise-inverse action.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization ZeroAtInfty

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

open NonUnitalCStarRepresentation

universe u
variable (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable (n : ℕ) [NeZero n]

abbrev Algebra := C(X, FiniteOperator.Algebra n)
abbrev Coordinate := X × FiniteOperator.RayPair n

variable {X}

def evaluationRepresentation (x : X) :
    NonUnitalCStarRepresentation (Algebra X n) (FiniteOperator.Hilbert n) where
  toFun a := a x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evaluationRepresentation_apply (x : X) (a : Algebra X n) :
    evaluationRepresentation n x a = a x := rfl

theorem evaluation_isIrreducible (x : X) :
    (evaluationRepresentation n x).IsIrreducible := by
  refine ⟨⟨ContinuousMap.const X 1, ?_⟩, ?_⟩
  · simpa only [evaluationRepresentation_apply, ContinuousMap.const_apply] using
      (one_ne_zero : (1 : FiniteOperator.Algebra n) ≠ 0)
  · intro L hL
    apply (FiniteOperator.identity_isIrreducible n).2 L
    refine ⟨hL.1, ?_⟩
    intro T v hv
    simpa only [evaluationRepresentation_apply, ContinuousMap.const_apply,
      FiniteOperator.identityRepresentation_apply] using
      hL.2 (ContinuousMap.const X T) v hv

def coefficientFilter (p : Coordinate X n) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n) :=
  (coefficientFilterProjectivizationEquiv (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1) p.2).val

@[simp] theorem mem_coefficientFilter (p : Coordinate X n) (a : Algebra X n) :
    a ∈ (coefficientFilter n p : Set (Algebra X n)) ↔
      ‖inner ℂ p.2.2.unitRepresentative (a p.1 p.2.1.unitRepresentative)‖ = ‖a‖ := Iff.rfl

theorem coefficientFilter_mk_of_norm_eq_one
    (x : X) (ξ η : FiniteOperator.Hilbert n) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    coefficientFilter n (x,
      Projectivization.mk ℂ ξ (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)),
      Projectivization.mk ℂ η (norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero))) =
      coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n x)
        (evaluation_isIrreducible n x) ξ η hξ hη :=
  congrArg Subtype.val (coefficientFilterProjectivizationEquiv_mk_of_norm_eq_one
    (evaluationRepresentation n x) (evaluation_isIrreducible n x) ξ η hξ hη)

theorem kernel_coefficientFilter (p : Coordinate X n) :
    NormedSpace.birkhoffJamesKernel ℂ (coefficientFilter n p : Set (Algebra X n)) =
      {a | inner ℂ p.2.2.unitRepresentative (a p.1 p.2.1.unitRepresentative) = 0} := by
  change NormedSpace.birkhoffJamesKernel ℂ
    (coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n p.1)
      (evaluation_isIrreducible n p.1) p.2.1.unitRepresentative p.2.2.unitRepresentative
      p.2.1.norm_unitRepresentative p.2.2.norm_unitRepresentative : Set (Algebra X n)) = _
  rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  rfl

/-- Different base points are separated by an actual continuous scalar bump;
at one base point the existing two-ray uniqueness theorem applies. -/
theorem coefficientFilter_injective : Function.Injective (coefficientFilter (X := X) n) := by
  classical
  intro p q hpq
  have hbase : p.1 = q.1 := by
    by_contra hxy
    obtain ⟨f, -, -, hfp, hfq, -⟩ := CZero.exists_norm_one_separator
      (K := {p.1}) isCompact_singleton (singleton_nonempty p.1)
      (by simpa using Ne.symm hxy : q.1 ∉ ({p.1} : Set X))
    let a : Algebra X n := ⟨fun x => f x • FiniteOperator.rankOneWitness n p.2,
      (map_continuous f).smul continuous_const⟩
    have hqa : a ∈ NormedSpace.birkhoffJamesKernel ℂ
        (coefficientFilter n q : Set (Algebra X n)) := by
      rw [kernel_coefficientFilter]
      simp [a, hfq]
    have hpa : a ∈ NormedSpace.birkhoffJamesKernel ℂ
        (coefficientFilter n p : Set (Algebra X n)) := by simpa only [hpq] using hqa
    rw [kernel_coefficientFilter] at hpa
    have hfp' : f p.1 = 1 := by simpa using hfp (mem_singleton p.1)
    have hzero : inner ℂ p.2.2.unitRepresentative
        (FiniteOperator.rankOneWitness n p.2 p.2.1.unitRepresentative) = 0 := by
      simpa only [a, ContinuousMap.coe_mk, hfp', one_smul, mem_setOf_eq] using hpa
    have hnorm : ‖inner ℂ p.2.2.unitRepresentative
        (FiniteOperator.rankOneWitness n p.2 p.2.1.unitRepresentative)‖ = 1 := by
      have hp : p.2 ∈ FiniteOperator.normingProfile n (FiniteOperator.rankOneWitness n p.2) := by
        rw [FiniteOperator.normingProfile_rankOneWitness]
        exact mem_singleton p.2
      simpa only [FiniteOperator.mem_normingProfile, FiniteOperator.norm_rankOneWitness] using hp
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rcases p with ⟨x, p⟩
  rcases q with ⟨y, q⟩
  dsimp at hbase
  subst y
  have hpair : p = q :=
    (coefficientFilterProjectivizationEquiv (evaluationRepresentation n x)
      (evaluation_isIrreducible n x)).injective (Subtype.ext hpq)
  exact Prod.ext rfl hpair

abbrev UnitVector := {v : FiniteOperator.Hilbert n // ‖v‖ = 1}

instance unitVector_compactSpace : CompactSpace (UnitVector n) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.sphere, dist_zero_right] using!
    isCompact_sphere (0 : FiniteOperator.Hilbert n) 1

def unitCoefficientFilter (p : X × UnitVector n × UnitVector n) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n) :=
  coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1) p.2.1.val p.2.2.val p.2.1.property p.2.2.property

theorem isClosed_unitCoefficient_normingSet (a : Algebra X n) :
    IsClosed {p : X × UnitVector n × UnitVector n |
      a ∈ (unitCoefficientFilter n p : Set (Algebra X n))} := by
  change IsClosed {p : X × UnitVector n × UnitVector n |
    ‖inner ℂ p.2.2.val (a p.1 p.2.1.val)‖ = ‖a‖}
  exact isClosed_eq (by fun_prop) continuous_const

variable [Nonempty X]

theorem unitCoefficient_normingSet_nonempty (a : Algebra X n) (ha : a ≠ 0) :
    ({p : X × UnitVector n × UnitVector n |
      a ∈ (unitCoefficientFilter n p : Set (Algebra X n))} : Set _).Nonempty := by
  obtain ⟨x, -, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set X).Nonempty) a.continuous.norm.continuousOn
  have hnorm : ‖a x‖ = ‖a‖ := by
    apply le_antisymm (a.norm_coe_le_norm x)
    exact (a.norm_le (norm_nonneg (a x))).2 (fun y => hmax (mem_univ y))
  have hax : a x ≠ 0 := by
    intro hz
    have hpos : 0 < ‖a‖ := (@norm_pos_iff (Algebra X n) _ a).mpr ha
    rw [hz, norm_zero] at hnorm
    linarith
  obtain ⟨p, hp⟩ := FiniteOperator.unitNormingSet_nonempty n (a x) hax
  exact ⟨(x, ⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩), hp.2.2.trans hnorm⟩

theorem unitCoefficientFilter_surjective :
    Function.Surjective (unitCoefficientFilter (X := X) n) :=
  NormedSpace.MaximalBirkhoffJamesFilter.surjective_of_compact_norming_sets
    (E := Algebra X n) (X := X × UnitVector n × UnitVector n)
    (unitCoefficientFilter (X := X) n) (unitCoefficient_normingSet_nonempty (X := X) n)
    (fun a _ => (isClosed_unitCoefficient_normingSet n a).isCompact)
    (isClosed_unitCoefficient_normingSet n)

/-- Exhaustion of the whole actual filter carrier, with no supplied
irreducible-representation classification. -/
theorem coefficientFilter_surjective : Function.Surjective (coefficientFilter (X := X) n) := by
  intro U
  obtain ⟨p, hp⟩ := unitCoefficientFilter_surjective (X := X) n U
  refine ⟨(p.1,
    Projectivization.mk ℂ p.2.1.val
      (norm_ne_zero_iff.mp (by rw [p.2.1.property]; exact one_ne_zero)),
    Projectivization.mk ℂ p.2.2.val
      (norm_ne_zero_iff.mp (by rw [p.2.2.property]; exact one_ne_zero))), ?_⟩
  rw [coefficientFilter_mk_of_norm_eq_one]
  exact hp

def coordinateEquiv : Coordinate X n ≃
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n) :=
  Equiv.ofBijective (coefficientFilter n)
    ⟨coefficientFilter_injective n, coefficientFilter_surjective n⟩

@[simp] theorem coordinateEquiv_apply (p : Coordinate X n) :
    coordinateEquiv n p = coefficientFilter n p := rfl

@[simp] theorem coordinateEquiv_symm_apply_apply (p : Coordinate X n) :
    (coordinateEquiv (X := X) n).symm (coefficientFilter n p) = p :=
  (coordinateEquiv n).symm_apply_apply p

/-- The action is independent of every choice of a scalar representative. -/
def projectiveFieldCoordinateEquiv
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    Coordinate X n ≃ Coordinate X n where
  toFun p := (p.1, p.2.1,
    Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g p.1) p.2.2)
  invFun p := (p.1, p.2.1,
    (Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g p.1)).symm p.2.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The prescribed field action on the whole existing maximal-filter carrier. -/
def projectiveFieldFilterEquiv
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n) :=
  (coordinateEquiv n).symm.trans ((projectiveFieldCoordinateEquiv n g).trans (coordinateEquiv n))

@[simp] theorem projectiveFieldFilterEquiv_coefficientFilter
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (p : Coordinate X n) :
    projectiveFieldFilterEquiv n g (coefficientFilter n p) =
      coefficientFilter n (projectiveFieldCoordinateEquiv n g p) := by
  simp [projectiveFieldFilterEquiv]

theorem projectiveFieldCoordinateEquiv_symm
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (projectiveFieldCoordinateEquiv n g).symm =
      projectiveFieldCoordinateEquiv n (fun x => (g x)⁻¹) := by
  apply Equiv.ext
  intro p
  simp only [projectiveFieldCoordinateEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    Projectivization.projectiveUnitaryAction_inv_apply]

theorem projectiveFieldFilterEquiv_symm
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (projectiveFieldFilterEquiv n g).symm =
      projectiveFieldFilterEquiv n (fun x => (g x)⁻¹) := by
  ext U
  obtain ⟨p, rfl⟩ := (coordinateEquiv (X := X) n).surjective U
  simp [projectiveFieldFilterEquiv, projectiveFieldCoordinateEquiv_symm]

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
