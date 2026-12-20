/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorPairInfinite
import MathlibAnnex.Analysis.Complex.DistinctUnitPhases

/-!
# Exact finite closed norming sets in full matrix blocks

The identity and a diagonal operator with distinct unit phases expose the
standard diagonal ray pairs. A diagonal projection selects any nonempty
subset. This realizes size `n` without excluding scalar blocks; the empty
subset is not asserted closed in the scalar raw-closure exception.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Classical LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

variable (n : ℕ) [NeZero n]

def coordinateBasisVector (i : Fin n) : Hilbert n := EuclideanSpace.basisFun (Fin n) ℂ i

@[simp] theorem norm_coordinateBasisVector (i : Fin n) : ‖coordinateBasisVector n i‖ = 1 := by
  simp [coordinateBasisVector]

theorem coordinateBasisVector_ne_zero (i : Fin n) : coordinateBasisVector n i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_coordinateBasisVector]; exact one_ne_zero)

@[simp] theorem coordinateBasisVector_apply (i j : Fin n) :
    coordinateBasisVector n i j = if j = i then 1 else 0 := by
  simp [coordinateBasisVector, EuclideanSpace.basisFun_apply, PiLp.single_apply]

def coordinateBasisRay (i : Fin n) : ℙ ℂ (Hilbert n) :=
  Projectivization.mk ℂ (coordinateBasisVector n i) (coordinateBasisVector_ne_zero n i)

def coordinateBasisPair (i : Fin n) : RayPair n :=
  (coordinateBasisRay n i, coordinateBasisRay n i)

theorem coordinateBasisRay_injective : Function.Injective (coordinateBasisRay n) := by
  intro i j hij
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hij
  by_contra hne
  have hi := congrArg (fun x : Hilbert n => x i) hc
  simpa [hne] using hi

theorem coordinateBasisPair_injective : Function.Injective (coordinateBasisPair n) := by
  intro i j hij
  exact coordinateBasisRay_injective n (congrArg Prod.fst hij)

theorem mem_normingProfile_one_iff (p : RayPair n) :
    p ∈ normingProfile n (1 : Algebra n) ↔ p.1 = p.2 := by
  have h := normingProfile_unitary n (LinearIsometryEquiv.refl ℂ (Hilbert n))
  change normingProfile n (1 : Algebra n) =
    {p : RayPair n | Projectivization.ofLinearIsometryEquiv
      (LinearIsometryEquiv.refl ℂ (Hilbert n)) p.1 = p.2} at h
  rw [h]
  change Projectivization.ofLinearIsometryEquiv
    (LinearIsometryEquiv.refl ℂ (Hilbert n)) p.1 = p.2 ↔ p.1 = p.2
  rw [ofLinearIsometryEquiv_unitRepresentative]
  change Projectivization.mk ℂ p.1.unitRepresentative _ = p.2 ↔ p.1 = p.2
  rw [p.1.mk_unitRepresentative]

theorem coordinateBasisPair_mem_normingProfile_diagonal_iff (i : Fin n) (d : Fin n → ℂ) :
    coordinateBasisPair n i ∈ normingProfile n (diagonalOperator d) ↔
      ‖d i‖ = ‖diagonalOperator d‖ := by
  change diagonalOperator d ∈ (coefficientFilter n
    (Projectivization.mk ℂ (coordinateBasisVector n i) _,
      Projectivization.mk ℂ (coordinateBasisVector n i) _) : Set _) ↔ _
  rw [coefficientFilter_mk_of_norm_eq_one n _ _
    (norm_coordinateBasisVector n i) (norm_coordinateBasisVector n i)]
  change ‖inner ℂ (coordinateBasisVector n i)
    (diagonalOperator d (coordinateBasisVector n i))‖ = _ ↔ _
  rw [coordinateBasisVector, EuclideanSpace.basisFun_inner]
  simp only [diagonalOperator_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    if_true, mul_one]

def distinctPhaseOperator : Algebra n := diagonalOperator Complex.finiteUnitPhase

theorem norm_distinctPhaseOperator : ‖distinctPhaseOperator n‖ = 1 := by
  rw [distinctPhaseOperator, norm_diagonalOperator]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Complex.norm_finiteUnitPhase i).le
  · simpa only [Complex.norm_finiteUnitPhase] using
      norm_le_pi_norm (Complex.finiteUnitPhase : Fin n → ℂ) (0 : Fin n)

theorem normingProfile_one_inter_distinctPhaseOperator :
    normingProfile n (1 : Algebra n) ∩ normingProfile n (distinctPhaseOperator n) =
      Set.range (coordinateBasisPair n) := by
  ext p
  constructor
  · rintro ⟨hp1,hpD⟩
    have hpout : p.1 = p.2 := (mem_normingProfile_one_iff n p).mp hp1
    have hD0 : distinctPhaseOperator n ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_distinctPhaseOperator]; exact one_ne_zero)
    obtain ⟨_, hxD, hD⟩ :=
      (mem_normingProfile_iff_topNormingSubmodule_and_outputRay n
        (distinctPhaseOperator n) hD0 p).mp hpD
    rw [← hpout] at hD
    conv_rhs at hD => rw [← p.1.mk_unitRepresentative]
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hD
    let x := p.1.unitRepresentative
    have hx : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h
      push_neg at h
      apply p.1.unitRepresentative_ne_zero
      ext i
      exact h i
    obtain ⟨i,hi⟩ := hx
    have hci : c = Complex.finiteUnitPhase i := by
      apply mul_right_cancel₀ hi
      simpa only [distinctPhaseOperator, diagonalOperator_apply, PiLp.smul_apply,
        smul_eq_mul] using congrArg (fun z : Hilbert n => z i) hc
    have hz (j : Fin n) (hji : j ≠ i) : x j = 0 := by
      by_contra hj
      have hcj : c = Complex.finiteUnitPhase j := by
        apply mul_right_cancel₀ hj
        simpa only [distinctPhaseOperator, diagonalOperator_apply, PiLp.smul_apply,
          smul_eq_mul] using congrArg (fun z : Hilbert n => z j) hc
      exact hji (Complex.finiteUnitPhase_injective n (hcj.symm.trans hci))
    have hvector : x = x i • coordinateBasisVector n i := by
      ext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [hji, hz j hji]
    have hpr : p.1 = coordinateBasisRay n i := by
      rw [← p.1.mk_unitRepresentative]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨x i,hvector.symm⟩
    exact ⟨i, Prod.ext hpr.symm (hpr.symm.trans hpout)⟩
  · rintro ⟨i,rfl⟩
    refine ⟨(mem_normingProfile_one_iff n _).mpr rfl, ?_⟩
    change coordinateBasisPair n i ∈ normingProfile n (diagonalOperator Complex.finiteUnitPhase)
    rw [coordinateBasisPair_mem_normingProfile_diagonal_iff,
      Complex.norm_finiteUnitPhase, ← distinctPhaseOperator, norm_distinctPhaseOperator]

def coordinateProjectionOperator (S : Set (Fin n)) : Algebra n :=
  diagonalOperator (fun i => if i ∈ S then 1 else 0)

theorem norm_coordinateProjectionOperator (S : Set (Fin n)) (hS : S.Nonempty) :
    ‖coordinateProjectionOperator n S‖ = 1 := by
  classical
  rw [coordinateProjectionOperator, norm_diagonalOperator]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    split_ifs <;> norm_num
  · obtain ⟨i,hi⟩ := hS
    simpa [hi] using norm_le_pi_norm (fun i : Fin n => if i ∈ S then (1 : ℂ) else 0) i

theorem coordinateBasisPair_mem_normingProfile_projection_iff
    (S : Set (Fin n)) (hS : S.Nonempty) (i : Fin n) :
    coordinateBasisPair n i ∈ normingProfile n (coordinateProjectionOperator n S) ↔ i ∈ S := by
  classical
  rw [coordinateProjectionOperator, coordinateBasisPair_mem_normingProfile_diagonal_iff,
    ← coordinateProjectionOperator, norm_coordinateProjectionOperator n S hS]
  by_cases hi : i ∈ S <;> simp [hi]

theorem coordinateMeetClosure_coordinateBasisPair_image
    (S : Set (Fin n)) (hS : S.Nonempty) :
    coordinateMeetClosure n (coordinateBasisPair n '' S) = coordinateBasisPair n '' S := by
  have heq : coordinateBasisPair n '' S =
      (normingProfile n (1 : Algebra n) ∩ normingProfile n (distinctPhaseOperator n)) ∩
        normingProfile n (coordinateProjectionOperator n S) := by
    rw [normingProfile_one_inter_distinctPhaseOperator]
    ext p
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,(coordinateBasisPair_mem_normingProfile_projection_iff n S hS i).mpr hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,(coordinateBasisPair_mem_normingProfile_projection_iff n S hS i).mp hi,rfl⟩
  rw [heq]
  apply Set.Subset.antisymm
  · intro p hp
    have h (a : Algebra n) (ha :
        (normingProfile n (1 : Algebra n) ∩ normingProfile n (distinctPhaseOperator n)) ∩
          normingProfile n (coordinateProjectionOperator n S) ⊆ normingProfile n a) :=
      (mem_coordinateMeetClosure n _ p).mp hp a ha
    exact ⟨⟨h 1 (fun _ hx => hx.1.1), h (distinctPhaseOperator n) (fun _ hx => hx.1.2)⟩,
      h (coordinateProjectionOperator n S) (fun _ hx => hx.2)⟩
  · exact (coordinateMeetClosure n).le_closure _

theorem exists_finite_coordinateMeetClosed_ncard_eq :
    ∃ E : Set (RayPair n), E.Finite ∧ coordinateMeetClosure n E = E ∧ E.ncard = n := by
  refine ⟨Set.range (coordinateBasisPair n), Set.finite_range _, ?_, ?_⟩
  · simpa only [Set.image_univ] using
      coordinateMeetClosure_coordinateBasisPair_image n Set.univ Set.univ_nonempty
  · simpa using Set.ncard_range_of_injective (coordinateBasisPair_injective n)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
