/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixCoordinates

/-!
# A continuous unitary section lifts its prescribed matrix-field action

Pointwise left multiplication is a complex linear isometric equivalence of
the actual continuous matrix algebra. It realizes the same PU field action
on literal filters and right kernels, with the same inverse; consequently
both raw closures are preserved on arbitrary subsets.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

open NonUnitalCStarRepresentation

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable (n : ℕ) [NeZero n]

abbrev UnitaryField := C(X, FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)

def inverseUnitaryField (s : UnitaryField (X := X) n) : UnitaryField (X := X) n :=
  ⟨fun x => (s x).symm, s.continuous.inv⟩

@[simp] theorem inverseUnitaryField_apply (s : UnitaryField (X := X) n) (x : X) :
    inverseUnitaryField n s x = (s x).symm := rfl

def unitaryLeftMap (s : UnitaryField (X := X) n) (a : Algebra X n) : Algebra X n :=
  ⟨fun x => (s x : FiniteOperator.Algebra n) * a x,
    (LinearIsometryEquiv.continuous_coeContinuousLinearMap.comp s.continuous).mul a.continuous⟩

@[simp] theorem unitaryLeftMap_apply
    (s : UnitaryField (X := X) n) (a : Algebra X n) (x : X) :
    unitaryLeftMap n s a x = (s x : FiniteOperator.Algebra n) * a x := rfl

theorem norm_unitaryLeftMap_apply
    (s : UnitaryField (X := X) n) (a : Algebra X n) (x : X) :
    ‖unitaryLeftMap n s a x‖ = ‖a x‖ :=
  CStarRing.norm_coe_unitary_mul (Unitary.linearIsometryEquiv.symm (s x)) (a x)

theorem norm_unitaryLeftMap (s : UnitaryField (X := X) n) (a : Algebra X n) :
    ‖unitaryLeftMap n s a‖ = ‖a‖ := by
  simp only [ContinuousMap.norm_eq_iSup_norm, norm_unitaryLeftMap_apply]

/-- The literal forward map and literal pointwise-inverse map form the same
surjective complex-linear isometry. -/
def unitaryLeftLinearIsometryEquiv (s : UnitaryField (X := X) n) :
    Algebra X n ≃ₗᵢ[ℂ] Algebra X n where
  toFun := unitaryLeftMap n s
  invFun := unitaryLeftMap n (inverseUnitaryField n s)
  left_inv a := by
    ext x v : 2
    change (s x).symm ((s x) (a x v)) = a x v
    exact (s x).symm_apply_apply _
  right_inv a := by
    ext x v : 2
    change (s x) ((s x).symm (a x v)) = a x v
    exact (s x).apply_symm_apply _
  map_add' a b := by ext x : 1; exact mul_add (s x : FiniteOperator.Algebra n) (a x) (b x)
  map_smul' c a := by ext x : 1; exact mul_smul_comm c (s x : FiniteOperator.Algebra n) (a x)
  norm_map' := norm_unitaryLeftMap n s

@[simp] theorem unitaryLeftLinearIsometryEquiv_apply
    (s : UnitaryField (X := X) n) (a : Algebra X n) (x : X) :
    unitaryLeftLinearIsometryEquiv n s a x = (s x : FiniteOperator.Algebra n) * a x := rfl

@[simp] theorem unitaryLeftLinearIsometryEquiv_symm_apply
    (s : UnitaryField (X := X) n) (a : Algebra X n) (x : X) :
    (unitaryLeftLinearIsometryEquiv n s).symm a x =
      ((s x).symm : FiniteOperator.Algebra n) * a x := rfl

theorem coefficientFilter_unitaryOutput (x : X) (p : FiniteOperator.RayPair n)
    (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n) :
    coefficientFilter n (x, p.1, Projectivization.ofLinearIsometryEquiv U p.2) =
      coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n x)
        (evaluation_isIrreducible n x) p.1.unitRepresentative (U p.2.unitRepresentative)
        p.1.norm_unitRepresentative (by rw [U.norm_map, p.2.norm_unitRepresentative]) := by
  have hξ := p.1.unitRepresentative_ne_zero
  have hη : U p.2.unitRepresentative ≠ 0 := by
    simpa only [map_zero] using U.injective.ne p.2.unitRepresentative_ne_zero
  have hpair : (p.1, Projectivization.ofLinearIsometryEquiv U p.2) =
      (Projectivization.mk ℂ p.1.unitRepresentative hξ,
        Projectivization.mk ℂ (U p.2.unitRepresentative) hη) := by
    apply Prod.ext
    · exact p.1.mk_unitRepresentative.symm
    · conv_lhs => rw [← p.2.mk_unitRepresentative]
      rfl
  rw [hpair]
  exact coefficientFilter_mk_of_norm_eq_one n x _ _ p.1.norm_unitRepresentative
    (by rw [U.norm_map, p.2.norm_unitRepresentative])

theorem mem_unitaryLeftMap_projectiveFieldFilterEquiv_iff
    (s : UnitaryField (X := X) n) (p : Coordinate X n) (a : Algebra X n) :
    unitaryLeftMap n s a ∈
        (projectiveFieldFilterEquiv n
          (fun x => Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x))
          (coefficientFilter n p) : Set (Algebra X n)) ↔
      a ∈ (coefficientFilter n p : Set (Algebra X n)) := by
  rw [projectiveFieldFilterEquiv_coefficientFilter]
  change unitaryLeftMap n s a ∈
    (coefficientFilter n (p.1, p.2.1,
      Projectivization.ofLinearIsometryEquiv (s p.1) p.2.2) : Set _) ↔ _
  rw [coefficientFilter_unitaryOutput]
  change ‖inner ℂ (s p.1 p.2.2.unitRepresentative)
    (s p.1 (a p.1 p.2.1.unitRepresentative))‖ = ‖unitaryLeftMap n s a‖ ↔
      ‖inner ℂ p.2.2.unitRepresentative (a p.1 p.2.1.unitRepresentative)‖ = ‖a‖
  rw [(s p.1).inner_map_map, norm_unitaryLeftMap]

theorem isFilterLifting_unitaryLeftLinearIsometryEquiv
    (s : UnitaryField (X := X) n) :
    NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
      (projectiveFieldFilterEquiv n
        (fun x => Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x)))
      (unitaryLeftLinearIsometryEquiv n s).toEquiv := by
  intro U
  obtain ⟨p, rfl⟩ := (coordinateEquiv (X := X) n).surjective U
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_unitaryLeftMap_projectiveFieldFilterEquiv_iff n s p a).2 ha
  · intro hb
    refine ⟨(unitaryLeftLinearIsometryEquiv n s).symm b, ?_,
      (unitaryLeftLinearIsometryEquiv n s).apply_symm_apply b⟩
    apply (mem_unitaryLeftMap_projectiveFieldFilterEquiv_iff n s p _).1
    change unitaryLeftLinearIsometryEquiv n s
      ((unitaryLeftLinearIsometryEquiv n s).symm b) ∈ _
    simpa only [LinearIsometryEquiv.apply_symm_apply] using! hb

theorem isBirkhoffJamesLifting_unitaryLeftLinearIsometryEquiv
    (s : UnitaryField (X := X) n) :
    NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
      (projectiveFieldFilterEquiv n
        (fun x => Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x)))
      (unitaryLeftLinearIsometryEquiv n s).toEquiv := by
  let S := unitaryLeftLinearIsometryEquiv n s
  have hBJ (a b : Algebra X n) :
      NormedSpace.BirkhoffJamesOrthogonal ℂ (S a) (S b) ↔
        NormedSpace.BirkhoffJamesOrthogonal ℂ a b := by
    simp only [NormedSpace.BirkhoffJamesOrthogonal, ← S.map_smul, ← S.map_add, S.norm_map]
  exact ⟨(@NormedSpace.MaximalBirkhoffJamesFilter.isFilterLifting_iff_isKernelLifting
    (Algebra X n) (Algebra X n) inferInstance (inferInstance : NormedSpace ℂ (Algebra X n))
    inferInstance (inferInstance : NormedSpace ℂ (Algebra X n))
    (projectiveFieldFilterEquiv n (fun x => Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x)))
    S.toEquiv (by exact hBJ)).1 (isFilterLifting_unitaryLeftLinearIsometryEquiv n s), hBJ⟩

/-- Continuous liftability supplies all three liftings of the original field
map. The field `g` is unchanged, and the inverse uses this same `S.symm`. -/
theorem exists_linearIsometryEquiv_of_continuous_unitary_lift
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (s : UnitaryField (X := X) n)
    (hs : ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) :
    ∃ S : Algebra X n ≃ₗᵢ[ℂ] Algebra X n,
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
        (projectiveFieldFilterEquiv n g) S.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
        (projectiveFieldFilterEquiv n g) S.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
        (projectiveFieldFilterEquiv n g).symm S.symm.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
        (projectiveFieldFilterEquiv n g).symm S.symm.toEquiv := by
  have hg : (fun x => Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x)) = g :=
    funext hs
  have hf := isFilterLifting_unitaryLeftLinearIsometryEquiv n s
  have hb := isBirkhoffJamesLifting_unitaryLeftLinearIsometryEquiv n s
  rw [hg] at hf hb
  exact ⟨unitaryLeftLinearIsometryEquiv n s, hf, hb, hf.symm, hb.symm⟩

theorem preservesClosures_of_continuous_unitary_lift
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (s : UnitaryField (X := X) n)
    (hs : ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) :
    NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures (A := Algebra X n) (B := Algebra X n)
      (projectiveFieldFilterEquiv n g) := by
  obtain ⟨S, -, hS, -⟩ := exists_linearIsometryEquiv_of_continuous_unitary_lift n g s hs
  exact hS.preservesClosures

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
