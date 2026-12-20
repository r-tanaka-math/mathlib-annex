/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorKernels

/-!
# A concrete actual-M₂ transposition preserves meet and fails join

The coordinate points use ordinary nonzero vectors; normalization is handled
by the exact coefficient-kernel theorem. The separating matrix is interpreted
as an operator on Euclidean space, never with a default matrix norm.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization BigOperators

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def standardVector (i : Fin 2) : Hilbert 2 := EuclideanSpace.basisFun (Fin 2) ℂ i

@[simp]
theorem norm_standardVector (i : Fin 2) : ‖standardVector i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one i

theorem standardVector_ne_zero (i : Fin 2) : standardVector i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_standardVector]; exact one_ne_zero)

@[simp]
theorem standardVector_apply (i j : Fin 2) : standardVector i j = if j = i then 1 else 0 := by
  simp [standardVector, EuclideanSpace.basisFun_apply, PiLp.single_apply]

@[simp]
theorem inner_standardVector (i : Fin 2) (x : Hilbert 2) :
    inner ℂ (standardVector i) x = x i :=
  EuclideanSpace.basisFun_inner (Fin 2) ℂ x i

def standardRay (i : Fin 2) : ℙ ℂ (Hilbert 2) :=
  Projectivization.mk ℂ (standardVector i) (standardVector_ne_zero i)

theorem orthogonalRay_standardRay_zero : orthogonalRay (standardRay 0) = standardRay 1 := by
  apply Eq.symm
  apply orthogonalRay_unique
  rw [standardRay, standardRay,
    Projectivization.transitionProbability_mk_of_norm_eq_one _ _
      (norm_standardVector 0) (norm_standardVector 1)]
  simp

theorem standardRay_zero_ne_one : standardRay 0 ≠ standardRay 1 := by
  intro he
  exact orthogonalRay_ne_self (standardRay 0) (orthogonalRay_standardRay_zero.trans he.symm)

def sumVector : Hilbert 2 := standardVector 0 + standardVector 1

theorem sumVector_ne_zero : sumVector ≠ 0 := by
  intro hz
  have h := congrArg (fun x : Hilbert 2 => x 0) hz
  norm_num [sumVector] at h

def sumRay : ℙ ℂ (Hilbert 2) := Projectivization.mk ℂ sumVector sumVector_ne_zero

theorem sumRay_ne_standardRay (i : Fin 2) : sumRay ≠ standardRay i := by
  intro he
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  fin_cases i
  · have h := congrArg (fun x : Hilbert 2 => x 1) hc
    norm_num [sumVector] at h
  · have h := congrArg (fun x : Hilbert 2 => x 0) hc
    norm_num [sumVector] at h

def axisPointZero : RayPair 2 := (standardRay 0, standardRay 0)
def axisPointOne : RayPair 2 := (standardRay 1, standardRay 1)
def mixedPoint : RayPair 2 := (standardRay 0, sumRay)
def crossPoint : RayPair 2 := (standardRay 0, standardRay 1)

theorem simultaneousOrthogonal_axisPointZero :
    simultaneousOrthogonal axisPointZero = axisPointOne := by
  simp [axisPointZero, axisPointOne, simultaneousOrthogonal_apply,
    orthogonalRay_standardRay_zero]

theorem mixedPoint_ne_axisPointZero : mixedPoint ≠ axisPointZero :=
  fun h => sumRay_ne_standardRay 0 (congrArg Prod.snd h)

theorem mixedPoint_ne_axisPointOne : mixedPoint ≠ axisPointOne :=
  fun h => standardRay_zero_ne_one (congrArg Prod.fst h)

theorem crossPoint_ne_axisPointZero : crossPoint ≠ axisPointZero :=
  fun h => standardRay_zero_ne_one (congrArg Prod.snd h).symm

theorem crossPoint_ne_axisPointOne : crossPoint ≠ axisPointOne :=
  fun h => standardRay_zero_ne_one (congrArg Prod.fst h)

def axisFilterZero := coordinateEquiv 2 axisPointZero
def axisFilterOne := coordinateEquiv 2 axisPointOne
def mixedFilter := coordinateEquiv 2 mixedPoint
def crossFilter := coordinateEquiv 2 crossPoint

theorem kernel_axisFilterZero :
    NormedSpace.birkhoffJamesKernel ℂ (axisFilterZero : Set (Algebra 2)) =
      {a | (a (standardVector 0)) 0 = 0} := by
  rw [axisFilterZero, coordinateEquiv_apply, axisPointZero, standardRay,
    birkhoffJamesKernel_coefficientFilter_mk]
  simp only [inner_standardVector]

theorem kernel_axisFilterOne :
    NormedSpace.birkhoffJamesKernel ℂ (axisFilterOne : Set (Algebra 2)) =
      {a | (a (standardVector 1)) 1 = 0} := by
  rw [axisFilterOne, coordinateEquiv_apply, axisPointOne, standardRay,
    birkhoffJamesKernel_coefficientFilter_mk]
  simp only [inner_standardVector]

theorem kernel_mixedFilter :
    NormedSpace.birkhoffJamesKernel ℂ (mixedFilter : Set (Algebra 2)) =
      {a | (a (standardVector 0)) 0 + (a (standardVector 0)) 1 = 0} := by
  rw [mixedFilter, coordinateEquiv_apply, mixedPoint, standardRay, sumRay,
    birkhoffJamesKernel_coefficientFilter_mk]
  simp only [sumVector, inner_add_left, inner_standardVector]

theorem kernel_crossFilter :
    NormedSpace.birkhoffJamesKernel ℂ (crossFilter : Set (Algebra 2)) =
      {a | (a (standardVector 0)) 1 = 0} := by
  rw [crossFilter, coordinateEquiv_apply, crossPoint, standardRay, standardRay,
    birkhoffJamesKernel_coefficientFilter_mk]
  simp only [inner_standardVector]

theorem crossFilter_mem_join_axis_mixed :
    crossFilter ∈ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)
      {axisFilterZero, mixedFilter} := by
  apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
    ℂ (Algebra 2)).mpr
  intro a ha
  have hp := Set.mem_iInter.mp (Set.mem_iInter.mp ha axisFilterZero) (by simp)
  have hr := Set.mem_iInter.mp (Set.mem_iInter.mp ha mixedFilter) (by simp)
  rw [kernel_axisFilterZero] at hp
  rw [kernel_mixedFilter] at hr
  rw [kernel_crossFilter]
  change (a (standardVector 0)) 1 = 0
  change (a (standardVector 0)) 0 = 0 at hp
  change (a (standardVector 0)) 0 + (a (standardVector 0)) 1 = 0 at hr
  simpa only [hp, zero_add] using hr

theorem toEuclideanCLM_apply_coordinates (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x : Hilbert 2) (i : Fin 2) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M x i = M i 0 * x 0 + M i 1 * x 1 := by
  change (∑ j : Fin 2, M i j * x j) = _
  rw [Fin.sum_univ_two]

def joinFailureWitness : Algebra 2 := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(1 : ℂ), 0; -1, 0]

theorem joinFailureWitness_mem_axisOne_kernel :
    joinFailureWitness ∈ NormedSpace.birkhoffJamesKernel ℂ
      (axisFilterOne : Set (Algebra 2)) := by
  rw [kernel_axisFilterOne]
  norm_num [joinFailureWitness, toEuclideanCLM_apply_coordinates]

theorem joinFailureWitness_mem_mixed_kernel :
    joinFailureWitness ∈ NormedSpace.birkhoffJamesKernel ℂ
      (mixedFilter : Set (Algebra 2)) := by
  rw [kernel_mixedFilter]
  norm_num [joinFailureWitness, toEuclideanCLM_apply_coordinates]

theorem joinFailureWitness_notMem_cross_kernel :
    joinFailureWitness ∉ NormedSpace.birkhoffJamesKernel ℂ
      (crossFilter : Set (Algebra 2)) := by
  rw [kernel_crossFilter]
  norm_num [joinFailureWitness, toEuclideanCLM_apply_coordinates]

theorem crossFilter_notMem_join_axisOne_mixed :
    crossFilter ∉ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)
      {axisFilterOne, mixedFilter} := by
  intro h
  apply joinFailureWitness_notMem_cross_kernel
  apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
    ℂ (Algebra 2)).mp h
  apply Set.mem_iInter.mpr
  intro U
  apply Set.mem_iInter.mpr
  intro hU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl
  · exact joinFailureWitness_mem_axisOne_kernel
  · exact joinFailureWitness_mem_mixed_kernel

/-- Exactly one simultaneous orthogonal orbit is swapped. -/
def axisTransposition :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) :=
  independentOrbitFilterSwap {orthogonalPairOrbit axisPointZero}

@[simp]
theorem axisTransposition_axisFilterZero : axisTransposition axisFilterZero = axisFilterOne := by
  rw [axisTransposition, axisFilterZero, axisFilterOne, independentOrbitFilterSwap,
    coordinateFilterMap_apply, independentOrbitSwap_singleton_self,
    simultaneousOrthogonal_axisPointZero]

@[simp]
theorem axisTransposition_axisFilterOne : axisTransposition axisFilterOne = axisFilterZero := by
  rw [← axisTransposition_axisFilterZero]
  exact independentOrbitFilterSwap_involutive {orthogonalPairOrbit axisPointZero} _

@[simp]
theorem axisTransposition_mixedFilter : axisTransposition mixedFilter = mixedFilter := by
  change coordinateFilterMap 2 (independentOrbitSwap {orthogonalPairOrbit axisPointZero})
    (coordinateEquiv 2 mixedPoint) = coordinateEquiv 2 mixedPoint
  rw [coordinateFilterMap_apply, independentOrbitSwap_singleton_of_ne]
  · exact mixedPoint_ne_axisPointZero
  · simpa only [simultaneousOrthogonal_axisPointZero] using mixedPoint_ne_axisPointOne

@[simp]
theorem axisTransposition_crossFilter : axisTransposition crossFilter = crossFilter := by
  change coordinateFilterMap 2 (independentOrbitSwap {orthogonalPairOrbit axisPointZero})
    (coordinateEquiv 2 crossPoint) = coordinateEquiv 2 crossPoint
  rw [coordinateFilterMap_apply, independentOrbitSwap_singleton_of_ne]
  · exact crossPoint_ne_axisPointZero
  · simpa only [simultaneousOrthogonal_axisPointZero] using crossPoint_ne_axisPointOne

theorem axisTransposition_preserves_meetClosure :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) axisTransposition :=
  independentOrbitFilterSwap_preserves_meetClosure {orthogonalPairOrbit axisPointZero}

theorem axisTransposition_not_preserves_joinClosure :
    ¬ ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) axisTransposition := by
  intro h
  have hmem := Set.mem_image_of_mem axisTransposition crossFilter_mem_join_axis_mixed
  rw [h {axisFilterZero, mixedFilter}] at hmem
  simp only [Set.image_insert_eq, Set.image_singleton, axisTransposition_axisFilterZero,
    axisTransposition_mixedFilter, axisTransposition_crossFilter] at hmem
  exact crossFilter_notMem_join_axisOne_mixed hmem

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
