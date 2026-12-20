/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2DiagonalFilters
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NormingIncidence

/-!
# A homogeneous norm-preserving piecewise bijective filter lift

Only diagonal operators with unequal diagonal moduli have their two diagonal
entries exchanged. All other actual bounded operators are fixed. The map is
an involution, respects every complex scalar including zero, and preserves
each element's norm. It literally lifts the prescribed axis transposition.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def swappedDiagonal (d : Fin 2 → ℂ) : Fin 2 → ℂ := ![d 1, d 0]

@[simp] theorem swappedDiagonal_zero (d : Fin 2 → ℂ) : swappedDiagonal d 0 = d 1 := rfl
@[simp] theorem swappedDiagonal_one (d : Fin 2 → ℂ) : swappedDiagonal d 1 = d 0 := rfl

theorem swappedDiagonal_involutive : Function.Involutive swappedDiagonal := by
  intro d
  funext i
  fin_cases i <;> rfl

theorem swappedDiagonal_smul (c : ℂ) (d : Fin 2 → ℂ) :
    swappedDiagonal (c • d) = c • swappedDiagonal d := by
  funext i
  fin_cases i <;> rfl

theorem norm_diagonalOperator_swappedDiagonal (d : Fin 2 → ℂ) :
    ‖diagonalOperator (swappedDiagonal d)‖ = ‖diagonalOperator d‖ := by
  rw [norm_diagonalOperator_two, norm_diagonalOperator_two]
  exact max_comm _ _

def IsUnequalDiagonal (a : Algebra 2) : Prop :=
  ∃ d : Fin 2 → ℂ, a = diagonalOperator d ∧ ‖d 0‖ ≠ ‖d 1‖

theorem isUnequalDiagonal_diagonal_iff (d : Fin 2 → ℂ) :
    IsUnequalDiagonal (diagonalOperator d) ↔ ‖d 0‖ ≠ ‖d 1‖ := by
  constructor
  · rintro ⟨e, he, hne⟩
    have hde := congrArg diagonalEntries he
    simp only [diagonalEntries_diagonalOperator] at hde
    simpa only [hde] using hne
  · exact fun h => ⟨d, rfl, h⟩

theorem not_isUnequalDiagonal_zero : ¬ IsUnequalDiagonal (0 : Algebra 2) := by
  have hzero : (0 : Algebra 2) = diagonalOperator (0 : Fin 2 → ℂ) :=
    (map_zero (diagonalLinearIsometry 2)).symm
  rw [hzero, isUnequalDiagonal_diagonal_iff]
  simp

def piecewiseDiagonalSwap (a : Algebra 2) : Algebra 2 :=
  if IsUnequalDiagonal a then diagonalOperator (swappedDiagonal (diagonalEntries a)) else a

theorem piecewiseDiagonalSwap_diagonal (d : Fin 2 → ℂ) :
    piecewiseDiagonalSwap (diagonalOperator d) =
      if ‖d 0‖ ≠ ‖d 1‖ then diagonalOperator (swappedDiagonal d) else diagonalOperator d := by
  simp only [piecewiseDiagonalSwap, isUnequalDiagonal_diagonal_iff,
    diagonalEntries_diagonalOperator]

@[simp]
theorem piecewiseDiagonalSwap_zero : piecewiseDiagonalSwap (0 : Algebra 2) = 0 := by
  simp only [piecewiseDiagonalSwap, not_isUnequalDiagonal_zero, if_false]

theorem piecewiseDiagonalSwap_involutive : Function.Involutive piecewiseDiagonalSwap := by
  intro a
  by_cases ha : IsUnequalDiagonal a
  · obtain ⟨d, rfl, hd⟩ := ha
    rw [piecewiseDiagonalSwap_diagonal, if_pos hd, piecewiseDiagonalSwap_diagonal,
      if_pos (by simpa using hd.symm), swappedDiagonal_involutive]
  · simp only [piecewiseDiagonalSwap, ha, if_false]

theorem norm_piecewiseDiagonalSwap (a : Algebra 2) : ‖piecewiseDiagonalSwap a‖ = ‖a‖ := by
  by_cases ha : IsUnequalDiagonal a
  · obtain ⟨d, rfl, hd⟩ := ha
    rw [piecewiseDiagonalSwap_diagonal, if_pos hd, norm_diagonalOperator_swappedDiagonal]
  · simp only [piecewiseDiagonalSwap, ha, if_false]

theorem isUnequalDiagonal_smul_iff (c : ℂ) (hc : c ≠ 0) (a : Algebra 2) :
    IsUnequalDiagonal (c • a) ↔ IsUnequalDiagonal a := by
  have hforward (d : ℂ) (hd : d ≠ 0) (b : Algebra 2)
      (hb : IsUnequalDiagonal b) : IsUnequalDiagonal (d • b) := by
    obtain ⟨e, rfl, he⟩ := hb
    refine ⟨d • e, (map_smul (diagonalLinearIsometry 2) d e).symm, ?_⟩
    simp only [Pi.smul_apply, norm_smul]
    exact fun h => he (mul_left_cancel₀ (norm_ne_zero_iff.mpr hd) h)
  constructor
  · intro h
    have hh := hforward c⁻¹ (inv_ne_zero hc) (c • a) h
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh
  · exact hforward c hc a

theorem piecewiseDiagonalSwap_smul (c : ℂ) (a : Algebra 2) :
    piecewiseDiagonalSwap (c • a) = c • piecewiseDiagonalSwap a := by
  by_cases hc : c = 0
  · erw [hc, zero_smul ℂ a, zero_smul ℂ (piecewiseDiagonalSwap a), piecewiseDiagonalSwap_zero]
  by_cases ha : IsUnequalDiagonal a
  · obtain ⟨d, rfl, hd⟩ := ha
    have hcd : ‖(c • d) 0‖ ≠ ‖(c • d) 1‖ := by
      simp only [Pi.smul_apply, norm_smul]
      exact fun h => hd (mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) h)
    erw [← map_smul (diagonalLinearIsometry 2) c d]
    change piecewiseDiagonalSwap (diagonalOperator (c • d)) =
      c • piecewiseDiagonalSwap (diagonalOperator d)
    rw [piecewiseDiagonalSwap_diagonal, if_pos hcd,
      piecewiseDiagonalSwap_diagonal, if_pos hd, swappedDiagonal_smul]
    exact map_smul (diagonalLinearIsometry 2) c (swappedDiagonal d)
  · have hca : ¬ IsUnequalDiagonal (c • a) :=
      fun h => ha ((isUnequalDiagonal_smul_iff c hc a).mp h)
    simp only [piecewiseDiagonalSwap, ha, hca, if_false]

def piecewiseDiagonalSwapEquiv : Algebra 2 ≃ Algebra 2 :=
  Function.Involutive.toPerm piecewiseDiagonalSwap piecewiseDiagonalSwap_involutive

theorem diagonal_not_smul_unitary_of_norm_ne (d : Fin 2 → ℂ)
    (hd : ‖d 0‖ ≠ ‖d 1‖) (c : ℂ) (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    diagonalOperator d ≠ c • U.toContinuousLinearMap := by
  intro he
  have hn (i : Fin 2) : ‖d i‖ = ‖c‖ := by
    calc
      ‖d i‖ = ‖diagonalOperator d (standardVector i)‖ :=
        (norm_diagonalOperator_standardVector d i).symm
      _ = ‖(c • U.toContinuousLinearMap) (standardVector i)‖ := by rw [he]
      _ = ‖c‖ := by simp [norm_smul]
  exact hd ((hn 0).trans (hn 1).symm)

theorem normingProfile_diagonal_singleton_of_unequal (d : Fin 2 → ℂ)
    (hd : ‖d 0‖ ≠ ‖d 1‖) : ∃ p, normingProfile 2 (diagonalOperator d) = {p} := by
  have ha : diagonalOperator d ≠ 0 := by
    intro hzero
    have hde := congrArg diagonalEntries hzero
    simp only [diagonalEntries_diagonalOperator] at hde
    have h0 : d 0 = 0 := congrFun hde 0
    have h1 : d 1 = 0 := congrFun hde 1
    exact hd (by simp [h0, h1])
  have hbad (p q : RayPair 2) (hp : p ∈ normingProfile 2 (diagonalOperator d))
      (hq : q ∈ normingProfile 2 (diagonalOperator d)) (hne : p ≠ q) : False := by
    obtain ⟨U, hU⟩ := exists_positive_smul_unitary_of_two_norming
      (diagonalOperator d) ha p q hp hq hne
    exact diagonal_not_smul_unitary_of_norm_ne d hd _ U hU
  rcases normingProfile_trichotomy (diagonalOperator d) with htop | hs | ⟨U, hU⟩
  · apply False.elim
    apply hbad axisPointZero axisPointOne
    · rw [htop]; trivial
    · rw [htop]; trivial
    · exact fun h => standardRay_zero_ne_one (congrArg Prod.fst h)
  · exact hs
  · apply False.elim
    apply hbad
      (standardRay 0, Projectivization.ofLinearIsometryEquiv U (standardRay 0))
      (standardRay 1, Projectivization.ofLinearIsometryEquiv U (standardRay 1))
    · rw [hU]; rfl
    · rw [hU]; rfl
    · exact fun h => standardRay_zero_ne_one (congrArg Prod.fst h)

theorem normingProfile_diagonal_eq_axisZero (d : Fin 2 → ℂ) (hd : ‖d 1‖ < ‖d 0‖) :
    normingProfile 2 (diagonalOperator d) = {axisPointZero} := by
  obtain ⟨p, hp⟩ := normingProfile_diagonal_singleton_of_unequal d hd.ne.symm
  have hmem : axisPointZero ∈ normingProfile 2 (diagonalOperator d) :=
    (mem_axisFilterZero_iff_diagonal _).mpr ⟨d, rfl, hd.le⟩
  have he : axisPointZero = p := by simpa only [hp, Set.mem_singleton_iff] using hmem
  simpa only [← he] using hp

theorem normingProfile_diagonal_eq_axisOne (d : Fin 2 → ℂ) (hd : ‖d 0‖ < ‖d 1‖) :
    normingProfile 2 (diagonalOperator d) = {axisPointOne} := by
  obtain ⟨p, hp⟩ := normingProfile_diagonal_singleton_of_unequal d hd.ne
  have hmem : axisPointOne ∈ normingProfile 2 (diagonalOperator d) :=
    (mem_axisFilterOne_iff_diagonal _).mpr ⟨d, rfl, hd.le⟩
  have he : axisPointOne = p := by simpa only [hp, Set.mem_singleton_iff] using hmem
  simpa only [← he] using hp

theorem mem_axisFilterZero_iff_mem_axisFilterOne_of_not_unequal
    (a : Algebra 2) (ha : ¬ IsUnequalDiagonal a) :
    a ∈ (axisFilterZero : Set (Algebra 2)) ↔ a ∈ (axisFilterOne : Set (Algebra 2)) := by
  constructor
  · intro h
    obtain ⟨d, had, hd⟩ := (mem_axisFilterZero_iff_diagonal a).mp h
    have he : ‖d 0‖ = ‖d 1‖ := by
      by_contra hn
      exact ha ⟨d, had, hn⟩
    exact (mem_axisFilterOne_iff_diagonal a).mpr ⟨d, had, he.le⟩
  · intro h
    obtain ⟨d, had, hd⟩ := (mem_axisFilterOne_iff_diagonal a).mp h
    have he : ‖d 0‖ = ‖d 1‖ := by
      by_contra hn
      exact ha ⟨d, had, hn⟩
    exact (mem_axisFilterZero_iff_diagonal a).mpr ⟨d, had, he.ge⟩

theorem independentAxisSwap_axisPointOne :
    independentOrbitSwap {orthogonalPairOrbit axisPointZero} axisPointOne = axisPointZero := by
  rw [← simultaneousOrthogonal_axisPointZero,
    ← independentOrbitSwap_singleton_self axisPointZero]
  exact independentOrbitSwap_involutive {orthogonalPairOrbit axisPointZero} axisPointZero

theorem image_normingProfile_axisSwap_of_not_unequal
    (a : Algebra 2) (ha : ¬ IsUnequalDiagonal a) :
    independentOrbitSwap {orthogonalPairOrbit axisPointZero} '' normingProfile 2 a =
      normingProfile 2 a := by
  rcases normingProfile_trichotomy a with htop | ⟨p, hp⟩ | ⟨U, hU⟩
  · rw [htop, Set.image_univ, Set.range_eq_univ.mpr (independentOrbitSwap {orthogonalPairOrbit axisPointZero}).surjective]
  · have hnot0 : p ≠ axisPointZero := by
      intro he
      have hmem0 : a ∈ (axisFilterZero : Set (Algebra 2)) := by
        change axisPointZero ∈ normingProfile 2 a
        rw [hp, he]
        exact Set.mem_singleton _
      have hmem1 := (mem_axisFilterZero_iff_mem_axisFilterOne_of_not_unequal a ha).mp hmem0
      have hpoint : axisPointOne = axisPointZero := by
        change axisPointOne ∈ normingProfile 2 a at hmem1
        simpa only [hp, he, Set.mem_singleton_iff] using hmem1
      exact standardRay_zero_ne_one (congrArg Prod.fst hpoint).symm
    have hnot1 : p ≠ axisPointOne := by
      intro he
      have hmem1 : a ∈ (axisFilterOne : Set (Algebra 2)) := by
        change axisPointOne ∈ normingProfile 2 a
        rw [hp, he]
        exact Set.mem_singleton _
      have hmem0 := (mem_axisFilterZero_iff_mem_axisFilterOne_of_not_unequal a ha).mpr hmem1
      have hpoint : axisPointZero = axisPointOne := by
        change axisPointZero ∈ normingProfile 2 a at hmem0
        simpa only [hp, he, Set.mem_singleton_iff] using hmem0
      exact standardRay_zero_ne_one (congrArg Prod.fst hpoint)
    rw [hp, Set.image_singleton, independentOrbitSwap_singleton_of_ne]
    · exact hnot0
    · simpa only [simultaneousOrthogonal_axisPointZero] using hnot1
  · rw [hU, independentOrbitSwap_image_unitaryGraph]

theorem normingProfile_piecewiseDiagonalSwap (a : Algebra 2) :
    normingProfile 2 (piecewiseDiagonalSwap a) =
      independentOrbitSwap {orthogonalPairOrbit axisPointZero} '' normingProfile 2 a := by
  by_cases ha : IsUnequalDiagonal a
  · obtain ⟨d, rfl, hd⟩ := ha
    rw [piecewiseDiagonalSwap_diagonal, if_pos hd]
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · rw [normingProfile_diagonal_eq_axisOne d hlt,
        normingProfile_diagonal_eq_axisZero (swappedDiagonal d) (by simpa using hlt),
        Set.image_singleton, independentAxisSwap_axisPointOne]
    · rw [normingProfile_diagonal_eq_axisZero d hgt,
        normingProfile_diagonal_eq_axisOne (swappedDiagonal d) (by simpa using hgt),
        Set.image_singleton, independentOrbitSwap_singleton_self,
        simultaneousOrthogonal_axisPointZero]
  · rw [piecewiseDiagonalSwap, if_neg ha,
      image_normingProfile_axisSwap_of_not_unequal a ha]

/-- Literal images of all actual filter carriers, with this same involution. -/
theorem piecewiseDiagonalSwap_isFilterLifting :
    NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting axisTransposition
      piecewiseDiagonalSwapEquiv := by
  apply (NormedSpace.MaximalBirkhoffJamesFilter.isFilterLifting_iff_image_elementNormingSet
    axisTransposition piecewiseDiagonalSwapEquiv).mpr
  intro a
  rw [← image_normingProfile 2 a, ← image_normingProfile 2 (piecewiseDiagonalSwapEquiv a)]
  change coordinateEquiv 2 '' normingProfile 2 (piecewiseDiagonalSwap a) =
    axisTransposition '' (coordinateEquiv 2 '' normingProfile 2 a)
  rw [normingProfile_piecewiseDiagonalSwap, Set.image_image, Set.image_image]
  apply congrArg (fun f : RayPair 2 →
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) => f '' normingProfile 2 a)
  funext p
  exact (coordinateFilterMap_apply 2
    (independentOrbitSwap {orthogonalPairOrbit axisPointZero}) p).symm

/-- The concrete two-sorted automorphism and the explicit reconstruction failure. -/
theorem exists_homogeneous_norm_preserving_filterLift_not_join :
    ∃ (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) (T : Algebra 2 ≃ Algebra 2),
      Function.Involutive T ∧ (∀ c : ℂ, ∀ a, T (c • a) = c • T a) ∧
      (∀ a, ‖T a‖ = ‖a‖) ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h T ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) h :=
  ⟨axisTransposition, piecewiseDiagonalSwapEquiv, piecewiseDiagonalSwap_involutive,
    piecewiseDiagonalSwap_smul, norm_piecewiseDiagonalSwap,
    piecewiseDiagonalSwap_isFilterLifting, axisTransposition_not_preserves_joinClosure⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
