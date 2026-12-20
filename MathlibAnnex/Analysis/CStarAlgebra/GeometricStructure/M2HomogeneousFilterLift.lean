/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NormingFibers

/-!
# A homogeneous norm-preserving lifting for every actual M₂ meet automorphism

The operator algebra is partitioned into zero, singleton norming fibers, and
unitary-graph norming fibers. The two nonzero kinds have actual, proved unique
coordinates from `M2NormingFibers`. The prescribed map moves only the fiber
index, retaining every scalar coordinate. Its inverse uses the same frames
and the same chosen unitary representatives.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def graphIndexEquiv (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h) :
    UnitaryGraphIndex ≃ UnitaryGraphIndex where
  toFun G := ⟨h '' G.val, by
    obtain ⟨U, hU⟩ := G.property
    change unitaryGraph U = G.val at hU
    obtain ⟨V, hV⟩ := exists_image_unitaryGraph h hh U
    exact ⟨V, by change unitaryGraph V = _; rw [← hV, hU]⟩⟩
  invFun G := ⟨h.symm '' G.val, by
    obtain ⟨U, hU⟩ := G.property
    change unitaryGraph U = G.val at hU
    obtain ⟨V, hV⟩ := exists_image_unitaryGraph h.symm hh.symm U
    exact ⟨V, by change unitaryGraph V = _; rw [← hV, hU]⟩⟩
  left_inv G := Subtype.ext (h.symm_image_image G.val)
  right_inv G := Subtype.ext (h.image_symm_image G.val)

inductive NormingCoordinate where
  | zero
  | singleton (p : RayPair 2) (d : SingletonParameter)
  | graph (G : UnitaryGraphIndex) (c : NonzeroScalar)

def NormingCoordinate.decode : NormingCoordinate → Algebra 2
  | .zero => 0
  | .singleton p d => singletonFiberMap p d
  | .graph G c => graphFiberMap G c

def NormingCoordinate.profile : NormingCoordinate → Set (RayPair 2)
  | .zero => Set.univ
  | .singleton p _ => {p}
  | .graph G _ => G.val

theorem NormingCoordinate.normingProfile_decode (t : NormingCoordinate) :
    normingProfile 2 t.decode = t.profile := by
  cases t with
  | zero => exact normingProfile_zero 2
  | singleton p d => exact normingProfile_singletonFiberMap p d
  | graph G c => exact normingProfile_graphFiberMap G c

theorem singleton_ne_unitaryGraphIndex (p : RayPair 2) (G : UnitaryGraphIndex) :
    ({p} : Set (RayPair 2)) ≠ G.val := by
  intro h
  apply unitaryGraph_not_subset_orthogonalPair (graphRepresentative G) p
  rw [unitaryGraph_graphRepresentative, ← h]
  exact Set.singleton_subset_iff.mpr (Set.mem_insert p _)

theorem NormingCoordinate.decode_injective : Function.Injective NormingCoordinate.decode := by
  intro s t h
  have hp : s.profile = t.profile := by
    rw [← NormingCoordinate.normingProfile_decode,
      ← NormingCoordinate.normingProfile_decode, h]
  cases s with
  | zero =>
    cases t with
    | zero => rfl
    | singleton p d => exact False.elim (singletonFiberMap_ne_zero p d h.symm)
    | graph G c => exact False.elim (graphFiberMap_ne_zero G c h.symm)
  | singleton p d =>
    cases t with
    | zero => exact False.elim (singletonFiberMap_ne_zero p d h)
    | singleton q e =>
      have hpq : p = q := Set.singleton_injective hp
      subst q
      have hde := singletonFiberMap_injective p h
      subst e
      rfl
    | graph G c => exact False.elim (singleton_ne_unitaryGraphIndex p G hp)
  | graph G c =>
    cases t with
    | zero => exact False.elim (graphFiberMap_ne_zero G c h)
    | singleton p d => exact False.elim (singleton_ne_unitaryGraphIndex p G hp.symm)
    | graph H d =>
      have hGH : G = H := Subtype.ext hp
      subst H
      have hcd := graphFiberMap_injective G h
      subst d
      rfl

theorem NormingCoordinate.decode_surjective : Function.Surjective NormingCoordinate.decode := by
  intro a
  by_cases ha : a = 0
  · exact ⟨.zero, ha.symm⟩
  rcases normingProfile_trichotomy a with htop | ⟨p, hp⟩ | ⟨U, hU⟩
  · exact False.elim (ha ((normingProfile_eq_univ_iff a).mp htop))
  · obtain ⟨d, hd⟩ := (singletonFiberEquiv p).surjective ⟨a, hp⟩
    exact ⟨.singleton p d, congrArg Subtype.val hd⟩
  · let G : UnitaryGraphIndex := ⟨unitaryGraph U, U, rfl⟩
    obtain ⟨c, hc⟩ := (graphFiberEquiv G).surjective ⟨a, hU⟩
    exact ⟨.graph G c, congrArg Subtype.val hc⟩

/-- Actual unique coordinates for every bounded operator, including zero. -/
def normingCoordinateEquiv : NormingCoordinate ≃ Algebra 2 :=
  Equiv.ofBijective NormingCoordinate.decode
    ⟨NormingCoordinate.decode_injective, NormingCoordinate.decode_surjective⟩

@[simp]
theorem normingCoordinateEquiv_apply (t : NormingCoordinate) :
    normingCoordinateEquiv t = t.decode := rfl

def normingCoordinatePermutation (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h) :
    NormingCoordinate ≃ NormingCoordinate where
  toFun
    | .zero => .zero
    | .singleton p d => .singleton (h p) d
    | .graph G c => .graph (graphIndexEquiv h hh G) c
  invFun
    | .zero => .zero
    | .singleton p d => .singleton (h.symm p) d
    | .graph G c => .graph ((graphIndexEquiv h hh).symm G) c
  left_inv t := by cases t <;> simp
  right_inv t := by cases t <;> simp

theorem normingCoordinatePermutation_profile (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (t : NormingCoordinate) :
    (normingCoordinatePermutation h hh t).profile = h '' t.profile := by
  cases t with
  | zero => exact (Set.image_univ.trans (Set.range_eq_univ.mpr h.surjective)).symm
  | singleton p d => exact Set.image_singleton.symm
  | graph G c => rfl

theorem norm_decode_normingCoordinatePermutation (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (t : NormingCoordinate) :
    ‖(normingCoordinatePermutation h hh t).decode‖ = ‖t.decode‖ := by
  cases t with
  | zero => rfl
  | singleton p d => exact (norm_singletonFiberMap (h p) d).trans (norm_singletonFiberMap p d).symm
  | graph G c => exact (norm_graphFiberMap (graphIndexEquiv h hh G) c).trans (norm_graphFiberMap G c).symm

def NormingCoordinate.smul (c : ℂ) (t : NormingCoordinate) : NormingCoordinate :=
  if hc : c = 0 then .zero else
    match t with
    | .zero => .zero
    | .singleton p d => .singleton p (singletonParameterSmul c hc d)
    | .graph G z => .graph G ⟨c * z.val, mul_ne_zero hc z.property⟩

theorem NormingCoordinate.decode_smul (c : ℂ) (t : NormingCoordinate) :
    (t.smul c).decode = c • t.decode := by
  by_cases hc : c = 0
  · subst c
    erw [zero_smul ℂ t.decode]
    simp [NormingCoordinate.smul, NormingCoordinate.decode]
  · cases t with
    | zero =>
      simp only [NormingCoordinate.smul, dif_neg hc, NormingCoordinate.decode]
      symm
      exact smul_zero (A := Algebra 2) c
    | singleton p d =>
      simpa only [NormingCoordinate.smul, dif_neg hc, NormingCoordinate.decode] using
        singletonFiberMap_smul p c hc d
    | graph G z =>
      simp only [NormingCoordinate.smul, dif_neg hc, NormingCoordinate.decode,
        graphFiberMap, smul_smul]

theorem normingCoordinatePermutation_smul (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (c : ℂ) (t : NormingCoordinate) :
    normingCoordinatePermutation h hh (t.smul c) =
      (normingCoordinatePermutation h hh t).smul c := by
  by_cases hc : c = 0 <;> cases t <;>
    simp [NormingCoordinate.smul, hc, normingCoordinatePermutation]

def coordinateHomogeneousLift (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h) :
    Algebra 2 ≃ Algebra 2 :=
  (normingCoordinateEquiv.symm.trans (normingCoordinatePermutation h hh)).trans normingCoordinateEquiv

@[simp]
theorem coordinateHomogeneousLift_decode (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (t : NormingCoordinate) :
    coordinateHomogeneousLift h hh t.decode = (normingCoordinatePermutation h hh t).decode := by
  change coordinateHomogeneousLift h hh (normingCoordinateEquiv t) = _
  simp [coordinateHomogeneousLift, -normingCoordinateEquiv_apply]
  <;> rfl

@[simp]
theorem coordinateHomogeneousLift_symm_decode (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (t : NormingCoordinate) :
    (coordinateHomogeneousLift h hh).symm t.decode =
      ((normingCoordinatePermutation h hh).symm t).decode := by
  change (coordinateHomogeneousLift h hh).symm (normingCoordinateEquiv t) = _
  simp [coordinateHomogeneousLift, -normingCoordinateEquiv_apply]
  <;> rfl

theorem norm_coordinateHomogeneousLift (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (a : Algebra 2) : ‖coordinateHomogeneousLift h hh a‖ = ‖a‖ := by
  obtain ⟨t, rfl⟩ := NormingCoordinate.decode_surjective a
  rw [coordinateHomogeneousLift_decode]
  exact norm_decode_normingCoordinatePermutation h hh t

theorem coordinateHomogeneousLift_smul (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (c : ℂ) (a : Algebra 2) :
    coordinateHomogeneousLift h hh (c • a) = c • coordinateHomogeneousLift h hh a := by
  obtain ⟨t, rfl⟩ := NormingCoordinate.decode_surjective a
  rw [← NormingCoordinate.decode_smul c t, coordinateHomogeneousLift_decode,
    normingCoordinatePermutation_smul, NormingCoordinate.decode_smul,
    coordinateHomogeneousLift_decode]

theorem normingProfile_coordinateHomogeneousLift (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (a : Algebra 2) :
    normingProfile 2 (coordinateHomogeneousLift h hh a) = h '' normingProfile 2 a := by
  obtain ⟨t, rfl⟩ := NormingCoordinate.decode_surjective a
  rw [coordinateHomogeneousLift_decode, NormingCoordinate.normingProfile_decode,
    normingCoordinatePermutation_profile, NormingCoordinate.normingProfile_decode]

theorem coordinateHomogeneousLift_isFilterLifting (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h) :
    NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting (coordinateFilterMap 2 h)
      (coordinateHomogeneousLift h hh) := by
  apply (NormedSpace.MaximalBirkhoffJamesFilter.isFilterLifting_iff_image_elementNormingSet
    (coordinateFilterMap 2 h) (coordinateHomogeneousLift h hh)).mpr
  intro a
  rw [← image_normingProfile 2 a,
    ← image_normingProfile 2 (coordinateHomogeneousLift h hh a),
    normingProfile_coordinateHomogeneousLift, Set.image_image, Set.image_image]
  apply congrArg (fun f : RayPair 2 →
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) => f '' normingProfile 2 a)
  funext p
  exact (coordinateFilterMap_apply 2 h p).symm

/-- A concrete lift of the same prescribed actual raw-meet equivalence. -/
def homogeneousFilterLift
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) : Algebra 2 ≃ Algebra 2 :=
  coordinateHomogeneousLift (filterCoordinateMap 2 h)
    (isClosureEquiv_coordinateMeetClosure_filterCoordinateMap h hh)

theorem homogeneousFilterLift_properties
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) :
    (∀ c : ℂ, ∀ a, homogeneousFilterLift h hh (c • a) = c • homogeneousFilterLift h hh a) ∧
    (∀ a, ‖homogeneousFilterLift h hh a‖ = ‖a‖) ∧
    NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h (homogeneousFilterLift h hh) := by
  refine ⟨coordinateHomogeneousLift_smul _ _, norm_coordinateHomogeneousLift _ _, ?_⟩
  simpa only [coordinateFilterMap_filterCoordinateMap, homogeneousFilterLift] using
    coordinateHomogeneousLift_isFilterLifting (filterCoordinateMap 2 h)
      (isClosureEquiv_coordinateMeetClosure_filterCoordinateMap h hh)

theorem exists_homogeneous_norm_preserving_filterLift_of_meetEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) :
    ∃ T : Algebra 2 ≃ Algebra 2,
      (∀ c : ℂ, ∀ a, T (c • a) = c • T a) ∧ (∀ a, ‖T a‖ = ‖a‖) ∧
        NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h T :=
  ⟨homogeneousFilterLift h hh, homogeneousFilterLift_properties h hh⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
