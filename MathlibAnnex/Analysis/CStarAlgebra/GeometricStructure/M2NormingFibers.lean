/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2PiecewiseFilterLift
import MathlibAnnex.Analysis.InnerProductSpace.OperatorCongr

/-!
# Unique coordinates on the actual M₂ norming fibers

Chosen unitary frames identify every singleton norming fiber with the same
strict diagonal parameter set. Unitary-graph fibers consist of precisely the
nonzero complex scalar multiples of a chosen unitary. The choices are made
once in these definitions and are reused by the inverse constructions.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def unitaryRayPair (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) : RayPair 2 ≃ RayPair 2 :=
  Equiv.prodCongr (Projectivization.ofLinearIsometryEquiv U)
    (Projectivization.ofLinearIsometryEquiv V)

theorem mem_normingProfile_operatorCongr
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (a : Algebra 2) (p : RayPair 2) :
    unitaryRayPair U V p ∈ normingProfile 2 (U.operatorCongr V a) ↔
      p ∈ normingProfile 2 a := by
  change U.operatorCongr V a ∈ (coefficientFilter 2
    (Projectivization.ofLinearIsometryEquiv U p.1,
      Projectivization.ofLinearIsometryEquiv V p.2) : Set (Algebra 2)) ↔ _
  rw [ofLinearIsometryEquiv_unitRepresentative,
    ofLinearIsometryEquiv_unitRepresentative,
    coefficientFilter_mk_of_norm_eq_one 2 _ _
      (by simp) (by simp)]
  change ‖inner ℂ (V p.2.unitRepresentative)
    (U.operatorCongr V a (U p.1.unitRepresentative))‖ = ‖U.operatorCongr V a‖ ↔ _
  simp only [LinearIsometryEquiv.operatorCongr_apply, U.symm_apply_apply,
    V.inner_map_map, LinearIsometryEquiv.norm_map, mem_normingProfile]

theorem normingProfile_operatorCongr
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (a : Algebra 2) :
    normingProfile 2 (U.operatorCongr V a) = unitaryRayPair U V '' normingProfile 2 a := by
  ext q
  obtain ⟨p, rfl⟩ := (unitaryRayPair U V).surjective q
  rw [mem_normingProfile_operatorCongr]
  constructor
  · exact Set.mem_image_of_mem _
  · rintro ⟨r, hr, hrp⟩
    exact (unitaryRayPair U V).injective hrp ▸ hr

theorem exists_unitaryFrame (p : ℙ ℂ (Hilbert 2)) :
    ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2, U (standardVector 0) = p.unitRepresentative := by
  let v : Fin 1 → Hilbert 2 := fun _ => standardVector 0
  let w : Fin 1 → Hilbert 2 := fun _ => p.unitRepresentative
  have hgram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j) := by
    intro i j
    change inner ℂ (standardVector 0) (standardVector 0) =
      inner ℂ p.unitRepresentative p.unitRepresentative
    rw [inner_self_eq_one_of_norm_eq_one (norm_standardVector 0),
      inner_self_eq_one_of_norm_eq_one p.norm_unitRepresentative]
  obtain ⟨U, hU⟩ := LinearMap.exists_ambient_unitary_of_gram_eq v w hgram
  exact ⟨U, hU 0⟩

def unitaryFrame (p : ℙ ℂ (Hilbert 2)) : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2 :=
  Classical.choose (exists_unitaryFrame p)

@[simp]
theorem unitaryFrame_standardVector_zero (p : ℙ ℂ (Hilbert 2)) :
    unitaryFrame p (standardVector 0) = p.unitRepresentative :=
  Classical.choose_spec (exists_unitaryFrame p)

def frameCoordinates (p : RayPair 2) : Algebra 2 ≃ₗᵢ[ℂ] Algebra 2 :=
  (unitaryFrame p.1).operatorCongr (unitaryFrame p.2)

def frameRayPair (p : RayPair 2) : RayPair 2 ≃ RayPair 2 :=
  unitaryRayPair (unitaryFrame p.1) (unitaryFrame p.2)

theorem standardVector_expansion (x : Hilbert 2) :
    x = x 0 • standardVector 0 + x 1 • standardVector 1 := by
  ext i
  fin_cases i <;> simp

theorem inner_unitaryFrame_standardVector (p : ℙ ℂ (Hilbert 2))
    (i : Fin 2) (x : Hilbert 2) :
    inner ℂ (unitaryFrame p (standardVector i)) x = (unitaryFrame p).symm x i := by
  calc
    _ = inner ℂ (unitaryFrame p (standardVector i))
        (unitaryFrame p ((unitaryFrame p).symm x)) := by
      rw [(unitaryFrame p).apply_symm_apply]
    _ = inner ℂ (standardVector i) ((unitaryFrame p).symm x) :=
      (unitaryFrame p).inner_map_map _ _
    _ = _ := inner_standardVector i _

/-- The strict diagonal parameters are exactly the manuscript's two
rank-one coefficients in the fixed source and target orthonormal frames. -/
theorem frameCoordinates_diagonal_rankOne (p : RayPair 2) (d : Fin 2 → ℂ) :
    frameCoordinates p (diagonalOperator d) =
      d 0 • InnerProductSpace.rankOne ℂ
        (unitaryFrame p.2 (standardVector 0)) (unitaryFrame p.1 (standardVector 0)) +
      d 1 • InnerProductSpace.rankOne ℂ
        (unitaryFrame p.2 (standardVector 1)) (unitaryFrame p.1 (standardVector 1)) := by
  apply ContinuousLinearMap.ext
  intro x
  change unitaryFrame p.2 (diagonalOperator d ((unitaryFrame p.1).symm x)) = _
  rw [standardVector_expansion ((unitaryFrame p.1).symm x)]
  simp [-unitaryFrame_standardVector_zero, InnerProductSpace.rankOne_apply, inner_unitaryFrame_standardVector,
    map_add, map_smul, smul_smul, mul_comm]

@[simp]
theorem frameRayPair_axisPointZero (p : RayPair 2) : frameRayPair p axisPointZero = p := by
  apply Prod.ext <;>
    simp [frameRayPair, unitaryRayPair, axisPointZero, standardRay,
      Projectivization.ofLinearIsometryEquiv, Projectivization.map_mk]

theorem normingProfile_frameCoordinates (p : RayPair 2) (a : Algebra 2) :
    normingProfile 2 (frameCoordinates p a) = frameRayPair p '' normingProfile 2 a :=
  normingProfile_operatorCongr _ _ a

theorem normingProfile_eq_singleton_iff_frame_diagonal (p : RayPair 2) (a : Algebra 2) :
    normingProfile 2 a = {p} ↔
      ∃ d : Fin 2 → ℂ, ‖d 1‖ < ‖d 0‖ ∧ a = frameCoordinates p (diagonalOperator d) := by
  constructor
  · intro ha
    let b := (frameCoordinates p).symm a
    have hb : normingProfile 2 b = {axisPointZero} := by
      apply (Set.image_eq_image (frameRayPair p).injective).mp
      rw [← normingProfile_frameCoordinates, LinearIsometryEquiv.apply_symm_apply,
        ha, Set.image_singleton, frameRayPair_axisPointZero]
    have hbmem : b ∈ (axisFilterZero : Set (Algebra 2)) := by
      change axisPointZero ∈ normingProfile 2 b
      rw [hb]
      exact Set.mem_singleton _
    obtain ⟨d, hbd, hd⟩ := (mem_axisFilterZero_iff_diagonal b).mp hbmem
    have hne : ‖d 1‖ ≠ ‖d 0‖ := by
      intro he
      have hb1 : b ∈ (axisFilterOne : Set (Algebra 2)) :=
        (mem_axisFilterOne_iff_diagonal b).mpr ⟨d, hbd, he.ge⟩
      change axisPointOne ∈ normingProfile 2 b at hb1
      rw [hb, Set.mem_singleton_iff] at hb1
      exact standardRay_zero_ne_one (congrArg Prod.fst hb1).symm
    refine ⟨d, lt_of_le_of_ne hd hne, ?_⟩
    have he := congrArg (frameCoordinates p) hbd
    simpa only [b, LinearIsometryEquiv.apply_symm_apply] using he
  · rintro ⟨d, hd, rfl⟩
    rw [normingProfile_frameCoordinates, normingProfile_diagonal_eq_axisZero d hd,
      Set.image_singleton, frameRayPair_axisPointZero]

def SingletonParameter := {d : Fin 2 → ℂ // ‖d 1‖ < ‖d 0‖}

def singletonFiberMap (p : RayPair 2) (d : SingletonParameter) : Algebra 2 :=
  frameCoordinates p (diagonalOperator d.val)

theorem normingProfile_singletonFiberMap (p : RayPair 2) (d : SingletonParameter) :
    normingProfile 2 (singletonFiberMap p d) = {p} :=
  (normingProfile_eq_singleton_iff_frame_diagonal p _).mpr ⟨d.val, d.property, rfl⟩

theorem singletonFiberMap_injective (p : RayPair 2) : Function.Injective (singletonFiberMap p) := by
  intro d e h
  apply Subtype.ext
  have hdiag := (frameCoordinates p).injective h
  have he := congrArg diagonalEntries hdiag
  simpa only [diagonalEntries_diagonalOperator] using he

def singletonFiberEquiv (p : RayPair 2) :
    SingletonParameter ≃ {a : Algebra 2 // normingProfile 2 a = {p}} :=
  Equiv.ofBijective
    (fun d => ⟨singletonFiberMap p d, normingProfile_singletonFiberMap p d⟩)
    ⟨fun d e h => singletonFiberMap_injective p (congrArg Subtype.val h), by
      rintro ⟨a, ha⟩
      obtain ⟨d, hd, had⟩ := (normingProfile_eq_singleton_iff_frame_diagonal p a).mp ha
      exact ⟨⟨d, hd⟩, Subtype.ext had.symm⟩⟩

@[simp]
theorem norm_singletonFiberMap (p : RayPair 2) (d : SingletonParameter) :
    ‖singletonFiberMap p d‖ = ‖d.val 0‖ := by
  rw [singletonFiberMap, LinearIsometryEquiv.norm_map, norm_diagonalOperator_two,
    max_eq_left d.property.le]

theorem singletonFiberMap_ne_zero (p : RayPair 2) (d : SingletonParameter) :
    singletonFiberMap p d ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_singletonFiberMap]
  exact ne_of_gt (lt_of_le_of_lt (norm_nonneg (d.val 1)) d.property)

def singletonParameterSmul (c : ℂ) (hc : c ≠ 0) (d : SingletonParameter) : SingletonParameter :=
  ⟨c • d.val, by
    simp only [Pi.smul_apply, norm_smul]
    exact mul_lt_mul_of_pos_left d.property (norm_pos_iff.mpr hc)⟩

theorem singletonFiberMap_smul (p : RayPair 2) (c : ℂ) (hc : c ≠ 0)
    (d : SingletonParameter) :
    singletonFiberMap p (singletonParameterSmul c hc d) = c • singletonFiberMap p d := by
  change frameCoordinates p (diagonalLinearIsometry 2 (c • d.val)) =
    c • frameCoordinates p (diagonalLinearIsometry 2 d.val)
  rw [map_smul, map_smul]

theorem normingProfile_eq_univ_iff (a : Algebra 2) : normingProfile 2 a = Set.univ ↔ a = 0 := by
  constructor
  · intro htop
    by_contra ha
    obtain ⟨p, hp⟩ := normingProfile_nonempty_of_ne_zero 2 a ha
    let q : RayPair 2 := (p.1, orthogonalRay p.2)
    have hq : q ∈ normingProfile 2 a := by rw [htop]; trivial
    have he : q = p := fst_injective_on_normingProfile 2 a ha hq hp rfl
    exact orthogonalRay_ne_self p.2 (congrArg Prod.snd he)
  · rintro rfl
    exact normingProfile_zero 2

theorem normingProfile_eq_unitaryGraph_iff (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2)
    (a : Algebra 2) :
    normingProfile 2 a = unitaryGraph U ↔
      ∃ c : ℂ, c ≠ 0 ∧ a = c • U.toContinuousLinearMap := by
  constructor
  · intro hN
    have ha : a ≠ 0 := by
      intro hz
      rw [hz, normingProfile_zero] at hN
      exact unitaryGraph_ne_univ U hN.symm
    let p : RayPair 2 := (standardRay 0, Projectivization.ofLinearIsometryEquiv U (standardRay 0))
    let q : RayPair 2 := (standardRay 1, Projectivization.ofLinearIsometryEquiv U (standardRay 1))
    have hp : p ∈ normingProfile 2 a := by rw [hN]; rfl
    have hq : q ∈ normingProfile 2 a := by rw [hN]; rfl
    have hpq : p ≠ q := fun h => standardRay_zero_ne_one (congrArg Prod.fst h)
    obtain ⟨V, haV⟩ := exists_positive_smul_unitary_of_two_norming a ha p q hp hq hpq
    have han : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
    have hNV : normingProfile 2 a = unitaryGraph V := by
      rw [haV, normingProfile_smul 2 _ _ han, normingProfile_unitary]
    obtain ⟨c, hc, hVU⟩ := exists_ne_zero_smul_of_unitaryGraph_eq V U (hNV.symm.trans hN)
    refine ⟨(‖a‖ : ℂ) * c, mul_ne_zero han hc, ?_⟩
    conv_lhs => rw [haV, hVU, smul_smul]
  · rintro ⟨c, hc, rfl⟩
    rw [normingProfile_smul 2 _ c hc, normingProfile_unitary]

def UnitaryGraphIndex := Set.range (fun U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2 => unitaryGraph U)

def graphRepresentative (G : UnitaryGraphIndex) : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2 :=
  Classical.choose G.property

@[simp]
theorem unitaryGraph_graphRepresentative (G : UnitaryGraphIndex) :
    unitaryGraph (graphRepresentative G) = G.val := Classical.choose_spec G.property

def NonzeroScalar := {c : ℂ // c ≠ 0}

def graphFiberMap (G : UnitaryGraphIndex) (c : NonzeroScalar) : Algebra 2 :=
  c.val • (graphRepresentative G).toContinuousLinearMap

theorem normingProfile_graphFiberMap (G : UnitaryGraphIndex) (c : NonzeroScalar) :
    normingProfile 2 (graphFiberMap G c) = G.val := by
  rw [graphFiberMap, normingProfile_smul 2 _ _ c.property,
    normingProfile_unitary, unitaryGraph_graphRepresentative]

theorem graphFiberMap_injective (G : UnitaryGraphIndex) : Function.Injective (graphFiberMap G) := by
  intro c d h
  apply Subtype.ext
  apply smul_left_injective ℂ
    (norm_ne_zero_iff.mp (show ‖(graphRepresentative G).toContinuousLinearMap‖ ≠ 0 by
      erw [(graphRepresentative G).norm_toContinuousLinearMap]
      exact one_ne_zero))
  exact h

def graphFiberEquiv (G : UnitaryGraphIndex) :
    NonzeroScalar ≃ {a : Algebra 2 // normingProfile 2 a = G.val} :=
  Equiv.ofBijective (fun c => ⟨graphFiberMap G c, normingProfile_graphFiberMap G c⟩)
    ⟨fun c d h => graphFiberMap_injective G (congrArg Subtype.val h), by
      rintro ⟨a, ha⟩
      obtain ⟨c, hc, hac⟩ :=
        (normingProfile_eq_unitaryGraph_iff (graphRepresentative G) a).mp
          (by simpa only [unitaryGraph_graphRepresentative] using ha)
      exact ⟨⟨c, hc⟩, Subtype.ext hac.symm⟩⟩

@[simp]
theorem norm_graphFiberMap (G : UnitaryGraphIndex) (c : NonzeroScalar) :
    ‖graphFiberMap G c‖ = ‖c.val‖ := by
  erw [graphFiberMap, norm_smul, (graphRepresentative G).norm_toContinuousLinearMap, mul_one]

theorem graphFiberMap_ne_zero (G : UnitaryGraphIndex) (c : NonzeroScalar) :
    graphFiberMap G c ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_graphFiberMap]
  exact norm_ne_zero_iff.mpr c.property

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
