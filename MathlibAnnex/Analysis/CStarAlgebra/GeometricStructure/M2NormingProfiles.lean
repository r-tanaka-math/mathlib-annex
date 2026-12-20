/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CommonNorming
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochSphere
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Norming profiles on the actual two-dimensional operator algebra

The proof of the profile trichotomy does not postulate a singular-value
decomposition. Compactness supplies one norming vector. If two distinct
source rays norm the same nonzero operator, its normalized contraction has
adjoint product equal to the identity on a basis, and is therefore unitary.

The profiles are those of the actual coefficient maximal filters defined
in `FiniteOperatorCoordinates`. Whole-maximal-filter exhaustion is a
separate issue and is not silently assumed here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators LinearAlgebra.Projectivization
open scoped Classical

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

theorem coefficientFilter_mk_of_norm_eq_one (n : ℕ) [NeZero n]
    (x y : Hilbert n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    coefficientFilter n
      (Projectivization.mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)),
       Projectivization.mk ℂ y (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))) =
      coefficientMaximalBirkhoffJamesFilter (identityRepresentation n)
        (identity_isIrreducible n) x y hx hy := by
  exact congrArg Subtype.val
    (coefficientFilterProjectivizationEquiv_mk_of_norm_eq_one
      (identityRepresentation n) (identity_isIrreducible n) x y hx hy)

/-- Finite operator norms are attained on the actual Euclidean unit sphere. -/
theorem exists_unit_norming_vector (n : ℕ) [NeZero n] (a : Algebra n) :
    ∃ x : Hilbert n, ‖x‖ = 1 ∧ ‖a x‖ = ‖a‖ := by
  classical
  have hs : (Metric.sphere (0 : Hilbert n) 1).Nonempty := by
    refine ⟨EuclideanSpace.basisFun (Fin n) ℂ 0, ?_⟩
    simp
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : Hilbert n) 1).exists_isMaxOn
    hs a.continuous.norm.continuousOn
  have hxn : ‖x‖ = 1 := by simpa using hx
  refine ⟨x, hxn, le_antisymm ?_ ?_⟩
  · simpa only [hxn, mul_one] using a.le_opNorm x
  · apply a.opNorm_le_bound (norm_nonneg (a x))
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · have hyunit : (‖y‖⁻¹ : ℂ) • y ∈ Metric.sphere (0 : Hilbert n) 1 := by
        simpa using norm_smul_inv_norm (𝕜 := ℂ) hy
      have hmaxy := hmax hyunit
      have hdiv : ‖a y‖ / ‖y‖ ≤ ‖a x‖ := by
        simpa [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_norm, div_eq_mul_inv, mul_comm] using hmaxy
      exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mp hdiv

theorem normingProfile_nonempty_of_ne_zero (n : ℕ) [NeZero n]
    (a : Algebra n) (ha : a ≠ 0) : (normingProfile n a).Nonempty := by
  obtain ⟨x, hx, hax⟩ := exists_unit_norming_vector n a
  have han : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hax0 : a x ≠ 0 := norm_ne_zero_iff.mp (by rw [hax]; exact han)
  let y : Hilbert n := (‖a‖⁻¹ : ℂ) • a x
  have hy : ‖y‖ = 1 := by
    simpa [y, hax] using norm_smul_inv_norm (𝕜 := ℂ) hax0
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  refine ⟨(Projectivization.mk ℂ x hx0, Projectivization.mk ℂ y hy0), ?_⟩
  change a ∈ (coefficientFilter n _ : Set (Algebra n))
  rw [coefficientFilter_mk_of_norm_eq_one n x y hx hy]
  change ‖inner ℂ y (a x)‖ = ‖a‖
  have hanC : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast han
  have hxy : a x = (‖a‖ : ℂ) • y := by
    simp [y, smul_smul, hanC]
  rw [hxy, inner_smul_right, inner_self_eq_one_of_norm_eq_one hy, mul_one]
  simp

/-- A coefficient norming equality forces vector norm attainment. -/
theorem norm_apply_eq_of_mem_normingProfile (n : ℕ) [NeZero n]
    (a : Algebra n) (p : RayPair n) (hp : p ∈ normingProfile n a) :
    ‖a p.1.unitRepresentative‖ = ‖a‖ := by
  apply le_antisymm
  · simpa using a.le_opNorm p.1.unitRepresentative
  · calc
      ‖a‖ = ‖inner ℂ p.2.unitRepresentative (a p.1.unitRepresentative)‖ := hp.symm
      _ ≤ ‖p.2.unitRepresentative‖ * ‖a p.1.unitRepresentative‖ := norm_inner_le_norm _ _
      _ = ‖a p.1.unitRepresentative‖ := by simp

/-- A nonzero operator has at most one norming output ray for each input ray. -/
theorem fst_injective_on_normingProfile (n : ℕ) [NeZero n]
    (a : Algebra n) (ha : a ≠ 0) :
    Set.InjOn Prod.fst (normingProfile n a) := by
  intro p hp q hq hpq
  have hnorm := (exists_ne_zero_and_norm_matrixCoefficient_eq_norm_pair_iff
    (identityRepresentation n) (identity_isIrreducible n)
    p.1.unitRepresentative p.2.unitRepresentative q.1.unitRepresentative q.2.unitRepresentative
    p.1.norm_unitRepresentative p.2.norm_unitRepresentative
    q.1.norm_unitRepresentative q.2.norm_unitRepresentative).mp ⟨a, ha, hp, hq⟩
  have ht : Projectivization.transitionProbability p.2 q.2 = 1 := by
    rw [Projectivization.transitionProbability_unitRepresentative, ← hnorm, hpq]
    simp [inner_self_eq_norm_sq_to_K]
  exact Prod.ext hpq ((Projectivization.transitionProbability_eq_one_iff _ _).mp ht)

/-- The unitary graph is a set of actual coefficient-filter coordinates. -/
def unitaryGraph {n : ℕ} (U : Hilbert n ≃ₗᵢ[ℂ] Hilbert n) : Set (RayPair n) :=
  {p | Projectivization.ofLinearIsometryEquiv U p.1 = p.2}

theorem normingProfile_unitary (n : ℕ) [NeZero n]
    (U : Hilbert n ≃ₗᵢ[ℂ] Hilbert n) :
    normingProfile n U.toContinuousLinearMap = unitaryGraph U := by
  ext p
  have hmap : Projectivization.ofLinearIsometryEquiv U p.1 =
      Projectivization.mk ℂ (U p.1.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.1.unitRepresentative_ne_zero) := by
    have hh := congrArg (Projectivization.ofLinearIsometryEquiv U) p.1.mk_unitRepresentative
    simp only [Projectivization.ofLinearIsometryEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hh
    exact hh.symm
  have htp : Projectivization.transitionProbability p.2
      (Projectivization.ofLinearIsometryEquiv U p.1) =
      ‖inner ℂ p.2.unitRepresentative (U p.1.unitRepresentative)‖ ^ 2 := by
    calc
      _ = Projectivization.transitionProbability
          (Projectivization.mk ℂ p.2.unitRepresentative p.2.unitRepresentative_ne_zero)
          (Projectivization.mk ℂ (U p.1.unitRepresentative)
            (by simpa only [map_zero] using U.injective.ne p.1.unitRepresentative_ne_zero)) := by
        rw [p.2.mk_unitRepresentative, ← hmap]
      _ = _ := Projectivization.transitionProbability_mk_of_norm_eq_one
        _ _ p.2.norm_unitRepresentative (by simp)
  have hUn : ‖U.toContinuousLinearMap‖ = 1 := U.norm_toContinuousLinearMap
  rw [mem_normingProfile, hUn]
  change ‖inner ℂ p.2.unitRepresentative (U p.1.unitRepresentative)‖ = 1 ↔
    Projectivization.ofLinearIsometryEquiv U p.1 = p.2
  constructor
  · intro hn
    apply Eq.symm
    apply (Projectivization.transitionProbability_eq_one_iff _ _).mp
    rw [htp, hn]
    norm_num
  · intro hp
    have hh := (Projectivization.transitionProbability_eq_one_iff _ _).mpr hp.symm
    rw [htp] at hh
    nlinarith [norm_nonneg (inner ℂ p.2.unitRepresentative (U p.1.unitRepresentative))]

/-- Two distinct norming coordinate points force a nonzero two-dimensional
operator to be a positive scalar multiple of an actual unitary. -/
theorem exists_positive_smul_unitary_of_two_norming
    (a : Algebra 2) (ha : a ≠ 0) (p q : RayPair 2)
    (hp : p ∈ normingProfile 2 a) (hq : q ∈ normingProfile 2 a) (hpq : p ≠ q) :
    ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      a = (‖a‖ : ℂ) • U.toContinuousLinearMap := by
  classical
  have hpq₁ : p.1 ≠ q.1 := fun h => hpq (fst_injective_on_normingProfile 2 a ha hp hq h)
  have hli : LinearIndependent ℂ ![p.1.unitRepresentative, q.1.unitRepresentative] := by
    rw [LinearIndependent.pair_iff' p.1.unitRepresentative_ne_zero]
    intro c hc
    apply hpq₁
    apply Eq.symm
    rw [← q.1.mk_unitRepresentative, ← p.1.mk_unitRepresentative]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, hc⟩
  have hspan : Submodule.span ℂ
      (Set.range ![p.1.unitRepresentative, q.1.unitRepresentative]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [Hilbert])
  have han : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  let R : Algebra 2 := (‖a‖⁻¹ : ℂ) • a
  have hRn : ‖R‖ = 1 := by
    simp [R, norm_smul, Complex.norm_real, Real.norm_eq_abs, han]
  have hRnorm (r : RayPair 2) (hr : r ∈ normingProfile 2 a) :
      ‖R r.1.unitRepresentative‖ = ‖r.1.unitRepresentative‖ := by
    simp [R, ContinuousLinearMap.smul_apply, norm_smul,
      norm_apply_eq_of_mem_normingProfile 2 a r hr, Complex.norm_real,
      Real.norm_eq_abs, han]
  let D : Algebra 2 := R.adjoint.comp R - ContinuousLinearMap.id ℂ (Hilbert 2)
  have hker : Submodule.span ℂ
      (Set.range ![p.1.unitRepresentative, q.1.unitRepresentative]) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change R.adjoint (R p.1.unitRepresentative) - p.1.unitRepresentative = 0
      rw [R.adjoint_apply_apply_eq_of_norm_le_one_of_norm_map_eq hRn.le _ (hRnorm p hp),
        sub_self]
    · change R.adjoint (R q.1.unitRepresentative) - q.1.unitRepresentative = 0
      rw [R.adjoint_apply_apply_eq_of_norm_le_one_of_norm_map_eq hRn.le _ (hRnorm q hq),
        sub_self]
  have hfix (x : Hilbert 2) : R.adjoint (R x) = x := by
    have hx : x ∈ D.ker := hker (by rw [hspan]; exact Submodule.mem_top)
    change R.adjoint (R x) - x = 0 at hx
    exact sub_eq_zero.mp hx
  let V : Hilbert 2 →ₗᵢ[ℂ] Hilbert 2 :=
    { R.toLinearMap with
      norm_map' := by
        intro x
        have hi : inner ℂ (R x) (R x) = inner ℂ x x := by
          rw [← R.adjoint_inner_right x (R x), hfix]
        have hn := congrArg Complex.re hi
        simp only [inner_self_eq_norm_sq_to_K,
          show ∀ r : ℝ, (RCLike.ofReal r : ℂ) = Complex.ofReal r from fun _ => rfl,
          ← Complex.ofReal_pow, Complex.ofReal_re] at hn
        change ‖R x‖ = ‖x‖
        nlinarith [norm_nonneg (R x), norm_nonneg x] }
  let U := V.toLinearIsometryEquiv rfl
  refine ⟨U, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change a x = (‖a‖ : ℂ) • R x
  have hanC : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast han
  simp [R, ContinuousLinearMap.smul_apply, smul_smul, hanC]

/-- The complete three-form classification on the actual coefficient family. -/
theorem normingProfile_trichotomy (a : Algebra 2) :
    normingProfile 2 a = Set.univ ∨
      (∃ p : RayPair 2, normingProfile 2 a = {p}) ∨
      ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2, normingProfile 2 a = unitaryGraph U := by
  classical
  by_cases ha : a = 0
  · exact Or.inl (by simpa only [ha] using normingProfile_zero 2)
  · right
    obtain ⟨p, hp⟩ := normingProfile_nonempty_of_ne_zero 2 a ha
    by_cases hs : ∀ q ∈ normingProfile 2 a, q = p
    · left
      refine ⟨p, Set.ext fun q => ?_⟩
      simp only [Set.mem_singleton_iff]
      exact ⟨hs q, fun h => by simpa only [h] using hp⟩
    · push_neg at hs
      obtain ⟨q, hq, hqp⟩ := hs
      obtain ⟨U, hU⟩ := exists_positive_smul_unitary_of_two_norming a ha p q hp hq hqp.symm
      right
      refine ⟨U, ?_⟩
      rw [hU, normingProfile_smul]
      · exact normingProfile_unitary 2 U
      · exact_mod_cast norm_ne_zero_iff.mpr ha

/-- All three displayed kinds are realized by actual operators. -/
theorem normingProfile_range :
    Set.range (normingProfile 2) =
      {Set.univ} ∪ Set.range (fun p : RayPair 2 => ({p} : Set (RayPair 2))) ∪
        Set.range (fun U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2 => unitaryGraph U) := by
  ext C
  constructor
  · rintro ⟨a, rfl⟩
    rcases normingProfile_trichotomy a with h | h | h
    · exact Or.inl (Or.inl h)
    · obtain ⟨p, hp⟩ := h
      exact Or.inl (Or.inr ⟨p, hp.symm⟩)
    · obtain ⟨U, hU⟩ := h
      exact Or.inr ⟨U, hU.symm⟩
  · rintro ((h | ⟨p, rfl⟩) | ⟨U, rfl⟩)
    · rw [Set.mem_singleton_iff] at h
      subst C
      exact ⟨0, normingProfile_zero 2⟩
    · exact ⟨rankOneWitness 2 p, normingProfile_rankOneWitness 2 p⟩
    · exact ⟨U.toContinuousLinearMap, normingProfile_unitary 2 U⟩

/-- The orthogonal CP1 ray is an existing unique geometric object. -/
def orthogonalRay (p : ℙ ℂ (Hilbert 2)) : ℙ ℂ (Hilbert 2) :=
  Classical.choose (Projectivization.existsUnique_transitionProbability_zero_complexPlane2 p)

theorem transitionProbability_orthogonalRay (p : ℙ ℂ (Hilbert 2)) :
    Projectivization.transitionProbability p (orthogonalRay p) = 0 :=
  (Classical.choose_spec
    (Projectivization.existsUnique_transitionProbability_zero_complexPlane2 p)).1

theorem orthogonalRay_unique (p q : ℙ ℂ (Hilbert 2))
    (h : Projectivization.transitionProbability p q = 0) : q = orthogonalRay p :=
  (Classical.choose_spec
    (Projectivization.existsUnique_transitionProbability_zero_complexPlane2 p)).2 q h

theorem orthogonalRay_involutive : Function.Involutive orthogonalRay := by
  intro p
  apply Eq.symm
  apply orthogonalRay_unique
  rw [Projectivization.transitionProbability_comm, transitionProbability_orthogonalRay]

theorem orthogonalRay_ne_self (p : ℙ ℂ (Hilbert 2)) : orthogonalRay p ≠ p := by
  intro h
  have hz := transitionProbability_orthogonalRay p
  rw [h, Projectivization.transitionProbability_self] at hz
  exact one_ne_zero hz

def orthogonalRayEquiv : ℙ ℂ (Hilbert 2) ≃ ℙ ℂ (Hilbert 2) :=
  Function.Involutive.toPerm orthogonalRay orthogonalRay_involutive

def simultaneousOrthogonal : RayPair 2 ≃ RayPair 2 :=
  Equiv.prodCongr orthogonalRayEquiv orthogonalRayEquiv

@[simp]
theorem simultaneousOrthogonal_apply (p : RayPair 2) :
    simultaneousOrthogonal p = (orthogonalRay p.1, orthogonalRay p.2) := rfl

theorem simultaneousOrthogonal_involutive : Function.Involutive simultaneousOrthogonal := by
  intro p
  exact Prod.ext (orthogonalRay_involutive p.1) (orthogonalRay_involutive p.2)

theorem simultaneousOrthogonal_ne_self (p : RayPair 2) : simultaneousOrthogonal p ≠ p := by
  intro h
  exact orthogonalRay_ne_self p.1 (congrArg Prod.fst h)

theorem orthogonalRay_unitary (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (p : ℙ ℂ (Hilbert 2)) :
    orthogonalRay (Projectivization.ofLinearIsometryEquiv U p) =
      Projectivization.ofLinearIsometryEquiv U (orthogonalRay p) := by
  apply Eq.symm
  apply orthogonalRay_unique
  rw [Projectivization.transitionProbability_ofLinearIsometryEquiv,
    transitionProbability_orthogonalRay]

theorem mem_unitaryGraph_simultaneousOrthogonal
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (p : RayPair 2) :
    simultaneousOrthogonal p ∈ unitaryGraph U ↔ p ∈ unitaryGraph U := by
  change Projectivization.ofLinearIsometryEquiv U (orthogonalRay p.1) =
      orthogonalRay p.2 ↔ Projectivization.ofLinearIsometryEquiv U p.1 = p.2
  rw [← orthogonalRay_unitary]
  exact orthogonalRay_involutive.injective.eq_iff

/-- The carrier of actual two-point orbits, rather than arbitrary point labels. -/
abbrev OrthogonalPairOrbit := Set.range (fun p : RayPair 2 => ({p, simultaneousOrthogonal p} : Set (RayPair 2)))

def orthogonalPairOrbit (p : RayPair 2) : OrthogonalPairOrbit :=
  ⟨{p, simultaneousOrthogonal p}, p, rfl⟩

theorem orthogonalPairOrbit_simultaneousOrthogonal (p : RayPair 2) :
    orthogonalPairOrbit (simultaneousOrthogonal p) = orthogonalPairOrbit p := by
  apply Subtype.ext
  change {simultaneousOrthogonal p, simultaneousOrthogonal (simultaneousOrthogonal p)} =
    {p, simultaneousOrthogonal p}
  rw [simultaneousOrthogonal_involutive]
  exact Set.pair_comm _ _

theorem orthogonalPairOrbit_eq_iff (p q : RayPair 2) :
    orthogonalPairOrbit p = orthogonalPairOrbit q ↔ p = q ∨ p = simultaneousOrthogonal q := by
  constructor
  · intro h
    have hp : p ∈ (orthogonalPairOrbit p).val := Set.mem_insert p _
    rw [congrArg Subtype.val h] at hp
    exact hp
  · rintro (rfl | rfl)
    · rfl
    · exact orthogonalPairOrbit_simultaneousOrthogonal q

/-- Independent swaps in an arbitrary chosen collection of entire orbits. -/
def independentOrbitSwap (S : Set OrthogonalPairOrbit) : RayPair 2 ≃ RayPair 2 :=
  Function.Involutive.toPerm (fun p => if orthogonalPairOrbit p ∈ S then simultaneousOrthogonal p else p)
    (by
      intro p
      by_cases hp : orthogonalPairOrbit p ∈ S
      · simp [hp, -simultaneousOrthogonal_apply, orthogonalPairOrbit_simultaneousOrthogonal,
          simultaneousOrthogonal_involutive p]
      · simp [hp])

theorem independentOrbitSwap_involutive (S : Set OrthogonalPairOrbit) :
    Function.Involutive (independentOrbitSwap S) := by
  intro p
  by_cases hp : orthogonalPairOrbit p ∈ S
  · simp [independentOrbitSwap, Function.Involutive.toPerm, Equiv.coe_fn_mk, hp,
      -simultaneousOrthogonal_apply,
      orthogonalPairOrbit_simultaneousOrthogonal, simultaneousOrthogonal_involutive p]
  · simp [independentOrbitSwap, hp]

theorem independentOrbitSwap_mem_unitaryGraph (S : Set OrthogonalPairOrbit)
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (p : RayPair 2) :
    independentOrbitSwap S p ∈ unitaryGraph U ↔ p ∈ unitaryGraph U := by
  by_cases hp : orthogonalPairOrbit p ∈ S
  · simpa [independentOrbitSwap, hp] using mem_unitaryGraph_simultaneousOrthogonal U p
  · simp [independentOrbitSwap, hp]

theorem independentOrbitSwap_image_unitaryGraph (S : Set OrthogonalPairOrbit)
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    independentOrbitSwap S '' unitaryGraph U = unitaryGraph U := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (independentOrbitSwap_mem_unitaryGraph S U q).2 hq
  · intro hp
    refine ⟨independentOrbitSwap S p, ?_, independentOrbitSwap_involutive S p⟩
    exact (independentOrbitSwap_mem_unitaryGraph S U p).2 hp

@[simp]
theorem independentOrbitSwap_singleton_self (p : RayPair 2) :
    independentOrbitSwap {orthogonalPairOrbit p} p = simultaneousOrthogonal p := by
  simp [independentOrbitSwap]

theorem independentOrbitSwap_singleton_of_ne (p q : RayPair 2)
    (hqp : q ≠ p) (hqo : q ≠ simultaneousOrthogonal p) :
    independentOrbitSwap {orthogonalPairOrbit p} q = q := by
  simp [independentOrbitSwap, orthogonalPairOrbit_eq_iff, -simultaneousOrthogonal_apply, hqp, hqo]

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
