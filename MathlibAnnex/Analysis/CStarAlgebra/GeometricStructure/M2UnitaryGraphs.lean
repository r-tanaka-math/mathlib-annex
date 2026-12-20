/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NormingProfiles
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import MathlibAnnex.Analysis.InnerProductSpace.GramUnitary
import MathlibAnnex.LinearAlgebra.Projectivization.RealCollineation
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Intersections of actual two-dimensional unitary graphs

Agreement on two distinct, nonorthogonal rays forces two complex unitaries to
have the same projective action. The two rays span the whole two-dimensional
space; preservation of their nonzero inner product equates the two phases.
It follows that distinct unitary graphs which meet intersect in exactly a
point and its simultaneous orthogonal point. The existing algebraically
closed-field eigenvalue theorem supplies a common point for every two graphs.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

theorem ofLinearIsometryEquiv_unitRepresentative {n : ℕ}
    (U : Hilbert n ≃ₗᵢ[ℂ] Hilbert n) (p : ℙ ℂ (Hilbert n)) :
    Projectivization.ofLinearIsometryEquiv U p =
      Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero) := by
  have h := congrArg (Projectivization.ofLinearIsometryEquiv U) p.mk_unitRepresentative
  simpa only [Projectivization.ofLinearIsometryEquiv, Equiv.coe_fn_mk,
    Projectivization.map_mk] using! h.symm

theorem exists_ne_zero_smul_of_mem_unitaryGraphs {n : ℕ}
    (U V : Hilbert n ≃ₗᵢ[ℂ] Hilbert n) (p : RayPair n)
    (hpU : p ∈ unitaryGraph U) (hpV : p ∈ unitaryGraph V) :
    ∃ c : ℂ, c ≠ 0 ∧ U p.1.unitRepresentative = c • V p.1.unitRepresentative := by
  have hm : Projectivization.ofLinearIsometryEquiv U p.1 =
      Projectivization.ofLinearIsometryEquiv V p.1 := hpU.trans hpV.symm
  rw [ofLinearIsometryEquiv_unitRepresentative,
    ofLinearIsometryEquiv_unitRepresentative] at hm
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hm
  have hc0 : c ≠ 0 := by
    intro hz
    have hu0 := U.injective.ne p.1.unitRepresentative_ne_zero
    apply hu0
    simpa only [map_zero, hz, zero_smul] using hc.symm
  exact ⟨c, hc0, hc.symm⟩

theorem unitaryGraph_eq_of_smul {n : ℕ}
    (U V : Hilbert n ≃ₗᵢ[ℂ] Hilbert n)
    (c : ℂ) (h : ∀ x, U x = c • V x) : unitaryGraph U = unitaryGraph V := by
  have hm (p : ℙ ℂ (Hilbert n)) :
      Projectivization.ofLinearIsometryEquiv U p =
        Projectivization.ofLinearIsometryEquiv V p := by
    rw [ofLinearIsometryEquiv_unitRepresentative,
      ofLinearIsometryEquiv_unitRepresentative]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, (h _).symm⟩
  ext p
  change Projectivization.ofLinearIsometryEquiv U p.1 = p.2 ↔
    Projectivization.ofLinearIsometryEquiv V p.1 = p.2
  rw [hm]

/-- Equality of the whole unitary graphs determines the operator up to one
nonzero scalar. This is the full graph-fiber converse used in lifting. -/
theorem exists_ne_zero_smul_of_unitaryGraph_eq
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (h : unitaryGraph U = unitaryGraph V) :
    ∃ c : ℂ, c ≠ 0 ∧ U.toContinuousLinearMap = c • V.toContinuousLinearMap := by
  have hm : Projectivization.map U.toLinearEquiv.toLinearMap U.injective =
      Projectivization.map V.toLinearEquiv.toLinearMap V.injective := by
    funext p
    have hp : (p, Projectivization.ofLinearIsometryEquiv U p) ∈ unitaryGraph V := by
      rw [← h]
      rfl
    exact hp.symm
  have hdim : 1 < Module.rank ℂ (Hilbert 2) := by
    rw [← Module.finrank_eq_rank]
    norm_num [Hilbert]
  obtain ⟨c, hc0, hc⟩ :=
    (Projectivization.linearEquiv_map_eq_iff_exists_ne_zero_smul
      U.toLinearEquiv V.toLinearEquiv hdim).mp hm
  refine ⟨c, hc0, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  exact hc x

theorem unitaryGraph_eq_iff_exists_ne_zero_smul
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    unitaryGraph U = unitaryGraph V ↔
      ∃ c : ℂ, c ≠ 0 ∧ U.toContinuousLinearMap = c • V.toContinuousLinearMap := by
  constructor
  · exact exists_ne_zero_smul_of_unitaryGraph_eq U V
  · rintro ⟨c, hc0, h⟩
    apply unitaryGraph_eq_of_smul U V c
    intro x
    exact congrArg (fun a : Algebra 2 => a x) h

/-- Every two actual unitary graphs meet. The only spectral input is the
existing finite-dimensional algebraically closed-field eigenvalue theorem. -/
theorem unitaryGraph_inter_nonempty
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    (unitaryGraph U ∩ unitaryGraph V).Nonempty := by
  let W : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2 := U.trans V.symm
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue W.toLinearEquiv.toLinearMap
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hUV : U x = c • V x := by
    have h := congrArg V hx.apply_eq_smul
    change V (V.symm (U x)) = V (c • x) at h
    simpa only [LinearIsometryEquiv.apply_symm_apply, map_smul] using h
  let p : ℙ ℂ (Hilbert 2) := Projectivization.mk ℂ x hx.2
  refine ⟨(p, Projectivization.ofLinearIsometryEquiv V p), ?_, rfl⟩
  change Projectivization.ofLinearIsometryEquiv U p =
    Projectivization.ofLinearIsometryEquiv V p
  simp only [p, Projectivization.ofLinearIsometryEquiv, Projectivization.map_mk]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, hUV.symm⟩

/-- The inner product compares the phases at two nonorthogonal unit vectors. -/
theorem unitary_smul_coefficients_eq {n : ℕ}
    (U V : Hilbert n ≃ₗᵢ[ℂ] Hilbert n)
    (x y : Hilbert n) (hx : ‖x‖ = 1) (hxy : inner ℂ x y ≠ 0)
    (a b : ℂ) (ha : U x = a • V x) (hb : U y = b • V y) : a = b := by
  have hself : starRingEnd ℂ a * a = 1 := by
    have h := U.inner_map_map x x
    rw [ha, inner_smul_left, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (by simpa using hx),
      inner_self_eq_one_of_norm_eq_one hx, mul_one] at h
    exact h
  have hstar : starRingEnd ℂ a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hself
    exact zero_ne_one hself
  have hcross := U.inner_map_map x y
  rw [ha, hb, inner_smul_left, inner_smul_right, V.inner_map_map] at hcross
  have hab : starRingEnd ℂ a * b = 1 := by
    apply mul_right_cancel₀ hxy
    simpa only [mul_assoc, one_mul] using hcross
  exact (mul_left_cancel₀ hstar (hab.trans hself.symm)).symm

/-- Two distinct nonorthogonal common source rays already identify a graph. -/
theorem unitaryGraph_eq_of_two_mem_of_ne_orthogonal
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (p q : RayPair 2)
    (hpU : p ∈ unitaryGraph U) (hpV : p ∈ unitaryGraph V)
    (hqU : q ∈ unitaryGraph U) (hqV : q ∈ unitaryGraph V)
    (hpq : p.1 ≠ q.1)
    (horth : Projectivization.transitionProbability p.1 q.1 ≠ 0) :
    unitaryGraph U = unitaryGraph V := by
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_smul_of_mem_unitaryGraphs U V p hpU hpV
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_smul_of_mem_unitaryGraphs U V q hqU hqV
  have hxy : inner ℂ p.1.unitRepresentative q.1.unitRepresentative ≠ 0 := by
    intro hzero
    apply horth
    rw [Projectivization.transitionProbability_unitRepresentative, hzero]
    norm_num
  have hab : a = b := unitary_smul_coefficients_eq U V
    p.1.unitRepresentative q.1.unitRepresentative p.1.norm_unitRepresentative hxy a b ha hb
  have hli : LinearIndependent ℂ ![p.1.unitRepresentative, q.1.unitRepresentative] := by
    rw [LinearIndependent.pair_iff' p.1.unitRepresentative_ne_zero]
    intro c hc
    apply hpq
    apply Eq.symm
    rw [← q.1.mk_unitRepresentative, ← p.1.mk_unitRepresentative]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, hc⟩
  have hspan : Submodule.span ℂ
      (Set.range ![p.1.unitRepresentative, q.1.unitRepresentative]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [Hilbert])
  have hlinear : U.toLinearEquiv.toLinearMap = a • V.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on_range hspan
    intro i
    fin_cases i
    · exact ha
    · simpa only [hab] using! hb
  apply unitaryGraph_eq_of_smul U V a
  intro x
  exact congrArg (fun f : Hilbert 2 →ₗ[ℂ] Hilbert 2 => f x) hlinear

/-- An exact two-point intersection, including both orientations. -/
theorem unitaryGraph_inter_eq_pair
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (p : RayPair 2)
    (hpU : p ∈ unitaryGraph U) (hpV : p ∈ unitaryGraph V)
    (hne : unitaryGraph U ≠ unitaryGraph V) :
    unitaryGraph U ∩ unitaryGraph V = {p, simultaneousOrthogonal p} := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hqU, hqV⟩
    by_cases hqp : q.1 = p.1
    · left
      apply Prod.ext hqp
      exact hqU.symm.trans ((congrArg (Projectivization.ofLinearIsometryEquiv U) hqp).trans hpU)
    · right
      have horth : Projectivization.transitionProbability p.1 q.1 = 0 := by
        by_contra h
        exact hne (unitaryGraph_eq_of_two_mem_of_ne_orthogonal U V p q
          hpU hpV hqU hqV (Ne.symm hqp) h)
      have hq₁ := orthogonalRay_unique p.1 q.1 horth
      apply Prod.ext hq₁
      change q.2 = orthogonalRay p.2
      calc
        q.2 = Projectivization.ofLinearIsometryEquiv U q.1 := hqU.symm
        _ = Projectivization.ofLinearIsometryEquiv U (orthogonalRay p.1) := by rw [hq₁]
        _ = orthogonalRay (Projectivization.ofLinearIsometryEquiv U p.1) :=
          (orthogonalRay_unitary U p.1).symm
        _ = orthogonalRay p.2 := congrArg orthogonalRay hpU
  · rintro (rfl | rfl)
    · exact ⟨hpU, hpV⟩
    · exact ⟨(mem_unitaryGraph_simultaneousOrthogonal U p).mpr hpU,
        (mem_unitaryGraph_simultaneousOrthogonal V p).mpr hpV⟩

/-- Distinct graphs have exactly two common points, with no common-point
hypothesis left in the public type. -/
theorem exists_unitaryGraph_inter_eq_pair
    (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2)
    (hne : unitaryGraph U ≠ unitaryGraph V) :
    ∃ p : RayPair 2,
      unitaryGraph U ∩ unitaryGraph V = {p, simultaneousOrthogonal p} := by
  obtain ⟨p, hpU, hpV⟩ := unitaryGraph_inter_nonempty U V
  exact ⟨p, unitaryGraph_inter_eq_pair U V p hpU hpV hne⟩

theorem ofLinearIsometryEquiv_trans_apply {n : ℕ}
    (U V : Hilbert n ≃ₗᵢ[ℂ] Hilbert n) (p : ℙ ℂ (Hilbert n)) :
    Projectivization.ofLinearIsometryEquiv (U.trans V) p =
      Projectivization.ofLinearIsometryEquiv V
        (Projectivization.ofLinearIsometryEquiv U p) := by
  induction p using Projectivization.ind with
  | h x hx =>
    simp only [Projectivization.ofLinearIsometryEquiv, Equiv.coe_fn_mk,
      Projectivization.map_mk, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.trans_apply]

def rayReflection (p : ℙ ℂ (Hilbert 2)) : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2 :=
  (ℂ ∙ p.unitRepresentative).reflection

theorem rayReflection_apply_unitRepresentative (p : ℙ ℂ (Hilbert 2)) :
    rayReflection p p.unitRepresentative = p.unitRepresentative :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)

theorem rayReflection_fixes_ray (p : ℙ ℂ (Hilbert 2)) :
    Projectivization.ofLinearIsometryEquiv (rayReflection p) p = p := by
  simpa only [ofLinearIsometryEquiv_unitRepresentative,
    rayReflection_apply_unitRepresentative] using p.mk_unitRepresentative

/-- A line reflection has an actual nonfixed ray; the orthogonal direction
supplies the witness `x+y`. -/
theorem exists_ray_not_fixed_by_rayReflection (p : ℙ ℂ (Hilbert 2)) :
    ∃ q : ℙ ℂ (Hilbert 2), Projectivization.ofLinearIsometryEquiv (rayReflection p) q ≠ q := by
  let x := p.unitRepresentative
  let y := (orthogonalRay p).unitRepresentative
  have hx : ‖x‖ = 1 := p.norm_unitRepresentative
  have hy : ‖y‖ = 1 := (orthogonalRay p).norm_unitRepresentative
  have hxy : inner ℂ x y = 0 := by
    have h := transitionProbability_orthogonalRay p
    rw [Projectivization.transitionProbability_unitRepresentative] at h
    apply norm_eq_zero.mp
    change ‖inner ℂ p.unitRepresentative (orthogonalRay p).unitRepresentative‖ = 0
    nlinarith [norm_nonneg (inner ℂ p.unitRepresentative (orthogonalRay p).unitRepresentative)]
  have hRx : rayReflection p x = x := rayReflection_apply_unitRepresentative p
  have hRy : rayReflection p y = -y :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxy)
  have hinner : inner ℂ x (x + y) = 1 := by
    rw [inner_add_right, inner_self_eq_one_of_norm_eq_one hx, hxy, add_zero]
  have hsum : x + y ≠ 0 := by
    intro hz
    rw [hz, inner_zero_right] at hinner
    exact zero_ne_one hinner
  refine ⟨Projectivization.mk ℂ (x + y) hsum, ?_⟩
  intro heq
  change Projectivization.mk ℂ (rayReflection p (x + y)) _ =
    Projectivization.mk ℂ (x + y) hsum at heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp heq
  have hphase : (1 : ℂ) = c := unitary_smul_coefficients_eq
    (rayReflection p) (LinearIsometryEquiv.refl ℂ (Hilbert 2))
    x (x + y) hx (by rw [hinner]; exact one_ne_zero) 1 c
    (by simpa only [one_smul] using! hRx)
    (by exact hc.symm)
  have hfix : rayReflection p (x + y) = x + y := by
    rw [← hc, ← hphase, one_smul]
  have h := congrArg (fun z : Hilbert 2 => inner ℂ y z) hfix
  rw [map_add, hRx, hRy, inner_add_right, inner_add_right, inner_neg_right,
    inner_eq_zero_symm.mpr hxy, inner_self_eq_one_of_norm_eq_one hy] at h
  norm_num at h

theorem exists_unitaryGraph_mem (p : RayPair 2) :
    ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2, p ∈ unitaryGraph U := by
  let v : Fin 1 → Hilbert 2 := fun _ => p.1.unitRepresentative
  let w : Fin 1 → Hilbert 2 := fun _ => p.2.unitRepresentative
  have hgram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j) := by
    intro i j
    change inner ℂ p.1.unitRepresentative p.1.unitRepresentative =
      inner ℂ p.2.unitRepresentative p.2.unitRepresentative
    rw [inner_self_eq_one_of_norm_eq_one p.1.norm_unitRepresentative,
      inner_self_eq_one_of_norm_eq_one p.2.norm_unitRepresentative]
  obtain ⟨U, hU⟩ := LinearMap.exists_ambient_unitary_of_gram_eq v w hgram
  refine ⟨U, ?_⟩
  change Projectivization.ofLinearIsometryEquiv U p.1 = p.2
  simpa only [ofLinearIsometryEquiv_unitRepresentative,
    show U p.1.unitRepresentative = p.2.unitRepresentative from hU (0 : Fin 1)]
    using p.2.mk_unitRepresentative

/-- Two different actual unitary graphs through any prescribed coordinate. -/
theorem exists_distinct_unitaryGraphs_through (p : RayPair 2) :
    ∃ U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      p ∈ unitaryGraph U ∧ p ∈ unitaryGraph V ∧ unitaryGraph U ≠ unitaryGraph V := by
  obtain ⟨U, hp⟩ := exists_unitaryGraph_mem p
  let V := (rayReflection p.1).trans U
  have hpV : p ∈ unitaryGraph V := by
    change Projectivization.ofLinearIsometryEquiv ((rayReflection p.1).trans U) p.1 = p.2
    rw [ofLinearIsometryEquiv_trans_apply, rayReflection_fixes_ray]
    exact hp
  refine ⟨U, V, hp, hpV, ?_⟩
  intro hgraphs
  obtain ⟨q, hq⟩ := exists_ray_not_fixed_by_rayReflection p.1
  have hpoint : (q, Projectivization.ofLinearIsometryEquiv U q) ∈ unitaryGraph V := by
    rw [← hgraphs]
    rfl
  change Projectivization.ofLinearIsometryEquiv ((rayReflection p.1).trans U) q =
    Projectivization.ofLinearIsometryEquiv U q at hpoint
  rw [ofLinearIsometryEquiv_trans_apply] at hpoint
  exact hq ((Projectivization.ofLinearIsometryEquiv U).injective hpoint)

theorem exists_unitaryGraphs_inter_eq_pair (p : RayPair 2) :
    ∃ U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      unitaryGraph U ∩ unitaryGraph V = {p, simultaneousOrthogonal p} := by
  obtain ⟨U, V, hpU, hpV, hne⟩ := exists_distinct_unitaryGraphs_through p
  exact ⟨U, V, unitaryGraph_inter_eq_pair U V p hpU hpV hne⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
