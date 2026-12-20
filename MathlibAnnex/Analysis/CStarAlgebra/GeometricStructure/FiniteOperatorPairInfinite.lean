/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorNormingLocus
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2FilterClosures
import MathlibAnnex.Analysis.InnerProductSpace.ContractionPhase
import MathlibAnnex.LinearAlgebra.Projectivization.AffineLine
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.OrthogonalCardinality

/-!
# An actual infinite projective graph in a nonorthogonal pair closure

Every nonzero common normer is normalized separately. On the two-dimensional
input span, preservation of the nonzero inner product forces the same phase
at both endpoints. Consequently all common normers norm the same projective
line graph. The zero operator is treated explicitly and imposes no condition.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

variable (n : ℕ) [NeZero n]

def normalizedOperator (a : Algebra n) : Algebra n := (‖a‖⁻¹ : ℂ) • a

theorem norm_normalizedOperator (a : Algebra n) (ha : a ≠ 0) :
    ‖normalizedOperator n a‖ = 1 := by
  simp [normalizedOperator, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    norm_ne_zero_iff.mpr ha]

theorem normingProfile_normalizedOperator (a : Algebra n) (ha : a ≠ 0) :
    normingProfile n (normalizedOperator n a) = normingProfile n a := by
  apply normingProfile_smul
  exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr ha)

theorem exists_unit_phase_of_norming_and_unitaryGraph
    (R : Algebra n) (hR : ‖R‖ = 1) (U : Hilbert n ≃ₗᵢ[ℂ] Hilbert n)
    (p : RayPair n) (hp : p ∈ normingProfile n R) (hpU : p ∈ unitaryGraph U) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ R p.1.unitRepresentative = a • U p.1.unitRepresentative := by
  have hR0 : R ≠ 0 := norm_ne_zero_iff.mp (by rw [hR]; exact one_ne_zero)
  obtain ⟨_, hx, hm⟩ :=
    (mem_normingProfile_iff_topNormingSubmodule_and_outputRay n R hR0 p).mp hp
  change Projectivization.ofLinearIsometryEquiv U p.1 = p.2 at hpU
  rw [ofLinearIsometryEquiv_unitRepresentative] at hpU
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (hm.trans hpU.symm)
  refine ⟨a, ?_, ha.symm⟩
  have hnorm := congrArg norm ha
  rw [norm_smul, U.norm_map, p.1.norm_unitRepresentative, mul_one,
    norm_apply_eq_of_mem_normingProfile n R p hp, hR] at hnorm
  exact hnorm

/-- A common nonzero normer yields a unitary graph through the same two points.
Gram equality is proved on the actual normalized operator values. -/
theorem exists_unitaryGraph_pair_of_common_normer
    (p q : RayPair n) (a : Algebra n) (ha : a ≠ 0)
    (hp : p ∈ normingProfile n a) (hq : q ∈ normingProfile n a) :
    ∃ U : Hilbert n ≃ₗᵢ[ℂ] Hilbert n,
      p ∈ unitaryGraph U ∧ q ∈ unitaryGraph U := by
  let R := normalizedOperator n a
  have hR : ‖R‖ = 1 := norm_normalizedOperator n a ha
  have hpR : p ∈ normingProfile n R := by
    rwa [normingProfile_normalizedOperator n a ha]
  have hqR : q ∈ normingProfile n R := by
    rwa [normingProfile_normalizedOperator n a ha]
  let v : Fin 2 → Hilbert n := ![p.1.unitRepresentative, q.1.unitRepresentative]
  let w : Fin 2 → Hilbert n := fun i => R (v i)
  have hvnorm (i : Fin 2) : ‖R (v i)‖ = ‖v i‖ := by
    fin_cases i
    · change ‖R p.1.unitRepresentative‖ = ‖p.1.unitRepresentative‖
      simpa only [p.1.norm_unitRepresentative, hR] using
        norm_apply_eq_of_mem_normingProfile n R p hpR
    · change ‖R q.1.unitRepresentative‖ = ‖q.1.unitRepresentative‖
      simpa only [q.1.norm_unitRepresentative, hR] using
        norm_apply_eq_of_mem_normingProfile n R q hqR
  have hgram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j) := by
    intro i j
    exact (R.inner_map_map_eq_of_norm_le_one_of_norm_map_eq hR.le (v i) (v j) (hvnorm j)).symm
  obtain ⟨U, hU⟩ := LinearMap.exists_ambient_unitary_of_gram_eq v w hgram
  have hR0 : R ≠ 0 := norm_ne_zero_iff.mp (by rw [hR]; exact one_ne_zero)
  refine ⟨U, ?_, ?_⟩
  · change Projectivization.ofLinearIsometryEquiv U p.1 = p.2
    rw [ofLinearIsometryEquiv_unitRepresentative]
    obtain ⟨hnz, hout⟩ := ((mem_normingProfile_iff_topNormingSubmodule_and_outputRay n R hR0 p).mp hpR).2
    refine Eq.trans ?_ hout
    exact congrArg (fun z : {x : Hilbert n // x ≠ 0} => Projectivization.mk ℂ z.val z.property)
      (show (⟨U p.1.unitRepresentative, by simpa only [map_zero] using U.injective.ne p.1.unitRepresentative_ne_zero⟩ : {x : Hilbert n // x ≠ 0}) =
        ⟨R p.1.unitRepresentative, hnz⟩ from Subtype.ext (hU (0 : Fin 2)))
  · change Projectivization.ofLinearIsometryEquiv U q.1 = q.2
    rw [ofLinearIsometryEquiv_unitRepresentative]
    obtain ⟨hnz, hout⟩ := ((mem_normingProfile_iff_topNormingSubmodule_and_outputRay n R hR0 q).mp hqR).2
    refine Eq.trans ?_ hout
    exact congrArg (fun z : {x : Hilbert n // x ≠ 0} => Projectivization.mk ℂ z.val z.property)
      (show (⟨U q.1.unitRepresentative, by simpa only [map_zero] using U.injective.ne q.1.unitRepresentative_ne_zero⟩ : {x : Hilbert n // x ≠ 0}) =
        ⟨R q.1.unitRepresentative, hnz⟩ from Subtype.ext (hU (1 : Fin 2)))

/-- A unitary projective graph on the two input rays' span is contained in
their raw pair closure as soon as their input inner product is nonzero. -/
theorem unitaryGraph_span_subset_coordinateMeetClosure_pair
    (p q : RayPair n) (U : Hilbert n ≃ₗᵢ[ℂ] Hilbert n)
    (hpU : p ∈ unitaryGraph U) (hqU : q ∈ unitaryGraph U)
    (hxy : inner ℂ p.1.unitRepresentative q.1.unitRepresentative ≠ 0) :
    {r : RayPair n | r ∈ unitaryGraph U ∧
      r.1.unitRepresentative ∈ Submodule.span ℂ
        ({p.1.unitRepresentative,q.1.unitRepresentative} : Set (Hilbert n))} ⊆
      coordinateMeetClosure n {p,q} := by
  intro r hr
  rw [mem_coordinateMeetClosure]
  intro b hb
  by_cases hb0 : b = 0
  · simp only [hb0, normingProfile_zero, Set.mem_univ]
  let R := normalizedOperator n b
  have hR : ‖R‖ = 1 := norm_normalizedOperator n b hb0
  have hp : p ∈ normingProfile n R := by
    rw [normingProfile_normalizedOperator n b hb0]
    exact hb (by simp)
  have hq : q ∈ normingProfile n R := by
    rw [normingProfile_normalizedOperator n b hb0]
    exact hb (by simp)
  obtain ⟨a, ha, hpa⟩ := exists_unit_phase_of_norming_and_unitaryGraph n R hR U p hp hpU
  obtain ⟨c, hc, hqc⟩ := exists_unit_phase_of_norming_and_unitaryGraph n R hR U q hq hqU
  have hRp : ‖R p.1.unitRepresentative‖ = ‖p.1.unitRepresentative‖ := by
    rw [norm_apply_eq_of_mem_normingProfile n R p hp, hR, p.1.norm_unitRepresentative]
  have hRq : ‖R q.1.unitRepresentative‖ = ‖q.1.unitRepresentative‖ := by
    rw [norm_apply_eq_of_mem_normingProfile n R q hq, hR, q.1.norm_unitRepresentative]
  have hRr := R.eq_smul_on_span_of_two_norm_preserving hR.le U
    p.1.unitRepresentative q.1.unitRepresentative p.1.norm_unitRepresentative hxy
    hRp hRq a c hpa hqc hr.2
  have hrU : r ∈ normingProfile n U.toContinuousLinearMap := by
    rw [normingProfile_unitary]
    exact hr.1
  have hrR : r ∈ normingProfile n R := by
    rw [mem_normingProfile, hRr, inner_smul_right, norm_mul, ha, one_mul, hR]
    rw [mem_normingProfile] at hrU
    exact hrU.trans U.norm_toContinuousLinearMap
  rwa [normingProfile_normalizedOperator n b hb0] at hrR

theorem infinite_coordinateMeetClosure_pair_of_nonorthogonal
    (p q : RayPair n) (hpq : p ≠ q)
    (hxy : inner ℂ p.1.unitRepresentative q.1.unitRepresentative ≠ 0)
    (a : Algebra n) (ha : a ≠ 0)
    (hp : p ∈ normingProfile n a) (hq : q ∈ normingProfile n a) :
    (coordinateMeetClosure n {p,q}).Infinite := by
  have hpq₁ : p.1 ≠ q.1 := fun h => hpq (fst_injective_on_normingProfile n a ha hp hq h)
  have hli : LinearIndependent ℂ ![p.1.unitRepresentative,q.1.unitRepresentative] := by
    rw [LinearIndependent.pair_iff' p.1.unitRepresentative_ne_zero]
    intro c hc
    apply hpq₁
    apply Eq.symm
    rw [← q.1.mk_unitRepresentative, ← p.1.mk_unitRepresentative]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,hc⟩
  obtain ⟨U,hpU,hqU⟩ := exists_unitaryGraph_pair_of_common_normer n p q a ha hp hq
  let L := Projectivization.affineLine p.1.unitRepresentative q.1.unitRepresentative hli
  let f : ℂ → RayPair n := fun t => (L t, Projectivization.ofLinearIsometryEquiv U (L t))
  have hfi : Function.Injective f := by
    intro s t h
    exact Projectivization.affineLine_injective _ _ hli (congrArg Prod.fst h)
  apply (Set.infinite_range_of_injective hfi).mono
  rintro r ⟨t,rfl⟩
  apply unitaryGraph_span_subset_coordinateMeetClosure_pair n p q U hpU hqU hxy
  refine ⟨rfl, ?_⟩
  have heq := (L t).mk_unitRepresentative
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp heq
  change c • (p.1.unitRepresentative + t • q.1.unitRepresentative) =
    (L t).unitRepresentative at hc
  rw [← hc]
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · exact Submodule.subset_span (by simp)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem infinite_univ_rayPair_of_ne (p q : RayPair n) (hpq : p ≠ q) :
    (Set.univ : Set (RayPair n)).Infinite := by
  have hline (x y : ℙ ℂ (Hilbert n)) (hxy : x ≠ y) :
      ∃ f : ℂ → ℙ ℂ (Hilbert n), Function.Injective f := by
    have hli : LinearIndependent ℂ ![x.unitRepresentative,y.unitRepresentative] := by
      rw [LinearIndependent.pair_iff' x.unitRepresentative_ne_zero]
      intro c hc
      apply hxy
      apply Eq.symm
      rw [← y.mk_unitRepresentative, ← x.mk_unitRepresentative]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,hc⟩
    exact ⟨Projectivization.affineLine _ _ hli,
      Projectivization.affineLine_injective _ _ hli⟩
  by_cases hfst : p.1 = q.1
  · have hsnd : p.2 ≠ q.2 := fun h => hpq (Prod.ext hfst h)
    obtain ⟨f,hf⟩ := hline p.2 q.2 hsnd
    have hfi : Function.Injective (fun t : ℂ => (p.1,f t)) := by
      intro s t h
      exact hf (congrArg Prod.snd h)
    exact (Set.infinite_range_of_injective hfi).mono (Set.subset_univ _)
  · obtain ⟨f,hf⟩ := hline p.1 q.1 hfst
    have hfi : Function.Injective (fun t : ℂ => (f t,p.2)) := by
      intro s t h
      exact hf (congrArg Prod.fst h)
    exact (Set.infinite_range_of_injective hfi).mono (Set.subset_univ _)

theorem coordinateMeetClosure_pair_eq_univ_of_no_common_normer
    (p q : RayPair n)
    (h : ¬ ∃ a : Algebra n, a ≠ 0 ∧ p ∈ normingProfile n a ∧ q ∈ normingProfile n a) :
    coordinateMeetClosure n {p,q} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  rw [mem_coordinateMeetClosure]
  intro a ha
  have ha0 : a = 0 := by
    by_contra ha0
    exact h ⟨a,ha0,ha (by simp),ha (by simp)⟩
  simp [ha0]

/-- The infinitude assertion for every distinct pair that is not orthogonal
in both projective coordinates. -/
theorem infinite_coordinateMeetClosure_pair_of_not_orthogonal
    (p q : RayPair n) (hpq : p ≠ q)
    (horth : ¬ (inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0)) :
    (coordinateMeetClosure n {p,q}).Infinite := by
  by_cases hc : ∃ a : Algebra n, a ≠ 0 ∧ p ∈ normingProfile n a ∧ q ∈ normingProfile n a
  · obtain ⟨a,ha,hp,hq⟩ := hc
    have heq : ‖inner ℂ p.1.unitRepresentative q.1.unitRepresentative‖ =
        ‖inner ℂ p.2.unitRepresentative q.2.unitRepresentative‖ :=
      (NonUnitalCStarRepresentation.exists_ne_zero_and_norm_matrixCoefficient_eq_norm_pair_iff
        (identityRepresentation n) (identity_isIrreducible n)
        p.1.unitRepresentative p.2.unitRepresentative q.1.unitRepresentative q.2.unitRepresentative
        p.1.norm_unitRepresentative p.2.norm_unitRepresentative
        q.1.norm_unitRepresentative q.2.norm_unitRepresentative).mp ⟨a,ha,hp,hq⟩
    have hxy : inner ℂ p.1.unitRepresentative q.1.unitRepresentative ≠ 0 := by
      intro hz
      apply horth
      refine ⟨hz, norm_eq_zero.mp ?_⟩
      simpa only [hz, norm_zero] using heq.symm
    exact infinite_coordinateMeetClosure_pair_of_nonorthogonal n p q hpq hxy a ha hp hq
  · rw [coordinateMeetClosure_pair_eq_univ_of_no_common_normer n p q hc]
    exact infinite_univ_rayPair_of_ne n p q hpq

/-- Every distinct pair in a finite raw-second-closed set is orthogonal in
both coordinates; the infinitude assertion, rather than mere nonclosedness,
is what permits this deduction. -/
theorem pairwise_orthogonal_of_finite_coordinateMeetClosed
    (E : Set (RayPair n)) (hE : E.Finite) (hclosed : coordinateMeetClosure n E = E) :
    E.Pairwise fun p q =>
      inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0 := by
  intro p hp q hq hpq
  by_contra horth
  have hinf := infinite_coordinateMeetClosure_pair_of_not_orthogonal n p q hpq horth
  have hsub : coordinateMeetClosure n {p,q} ⊆ E := by
    rw [← hclosed]
    apply (coordinateMeetClosure n).monotone
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using And.intro hp hq
  exact (hinf.mono hsub).not_finite hE

theorem ncard_le_of_finite_coordinateMeetClosed
    (E : Set (RayPair n)) (hE : E.Finite) (hclosed : coordinateMeetClosure n E = E) :
    E.ncard ≤ n := by
  have horth := pairwise_orthogonal_of_finite_coordinateMeetClosed n E hE hclosed
  have hcard := Projectivization.ncard_le_finrank_of_pairwise_orthogonal_fst hE
    (fun p hp q hq hpq => (horth hp hq hpq).1)
  simpa [Hilbert] using hcard

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
