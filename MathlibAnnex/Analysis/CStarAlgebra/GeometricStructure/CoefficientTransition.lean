/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/

import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProjectiveSpan
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionReparametrization
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Coefficient-filter degeneracy and transition equality

The common-normer theorem is applied to actual maximal filters. In a component
with more than one ray, that component alone separates every nonzero algebra
element from some maximal filter. Thus the raw meet top criterion needs no
additional algebraic commutativity or faithfulness assumption. The reduced
adapter assumes only local pair degeneracy and never a full meet homeomorphism.
-/


set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two distinct actual rays exclude algebraic rank at most one. -/
theorem one_lt_rank_of_nontrivial_projectivization [Nontrivial (ℙ ℂ H)] :
    1 < Module.rank ℂ H := by
  apply lt_of_not_ge
  intro hdim
  obtain ⟨x, hx⟩ := (rank_le_one_iff (K := ℂ) (V := H)).mp hdim
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (ℙ ℂ H)
  obtain ⟨a, ha⟩ := hx p.rep
  obtain ⟨b, hb⟩ := hx q.rep
  have hx0 : x ≠ 0 := by
    intro hzero
    apply p.rep_nonzero
    simpa only [hzero, smul_zero] using ha.symm
  have hp : p = Projectivization.mk ℂ x hx0 := by
    rw [← p.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, ha⟩
  have hq : q = Projectivization.mk ℂ x hx0 := by
    rw [← q.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨b, hb⟩
  exact hpq (hp.trans hq.symm)

/-- A unit vector perpendicular to any specified vector. The specified vector
may be zero, and the whole Hilbert space is not assumed finite dimensional. -/
theorem exists_unit_orthogonal_of_nontrivial_projectivization
    [Nontrivial (ℙ ℂ H)] (y : H) :
    ∃ eta : H, ‖eta‖ = 1 ∧ inner ℂ eta y = 0 := by
  classical
  let L : Submodule ℂ H := ℂ ∙ y
  have : FiniteDimensional ℂ L := by dsimp [L]; infer_instance
  have hL : L ≠ ⊤ := by
    intro htop
    apply not_le_of_gt (one_lt_rank_of_nontrivial_projectivization (H := H))
    apply (rank_le_one_iff (K := ℂ) (V := H)).mpr
    refine ⟨y, fun z => ?_⟩
    have hz : z ∈ L := by rw [htop]; trivial
    exact Submodule.mem_span_singleton.mp hz
  obtain ⟨z, hz⟩ : ∃ z : H, z ∉ L := by
    by_contra! h
    exact hL (top_unique fun z _ => h z)
  let q : H := z - L.starProjection z
  have hq : q ≠ 0 := by
    intro hzero
    have hz_eq : z = L.starProjection z := sub_eq_zero.mp hzero
    apply hz
    rw [hz_eq]
    exact L.starProjection_apply_mem z
  have hqorth : q ∈ Lᗮ := L.sub_starProjection_mem_orthogonal z
  have hqy : inner ℂ q y = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hqorth
  refine ⟨(‖q‖⁻¹ : ℂ) • q, norm_smul_inv_norm (𝕜 := ℂ) hq, ?_⟩
  rw [inner_smul_left, hqy, mul_zero]

/-- An actual two-vector orthonormal frame in every component with two rays. -/
theorem exists_orthonormal_pair_of_nontrivial_projectivization
    [Nontrivial (ℙ ℂ H)] : ∃ e : Fin 2 → H, Orthonormal ℂ e := by
  classical
  let p : ℙ ℂ H := Classical.choice inferInstance
  obtain ⟨y, hy, hyx⟩ := exists_unit_orthogonal_of_nontrivial_projectivization
    p.unitRepresentative
  have hxy : inner ℂ p.unitRepresentative y = 0 := inner_eq_zero_symm.mp hyx
  refine ⟨![p.unitRepresentative, y], ?_⟩
  constructor
  · intro i
    fin_cases i <;> simp [hy]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa using hxy
    · simpa using hyx
    · exact (hij rfl).elim

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The common reparametrization is obtained without supplying a frame. The
nontrivial case constructs an actual orthonormal pair; the singleton case uses
identity on the interval. The inverse is the same interval equivalence. -/
theorem exists_common_transitionReparametrization_of_equality_pattern
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (hpattern : ∀ p p' q q',
      transitionProbability p p' = transitionProbability q q' ↔
        transitionProbability (f p) (f p') = transitionProbability (g q) (g q')) :
    ∃ F : TransitionValue ≃ TransitionValue,
      (∀ p p', transitionProbabilityValue (f p) (f p') =
        F (transitionProbabilityValue p p')) ∧
      (∀ q q', transitionProbabilityValue (g q) (g q') =
        F (transitionProbabilityValue q q')) ∧
      (∀ r r', transitionProbabilityValue (f.symm r) (f.symm r') =
        F.symm (transitionProbabilityValue r r')) ∧
      (∀ s s', transitionProbabilityValue (g.symm s) (g.symm s') =
        F.symm (transitionProbabilityValue s s')) := by
  classical
  cases subsingleton_or_nontrivial (ℙ ℂ H) with
  | inl hsub =>
    letI := hsub
    letI : Subsingleton (ℙ ℂ K) :=
      ⟨fun p q => f.symm.injective (Subsingleton.elim _ _)⟩
    refine ⟨Equiv.refl _, ?_, ?_, ?_, ?_⟩ <;> intro p q <;>
      simp [transitionProbabilityValue, Subsingleton.elim p q]
  | inr hnontrivial =>
    letI := hnontrivial
    letI : Nontrivial (ℙ ℂ K) := f.symm.nontrivial
    obtain ⟨x, hx⟩ := exists_orthonormal_pair_of_nontrivial_projectivization (H := H)
    obtain ⟨y, hy⟩ := exists_orthonormal_pair_of_nontrivial_projectivization (H := K)
    exact exists_common_transitionReparametrization (x 0) (x 1)
      (hx.norm_eq_one 0) (hx.norm_eq_one 1) (hx.inner_eq_zero (by decide))
      (y 0) (y 1) (hy.norm_eq_one 0) (hy.norm_eq_one 1) (hy.inner_eq_zero (by decide))
      f g hpattern

end Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)

/-- Common nonzero normers are exactly equal transition values in the two
coordinates, with all chosen representatives normalized inside the proof. -/
theorem coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq
    (p q : (ℙ ℂ H) × (ℙ ℂ H)) :
    (((coefficientFilterProjectivizationEquiv pi hpi p).val : Set A) ∩
      ((coefficientFilterProjectivizationEquiv pi hpi q).val : Set A)) ≠ {0} ↔
      Projectivization.transitionProbability p.1 q.1 =
        Projectivization.transitionProbability p.2 q.2 := by
  rw [Projectivization.transitionProbability_unitRepresentative,
    Projectivization.transitionProbability_unitRepresentative]
  exact (coefficientMaximalBirkhoffJamesFilter_inter_ne_singleton_zero_iff
    pi hpi p.1.unitRepresentative p.2.unitRepresentative
      q.1.unitRepresentative q.2.unitRepresentative
      p.1.norm_unitRepresentative p.2.norm_unitRepresentative
      q.1.norm_unitRepresentative q.2.norm_unitRepresentative).trans
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

include pi hpi in
/-- One nontrivial coefficient component already separates every nonzero
algebra element from the intersection of all maximal filters. -/
theorem iInter_maximalBirkhoffJamesFilter_eq_zero_of_nontrivial_projectivization
    [Nontrivial (ℙ ℂ H)] :
    (⋂ U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A, (U : Set A)) = {0} := by
  classical
  ext a
  constructor
  · intro hmem
    apply Set.mem_singleton_iff.mpr
    by_contra ha
    let p : ℙ ℂ H := Classical.choice inferInstance
    obtain ⟨eta, heta, hz⟩ := Projectivization.exists_unit_orthogonal_of_nontrivial_projectivization
      (pi a p.unitRepresentative)
    let U := coefficientMaximalBirkhoffJamesFilter pi hpi p.unitRepresentative eta
      p.norm_unitRepresentative heta
    have hU : a ∈ (U : Set A) := Set.mem_iInter.mp hmem U
    change a ∈ (coefficientMaximalBirkhoffJamesFilter pi hpi p.unitRepresentative eta
      p.norm_unitRepresentative heta : Set A) at hU
    rw [coe_coefficientMaximalBirkhoffJamesFilter] at hU
    change ‖matrixCoefficient pi p.unitRepresentative eta a‖ = ‖a‖ at hU
    have hz' : matrixCoefficient pi p.unitRepresentative eta a = 0 := hz
    rw [hz', norm_zero] at hU
    exact ha (norm_eq_zero.mp hU.symm)
  · rintro rfl
    exact Set.mem_iInter.mpr fun U => U.zero_mem

include pi hpi in
/-- The raw meet top criterion derived locally from this actual component. -/
theorem meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization
    [Nontrivial (ℙ ℂ H)]
    (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A S = Set.univ ↔
      (⋂ U ∈ S, (U : Set A)) = {0} := by
  constructor
  · intro htop
    calc
      (⋂ U ∈ S, (U : Set A)) =
          ⋂ U ∈ NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A S, (U : Set A) :=
        (NormedSpace.MaximalBirkhoffJamesFilter.iInter_meetClosure ℂ A S).symm
      _ = ⋂ U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A, (U : Set A) := by
        simp only [htop, Set.mem_univ, Set.iInter_true]
      _ = {0} := iInter_maximalBirkhoffJamesFilter_eq_zero_of_nontrivial_projectivization pi hpi
  · intro hzero
    apply Set.eq_univ_of_forall
    intro U
    rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure, hzero]
    exact Set.singleton_subset_iff.mpr U.zero_mem

theorem meetClosure_pair_ne_univ_iff_transitionProbability_eq
    [Nontrivial (ℙ ℂ H)] (p q : (ℙ ℂ H) × (ℙ ℂ H)) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A
        {(coefficientFilterProjectivizationEquiv pi hpi p).val,
          (coefficientFilterProjectivizationEquiv pi hpi q).val} ≠ Set.univ ↔
      Projectivization.transitionProbability p.1 q.1 =
        Projectivization.transitionProbability p.2 q.2 := by
  have ht := meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization pi hpi
    {(coefficientFilterProjectivizationEquiv pi hpi p).val,
      (coefficientFilterProjectivizationEquiv pi hpi q).val}
  rw [Set.biInter_pair] at ht
  exact (not_congr ht).trans
    (coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq pi hpi p q)

variable {B : Type w} [NonUnitalCStarAlgebra B]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)

/-- The reduced local relation: singleton-zero intersections of pairs from
the specified actual family are preserved and reflected by the given map. -/
def PreservesCoefficientPairDegeneracy
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B) : Prop :=
  ∀ U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
    ∀ V ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
      ((U : Set A) ∩ (V : Set A) = {0}) ↔
        ((h U : Set B) ∩ (h V : Set B) = {0})

include rho hrho in
/-- Full preservation of the raw closures implies the reduced relation in
the nontrivial component case. No algebra noncommutativity premise is added. -/
theorem preservesCoefficientPairDegeneracy_of_preservesClosures
    [Nontrivial (ℙ ℂ H)] [Nontrivial (ℙ ℂ K)]
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    PreservesCoefficientPairDegeneracy pi hpi h := by
  have hu : h '' (Set.univ : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) = Set.univ := by
    ext V
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact h.surjective V
  have htop (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A S = Set.univ ↔
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B (h '' S) = Set.univ := by
    constructor
    · intro hS
      rw [← hh.2 S, hS, hu]
    · intro hS
      apply h.injective.image_injective
      rw [hh.2 S, hS, hu]
  intro U _ V _
  have hA := meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization
    pi hpi {U, V}
  have hB := meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization
    rho hrho {h U, h V}
  rw [Set.biInter_pair] at hA hB
  have ht := htop {U, V}
  rw [Set.image_pair] at ht
  exact hA.symm.trans (ht.trans hB)

/-- The reduced local relation gives the cross-coordinate numerical equality
pattern, in either actual component orientation. No meet closure is assumed. -/
theorem transition_equality_pattern_of_pairDegeneracy
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hdeg : PreservesCoefficientPairDegeneracy pi hpi h)
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
      (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) :
    ∀ p p' q q',
      Projectivization.transitionProbability p p' = Projectivization.transitionProbability q q' ↔
        Projectivization.transitionProbability (f p) (f p') =
          Projectivization.transitionProbability (g q) (g q') := by
  intro p p' q q'
  have hd := not_congr (hdeg
    (coefficientFilterProjectivizationEquiv pi hpi (p, q)).val
    (coefficientFilterProjectivizationEquiv pi hpi (p, q)).property
    (coefficientFilterProjectivizationEquiv pi hpi (p', q')).val
    (coefficientFilterProjectivizationEquiv pi hpi (p', q')).property)
  have hs := coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq
    pi hpi (p, q) (p', q')
  rcases he with he | he
  · rw [he (p, q), he (p', q')] at hd
    exact hs.symm.trans (hd.trans
      (coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq
        rho hrho (f p, g q) (f p', g q')))
  · rw [he (p, q), he (p', q')] at hd
    exact hs.symm.trans (hd.trans
      ((coefficientFilter_inter_ne_singleton_zero_iff_transitionProbability_eq
        rho hrho (g q, f p) (g q', f p')).trans ⟨Eq.symm, Eq.symm⟩))

/-- The same equality pattern from the original two-closure hypothesis.
The one-ray component is handled separately and needs no meet-top assertion. -/
theorem transition_equality_pattern_of_preservesClosures
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
      (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) :
    ∀ p p' q q',
      Projectivization.transitionProbability p p' = Projectivization.transitionProbability q q' ↔
        Projectivization.transitionProbability (f p) (f p') =
          Projectivization.transitionProbability (g q) (g q') := by
  cases subsingleton_or_nontrivial (ℙ ℂ H) with
  | inl hsub =>
    letI := hsub
    intro p p' q q'
    simp only [Subsingleton.elim p p', Subsingleton.elim q q',
      Projectivization.transitionProbability_self]
  | inr hnontrivial =>
    letI := hnontrivial
    letI : Nontrivial (ℙ ℂ K) := f.symm.nontrivial
    exact transition_equality_pattern_of_pairDegeneracy pi hpi rho hrho h
      (preservesCoefficientPairDegeneracy_of_preservesClosures pi hpi rho hrho h hh) f g he

/-- A common interval equivalence for the same two actual projective factors. -/
theorem exists_common_transitionReparametrization_of_pairDegeneracy
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hdeg : PreservesCoefficientPairDegeneracy pi hpi h)
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
      (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) :
    ∃ F : Projectivization.TransitionValue ≃ Projectivization.TransitionValue,
      (∀ p p', Projectivization.transitionProbabilityValue (f p) (f p') =
        F (Projectivization.transitionProbabilityValue p p')) ∧
      (∀ q q', Projectivization.transitionProbabilityValue (g q) (g q') =
        F (Projectivization.transitionProbabilityValue q q')) ∧
      (∀ r r', Projectivization.transitionProbabilityValue (f.symm r) (f.symm r') =
        F.symm (Projectivization.transitionProbabilityValue r r')) ∧
      (∀ s s', Projectivization.transitionProbabilityValue (g.symm s) (g.symm s') =
        F.symm (Projectivization.transitionProbabilityValue s s')) :=
  Projectivization.exists_common_transitionReparametrization_of_equality_pattern f g
    (transition_equality_pattern_of_pairDegeneracy pi hpi rho hrho h hdeg f g he)

/-- A common interval equivalence for the same two actual projective factors. -/
theorem exists_common_transitionReparametrization_of_preservesClosures
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (f g : (ℙ ℂ H) ≃ (ℙ ℂ K))
    (he : (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
      (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) :
    ∃ F : Projectivization.TransitionValue ≃ Projectivization.TransitionValue,
      (∀ p p', Projectivization.transitionProbabilityValue (f p) (f p') =
        F (Projectivization.transitionProbabilityValue p p')) ∧
      (∀ q q', Projectivization.transitionProbabilityValue (g q) (g q') =
        F (Projectivization.transitionProbabilityValue q q')) ∧
      (∀ r r', Projectivization.transitionProbabilityValue (f.symm r) (f.symm r') =
        F.symm (Projectivization.transitionProbabilityValue r r')) ∧
      (∀ s s', Projectivization.transitionProbabilityValue (g.symm s) (g.symm s') =
        F.symm (Projectivization.transitionProbabilityValue s s')) :=
  Projectivization.exists_common_transitionReparametrization_of_equality_pattern f g
    (transition_equality_pattern_of_preservesClosures pi hpi rho hrho h hh f g he)

/-- Actual factors, both finite-span laws, component orientation, and one
common transition reparametrization. Only the raw join and the reduced local pair relation are assumed. -/
theorem exists_projective_factors_and_common_transitionReparametrization_of_pairDegeneracy
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hdeg : PreservesCoefficientPairDegeneracy pi hpi h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    ∃ f g : (ℙ ℂ H) ≃ (ℙ ℂ K),
      (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
        f p ∈ Projectivization.Subspace.span (f '' s) ↔
          p ∈ Projectivization.Subspace.span s) ∧
      (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
        g p ∈ Projectivization.Subspace.span (g '' s) ↔
          p ∈ Projectivization.Subspace.span s) ∧
      ((∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
       (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) ∧
      ∃ F : Projectivization.TransitionValue ≃ Projectivization.TransitionValue,
      (∀ p p', Projectivization.transitionProbabilityValue (f p) (f p') =
        F (Projectivization.transitionProbabilityValue p p')) ∧
      (∀ q q', Projectivization.transitionProbabilityValue (g q) (g q') =
        F (Projectivization.transitionProbabilityValue q q')) ∧
      (∀ r r', Projectivization.transitionProbabilityValue (f.symm r) (f.symm r') =
        F.symm (Projectivization.transitionProbabilityValue r r')) ∧
      (∀ s s', Projectivization.transitionProbabilityValue (g.symm s) (g.symm s') =
        F.symm (Projectivization.transitionProbabilityValue s s')) := by
  obtain ⟨f, g, hf, hg, he⟩ := exists_projective_equivalences_preserving_finite_span
    pi hpi rho hrho h hj hfamily
  exact ⟨f, g, hf, hg, he,
    exists_common_transitionReparametrization_of_pairDegeneracy
      pi hpi rho hrho h hdeg f g he⟩

/-- Actual factors, both finite-span laws, component orientation, and one
common transition reparametrization. Both raw closures concern the same ambient equivalence. -/
theorem exists_projective_factors_and_common_transitionReparametrization_of_preservesClosures
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    ∃ f g : (ℙ ℂ H) ≃ (ℙ ℂ K),
      (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
        f p ∈ Projectivization.Subspace.span (f '' s) ↔
          p ∈ Projectivization.Subspace.span s) ∧
      (∀ s : Set (ℙ ℂ H), s.Finite → ∀ p : ℙ ℂ H,
        g p ∈ Projectivization.Subspace.span (g '' s) ↔
          p ∈ Projectivization.Subspace.span s) ∧
      ((∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
       (∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) ∧
      ∃ F : Projectivization.TransitionValue ≃ Projectivization.TransitionValue,
      (∀ p p', Projectivization.transitionProbabilityValue (f p) (f p') =
        F (Projectivization.transitionProbabilityValue p p')) ∧
      (∀ q q', Projectivization.transitionProbabilityValue (g q) (g q') =
        F (Projectivization.transitionProbabilityValue q q')) ∧
      (∀ r r', Projectivization.transitionProbabilityValue (f.symm r) (f.symm r') =
        F.symm (Projectivization.transitionProbabilityValue r r')) ∧
      (∀ s s', Projectivization.transitionProbabilityValue (g.symm s) (g.symm s') =
        F.symm (Projectivization.transitionProbabilityValue s s')) := by
  obtain ⟨f, g, hf, hg, he⟩ := exists_projective_equivalences_preserving_finite_span
    pi hpi rho hrho h hh.1 hfamily
  exact ⟨f, g, hf, hg, he,
    exists_common_transitionReparametrization_of_preservesClosures
      pi hpi rho hrho h hh f g he⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
