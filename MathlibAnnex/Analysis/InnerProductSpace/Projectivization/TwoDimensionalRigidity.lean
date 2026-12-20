/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.SphereReparametrization
public import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionReparametrization
public import Mathlib.LinearAlgebra.Projectivization.Subspace

/-! # Rigidity on an actual complex projective line
The numerical reparametrization is the identity, without continuity. Restriction
to two-dimensional subspaces uses the literal image of the prescribed map.
Neither ambient Hilbert space is assumed finite-dimensional. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-- Affine change from transition values to sphere inner-product values. -/
def transitionValueSphereEquiv : TransitionValue ≃ Set.Icc (-1 : ℝ) 1 where
  toFun t := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun s := ⟨(1 + (s : ℝ)) / 2, by constructor <;> linarith [s.property.1, s.property.2]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv s := by apply Subtype.ext; dsimp; ring

private def sphereScalar (f : TransitionValue ≃ TransitionValue) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (-1 : ℝ) 1 then
    (transitionValueSphereEquiv (f (transitionValueSphereEquiv.symm ⟨s, hs⟩)) : ℝ)
  else s

private theorem sphereScalar_of_mem (f : TransitionValue ≃ TransitionValue)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereScalar f s =
      2 * (f (transitionValueSphereEquiv.symm ⟨s, hs⟩) : ℝ) - 1 := by
  simp only [sphereScalar, dif_pos hs]
  rfl

/-- CP1 rigidity, including its own Bloch, endpoint, rational and sign proofs. -/
theorem transitionReparametrization_eq_refl_complexPlane2
    (u : ℙ ℂ ComplexPlane2 ≃ ℙ ℂ ComplexPlane2)
    (f : TransitionValue ≃ TransitionValue)
    (hf : ∀ p q, transitionProbabilityValue (u p) (u q) =
      f (transitionProbabilityValue p q)) : f = Equiv.refl TransitionValue := by
  let F : BlochSphere ≃ BlochSphere := (blochEquiv.symm.trans u).trans blochEquiv
  have hgrange : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      sphereScalar f s ∈ Set.Icc (-1 : ℝ) 1 := by
    intro s hs
    simp only [sphereScalar, dif_pos hs]
    exact (transitionValueSphereEquiv (f (transitionValueSphereEquiv.symm ⟨s, hs⟩))).property
  have hginj : Set.InjOn (sphereScalar f) (Set.Icc (-1 : ℝ) 1) := by
    intro s hs t ht hst
    simp only [sphereScalar, dif_pos hs, dif_pos ht] at hst
    have hsub := Subtype.ext hst
    have he := transitionValueSphereEquiv.symm.injective
      (f.injective (transitionValueSphereEquiv.injective hsub))
    exact congrArg Subtype.val he
  have hF : ∀ p q, BlochSphere.dot (F p) (F q) =
      sphereScalar f (BlochSphere.dot p q) := by
    intro p q
    have harg : transitionProbabilityValue (rayOfBloch p) (rayOfBloch q) =
        transitionValueSphereEquiv.symm
          ⟨BlochSphere.dot p q, BlochSphere.dot_mem_Icc p q⟩ := by
      apply Subtype.ext
      change transitionProbability (rayOfBloch p) (rayOfBloch q) =
        (1 + BlochSphere.dot p q) / 2
      rw [transitionProbability_eq_bloch_dot, bloch_rayOfBloch, bloch_rayOfBloch]
    have hh := congrArg Subtype.val (hf (rayOfBloch p) (rayOfBloch q))
    rw [harg] at hh
    change transitionProbability (u (rayOfBloch p)) (u (rayOfBloch q)) = _ at hh
    rw [transitionProbability_eq_bloch_dot] at hh
    change (1 + BlochSphere.dot (F p) (F q)) / 2 = _ at hh
    rw [sphereScalar_of_mem f _ (BlochSphere.dot_mem_Icc p q)]
    linarith
  have hg := BlochSphere.eq_id_of_reparametrization F (sphereScalar f) hgrange hginj hF
  apply Equiv.ext
  intro t
  apply Subtype.ext
  have hs : 2 * (t : ℝ) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [t.property.1, t.property.2]
  have hh := hg (2 * (t : ℝ) - 1) hs
  rw [sphereScalar_of_mem f _ hs] at hh
  have he : transitionValueSphereEquiv.symm ⟨2 * (t : ℝ) - 1, hs⟩ = t := by
    apply Subtype.ext
    change (1 + (2 * (t : ℝ) - 1)) / 2 = (t : ℝ)
    ring
  rw [he] at hh
  change (f t : ℝ) = (t : ℝ)
  linarith

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Two-dimensional rigidity with independent universes. -/
theorem transitionReparametrization_eq_refl_of_finrank_eq_two
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (hH : Module.finrank ℂ H = 2) (hK : Module.finrank ℂ K = 2)
    (u : ℙ ℂ H ≃ ℙ ℂ K) (f : TransitionValue ≃ TransitionValue)
    (hf : ∀ p q, transitionProbabilityValue (u p) (u q) =
      f (transitionProbabilityValue p q)) : f = Equiv.refl TransitionValue := by
  let bH : OrthonormalBasis (Fin 2) ℂ H := (stdOrthonormalBasis ℂ H).reindex (finCongr hH)
  let bK : OrthonormalBasis (Fin 2) ℂ K := (stdOrthonormalBasis ℂ K).reindex (finCongr hK)
  let eH := ofLinearIsometryEquiv bH.repr
  let eK := ofLinearIsometryEquiv bK.repr
  let u₂ : ℙ ℂ ComplexPlane2 ≃ ℙ ℂ ComplexPlane2 := (eH.symm.trans u).trans eK
  apply transitionReparametrization_eq_refl_complexPlane2 u₂ f
  intro p q
  have hsrc : transitionProbabilityValue (eH.symm p) (eH.symm q) =
      transitionProbabilityValue p q := by
    apply Subtype.ext
    have hh := transitionProbability_ofLinearIsometryEquiv bH.repr (eH.symm p) (eH.symm q)
    simpa only [eH, Equiv.apply_symm_apply, coe_transitionProbabilityValue] using hh.symm
  have htgt : transitionProbabilityValue (eK (u (eH.symm p))) (eK (u (eH.symm q))) =
      transitionProbabilityValue (u (eH.symm p)) (u (eH.symm q)) :=
    Subtype.ext (transitionProbability_ofLinearIsometryEquiv bK.repr _ _)
  change transitionProbabilityValue (eK (u (eH.symm p))) (eK (u (eH.symm q))) = _
  rw [htgt, hf, hsrc]

/-- The projectivization of a subspace as the actual subtype of ambient rays. -/
def submoduleProjectivizationEquiv (P : Submodule ℂ H) :
    ℙ ℂ P ≃ {p : ℙ ℂ H // p ∈ P.projectivization} :=
  Equiv.ofBijective
    (fun p => ⟨map P.subtype P.subtype_injective p, by
      induction p using Projectivization.ind with | h x hx =>
      rw [map_mk, Submodule.mk_mem_projectivization_iff]
      exact x.property⟩)
    ⟨by
      intro p q hpq
      exact (map_injective P.subtype P.subtype_injective) (congrArg Subtype.val hpq), by
      intro p
      have hp : p.val.rep ∈ P := by
        have hm := p.property
        rw [← p.val.mk_rep, Submodule.mk_mem_projectivization_iff] at hm
        exact hm
      let x : P := ⟨p.val.rep, hp⟩
      have hx : x ≠ 0 := fun h => p.val.rep_nonzero (congrArg Subtype.val h)
      refine ⟨mk ℂ x hx, ?_⟩
      apply Subtype.ext
      change map P.subtype P.subtype_injective (mk ℂ x hx) = p.val
      rw [map_mk]
      exact p.val.mk_rep⟩

private def subspaceImageEquiv (P : Submodule ℂ H) (Q : Submodule ℂ K)
    (u : ℙ ℂ H ≃ ℙ ℂ K)
    (himage : u '' (P.projectivization : Set (ℙ ℂ H)) = Q.projectivization) :
    {p : ℙ ℂ H // p ∈ P.projectivization} ≃ {q : ℙ ℂ K // q ∈ Q.projectivization} where
  toFun p := ⟨u p.val, by
    change u p.val ∈ (Q.projectivization : Set (ℙ ℂ K))
    rw [← himage]
    exact ⟨p.val, p.property, rfl⟩⟩
  invFun q := ⟨u.symm q.val, by
    have hq : q.val ∈ (Q.projectivization : Set (ℙ ℂ K)) := q.property
    rw [← himage] at hq
    obtain ⟨p, hp, hpu⟩ := hq
    simpa only [← hpu, u.symm_apply_apply] using! hp⟩
  left_inv p := by apply Subtype.ext; exact u.symm_apply_apply p.val
  right_inv q := by apply Subtype.ext; exact u.apply_symm_apply q.val

/-- Restriction to a prescribed image projective subspace. Both directions
are induced by exactly `u` and `u.symm`. -/
@[no_expose] def projectiveSubspaceRestriction (P : Submodule ℂ H) (Q : Submodule ℂ K)
    (u : ℙ ℂ H ≃ ℙ ℂ K)
    (himage : u '' (P.projectivization : Set (ℙ ℂ H)) = Q.projectivization) :
    ℙ ℂ P ≃ ℙ ℂ Q :=
  ((submoduleProjectivizationEquiv P).trans (subspaceImageEquiv P Q u himage)).trans
    (submoduleProjectivizationEquiv Q).symm

theorem projectiveSubspaceRestriction_apply (P : Submodule ℂ H) (Q : Submodule ℂ K)
    (u : ℙ ℂ H ≃ ℙ ℂ K)
    (himage : u '' (P.projectivization : Set (ℙ ℂ H)) = Q.projectivization)
    (p : ℙ ℂ P) :
    map Q.subtype Subtype.val_injective (projectiveSubspaceRestriction P Q u himage p) =
      u (map P.subtype Subtype.val_injective p) := by
  exact congrArg Subtype.val ((submoduleProjectivizationEquiv Q).apply_symm_apply
    (subspaceImageEquiv P Q u himage (submoduleProjectivizationEquiv P p)))

theorem projectiveSubspaceRestriction_symm_apply (P : Submodule ℂ H) (Q : Submodule ℂ K)
    (u : ℙ ℂ H ≃ ℙ ℂ K)
    (himage : u '' (P.projectivization : Set (ℙ ℂ H)) = Q.projectivization)
    (q : ℙ ℂ Q) :
    map P.subtype Subtype.val_injective ((projectiveSubspaceRestriction P Q u himage).symm q) =
      u.symm (map Q.subtype Subtype.val_injective q) := by
  apply u.injective
  rw [u.apply_symm_apply]
  have hh := projectiveSubspaceRestriction_apply P Q u himage
    ((projectiveSubspaceRestriction P Q u himage).symm q)
  rw [Equiv.apply_symm_apply] at hh
  exact hh.symm

/-- Finiteness is derived locally for the selected two-dimensional subspaces. -/
theorem transitionReparametrization_eq_refl_of_image_projectiveLine
    (P : Submodule ℂ H) (Q : Submodule ℂ K)
    (hP : Module.finrank ℂ P = 2) (hQ : Module.finrank ℂ Q = 2)
    (u : ℙ ℂ H ≃ ℙ ℂ K)
    (himage : u '' (P.projectivization : Set (ℙ ℂ H)) = Q.projectivization)
    (f : TransitionValue ≃ TransitionValue)
    (hf : ∀ p q, transitionProbabilityValue (u p) (u q) =
      f (transitionProbabilityValue p q)) : f = Equiv.refl TransitionValue := by
  let : FiniteDimensional ℂ P := Module.finite_of_finrank_pos (by omega)
  let : FiniteDimensional ℂ Q := Module.finite_of_finrank_pos (by omega)
  let e := projectiveSubspaceRestriction P Q u himage
  apply transitionReparametrization_eq_refl_of_finrank_eq_two hP hQ e f
  intro p q
  have hPval : transitionProbabilityValue (map P.subtype Subtype.val_injective p)
      (map P.subtype Subtype.val_injective q) = transitionProbabilityValue p q :=
    Subtype.ext (transitionProbability_map P.subtypeₗᵢ p q)
  have hQval : transitionProbabilityValue (map Q.subtype Subtype.val_injective (e p))
      (map Q.subtype Subtype.val_injective (e q)) = transitionProbabilityValue (e p) (e q) :=
    Subtype.ext (transitionProbability_map Q.subtypeₗᵢ (e p) (e q))
  rw [← hQval, ← hPval]
  change transitionProbabilityValue
    (map Q.subtype Subtype.val_injective (projectiveSubspaceRestriction P Q u himage p))
    (map Q.subtype Subtype.val_injective (projectiveSubspaceRestriction P Q u himage q)) = _
  rw [projectiveSubspaceRestriction_apply, projectiveSubspaceRestriction_apply]
  exact hf _ _

private theorem projectivization_span_pair (p q : ℙ ℂ H) :
    (Submodule.span ℂ {p.rep, q.rep}).projectivization = Subspace.span {p, q} := by
  apply le_antisymm
  · intro r hr
    have hrep : r.rep ∈ Submodule.span ℂ {p.rep, q.rep} := by
      have hm := hr
      rw [← r.mk_rep, Submodule.mk_mem_projectivization_iff] at hm
      exact hm
    have hle : Submodule.span ℂ {p.rep, q.rep} ≤ Subspace.submodule (Subspace.span {p, q}) := by
      apply Submodule.span_le.mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · change p.rep ∈ Subspace.submodule (Subspace.span {p, q})
        rw [Subspace.mem_submodule_iff _ p.rep_nonzero, p.mk_rep]
        exact Subspace.subset_span _ (by simp)
      · have hxq : x = q.rep := Set.mem_singleton_iff.mp hx
        subst x
        change q.rep ∈ Subspace.submodule (Subspace.span {p, q})
        rw [Subspace.mem_submodule_iff _ q.rep_nonzero, q.mk_rep]
        exact Subspace.subset_span _ (by simp)
    have hm := hle hrep
    rw [Subspace.mem_submodule_iff _ r.rep_nonzero, r.mk_rep] at hm
    exact hm
  · apply Subspace.span_le_subspace_iff.mpr
    intro r hr
    rcases Set.mem_insert_iff.mp hr with hrp | hr
    · subst r
      change p ∈ (Submodule.span ℂ {p.rep, q.rep}).projectivization
      conv_rhs => rw [← p.mk_rep]
      rw [Submodule.mk_mem_projectivization_iff]
      exact Submodule.subset_span (by simp)
    · have hrq : r = q := Set.mem_singleton_iff.mp hr
      subst r
      change q ∈ (Submodule.span ℂ {p.rep, q.rep}).projectivization
      conv_rhs => rw [← q.mk_rep]
      rw [Submodule.mk_mem_projectivization_iff]
      exact Submodule.subset_span (by simp)

private theorem finrank_span_representatives_pair {p q : ℙ ℂ H} (hpq : p ≠ q) :
    Module.finrank ℂ (Submodule.span ℂ {p.rep, q.rep}) = 2 := by
  have hlin := (linearIndependent_pair_iff_ne (D := p) (D' := q)).mpr hpq
  rw [← Matrix.range_cons_cons_empty p.rep q.rep ![]]
  simpa using finrank_span_eq_card hlin

/-- Finite projective incidence supplies an actual two-dimensional line and
its actual image. The ambient spaces may be infinite-dimensional. -/
theorem transitionReparametrization_eq_refl_of_finite_span
    [Nontrivial (ℙ ℂ H)]
    (u : ℙ ℂ H ≃ ℙ ℂ K) (f : TransitionValue ≃ TransitionValue)
    (hf : ∀ p q, transitionProbabilityValue (u p) (u q) =
      f (transitionProbabilityValue p q))
    (hspan : ∀ (T : Set (ℙ ℂ H)), T.Finite → ∀ p,
      p ∈ Subspace.span T ↔ u p ∈ Subspace.span (u '' T)) :
    f = Equiv.refl TransitionValue := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (ℙ ℂ H)
  let P : Submodule ℂ H := Submodule.span ℂ {p.rep, q.rep}
  let Q : Submodule ℂ K := Submodule.span ℂ {(u p).rep, (u q).rep}
  have hP : Module.finrank ℂ P = 2 := finrank_span_representatives_pair hpq
  have hQ : Module.finrank ℂ Q = 2 := finrank_span_representatives_pair (u.injective.ne hpq)
  have hPproj : P.projectivization = Subspace.span {p, q} := projectivization_span_pair p q
  have hQproj : Q.projectivization = Subspace.span {u p, u q} := projectivization_span_pair (u p) (u q)
  have himage : u '' (P.projectivization : Set (ℙ ℂ H)) = Q.projectivization := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : s ∈ Subspace.span {p, q} := by simpa only [hPproj] using! hs
      have hh := (hspan {p, q} ((Set.finite_singleton q).insert p) s).mp hs'
      simpa only [Set.image_pair, ← hQproj] using! hh
    · intro hr
      refine ⟨u.symm r, ?_, u.apply_symm_apply r⟩
      have hr' : u (u.symm r) ∈ Subspace.span (u '' {p, q}) := by
        simpa only [u.apply_symm_apply, Set.image_pair, ← hQproj] using! hr
      have hh := (hspan {p, q} ((Set.finite_singleton q).insert p) (u.symm r)).mpr hr'
      simpa only [← hPproj] using! hh
  exact transitionReparametrization_eq_refl_of_image_projectiveLine P Q hP hQ u himage f hf

/-- Numerical transition preservation follows from the equality pattern's
common reparametrization and finite projective incidence. -/
theorem transitionProbability_eq_of_reparametrization_of_finite_span
    [Nontrivial (ℙ ℂ H)]
    (u : ℙ ℂ H ≃ ℙ ℂ K) (f : TransitionValue ≃ TransitionValue)
    (hf : ∀ p q, transitionProbabilityValue (u p) (u q) =
      f (transitionProbabilityValue p q))
    (hspan : ∀ (T : Set (ℙ ℂ H)), T.Finite → ∀ p,
      p ∈ Subspace.span T ↔ u p ∈ Subspace.span (u '' T)) :
    ∀ p q, transitionProbability (u p) (u q) = transitionProbability p q := by
  have he := transitionReparametrization_eq_refl_of_finite_span u f hf hspan
  intro p q
  have hh := congrArg Subtype.val (hf p q)
  simpa only [he, Equiv.refl_apply, coe_transitionProbabilityValue] using hh

end Projectivization
