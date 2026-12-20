/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Commutative.EvaluationFilters
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.StarAlgEquivTransport
import MathlibAnnex.Topology.CompactClosedTopology
import Mathlib.Algebra.Star.StarAlgHom

/-!
# The second closure determines an actual `C₀` algebra

An arbitrary prescribed equivalence of the whole MF carriers which preserves
the raw second closure yields a homeomorphism of the original LCH spaces.
The function-algebra equivalence is literal pullback by its actual inverse.
One-point spaces are handled separately; no ambient compactness is imposed.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ZeroAtInfty

namespace MathlibAnnex.Analysis.CStarAlgebra.CZero

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]

/-- For at least two points, the raw second closure is the genuine closure of
the topology with compact proper closed sets. The singleton raw-empty
exception is deliberately excluded from this identification. -/
theorem meetClosure_eq_compactClosedTopology_closure [Nontrivial X] (E : Set X) :
    meetClosure E = @closure X (MathlibAnnex.Topology.compactClosedTopology (X := X)) E := by
  rw [MathlibAnnex.Topology.closure_compactClosedTopology, meetClosure_eq] <;> rfl

theorem meetClosure_union (E F : Set X) :
    meetClosure (E ∪ F) = meetClosure E ∪ meetClosure F := by
  classical
  by_cases hsub : Subsingleton X
  · letI : Subsingleton X := hsub
    simp only [meetClosure_eq_univ_of_subsingleton, union_self]
  · letI : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    simpa only [meetClosure_eq, MathlibAnnex.Topology.compactClosure] using
      MathlibAnnex.Topology.compactClosure_union E F

theorem image_meetClosure_symm {e : X ≃ Y}
    (he : ∀ E : Set X, e '' meetClosure E = meetClosure (e '' E)) :
    ∀ F : Set Y, e.symm '' meetClosure F = meetClosure (e.symm '' F) := by
  intro F
  have h := congrArg (fun S => e.symm '' S) (he (e.symm '' F))
  simpa only [Equiv.symm_image_image, Equiv.image_symm_image] using h.symm

theorem continuous_of_image_meetClosure (e : X ≃ Y)
    (he : ∀ E : Set X, e '' meetClosure E = meetClosure (e '' E)) :
    Continuous e := by
  classical
  by_cases hsub : Subsingleton X
  · letI : Subsingleton X := hsub
    exact continuous_of_discreteTopology
  · letI : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    letI : Nontrivial Y := ⟨⟨e x, e y, fun h => hxy (e.injective h)⟩⟩
    have hc : MathlibAnnex.Topology.PreservesCompactClosure e := by
      intro E
      simpa only [meetClosure_eq, MathlibAnnex.Topology.compactClosure] using he E
    have hcont := (MathlibAnnex.Topology.homeomorphOfCompactClosure e hc).continuous
    have heq : (MathlibAnnex.Topology.homeomorphOfCompactClosure e hc : X → Y) = e :=
      funext (MathlibAnnex.Topology.homeomorphOfCompactClosure_apply e hc)
    simpa only [heq] using hcont

def homeomorphOfMeetClosure (e : X ≃ Y)
    (he : ∀ E : Set X, e '' meetClosure E = meetClosure (e '' E)) : X ≃ₜ Y where
  toEquiv := e
  continuous_toFun := continuous_of_image_meetClosure e he
  continuous_invFun := continuous_of_image_meetClosure e.symm (image_meetClosure_symm he)

@[simp] theorem homeomorphOfMeetClosure_apply (e : X ≃ Y)
    (he : ∀ E : Set X, e '' meetClosure E = meetClosure (e '' E)) (x : X) :
    homeomorphOfMeetClosure e he x = e x := rfl

@[simp] theorem homeomorphOfMeetClosure_symm_apply (e : X ≃ Y)
    (he : ∀ E : Set X, e '' meetClosure E = meetClosure (e '' E)) (y : Y) :
    (homeomorphOfMeetClosure e he).symm y = e.symm y := rfl

/-- Pullback is nonunital-compatible and is built from cocompact composition;
vanishing at infinity is part of the actual function value, not an extra premise. -/
def pullbackStarAlgEquiv (h : X ≃ₜ Y) : C₀(Y, ℂ) ≃⋆ₐ[ℂ] C₀(X, ℂ) where
  toFun f := f.comp h.toCocompactMap
  invFun f := f.comp h.symm.toCocompactMap
  left_inv f := by
    ext y
    change f (h (h.symm y)) = f y
    rw [h.apply_symm_apply]
  right_inv f := by
    ext x
    change f (h.symm (h x)) = f x
    rw [h.symm_apply_apply]
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pullbackStarAlgEquiv_apply (h : X ≃ₜ Y) (f : C₀(Y, ℂ)) (x : X) :
    pullbackStarAlgEquiv h f x = f (h x) := rfl

@[simp] theorem pullbackStarAlgEquiv_symm_apply (h : X ≃ₜ Y) (f : C₀(X, ℂ)) (y : Y) :
    (pullbackStarAlgEquiv h).symm f y = f (h.symm y) := rfl

theorem norm_pullbackStarAlgEquiv (h : X ≃ₜ Y) (f : C₀(Y, ℂ)) :
    ‖pullbackStarAlgEquiv h f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (norm_le_iff _ (norm_nonneg _)).2
    intro x
    exact norm_apply_le f (h x)
  · apply (norm_le_iff f (norm_nonneg _)).2
    intro y
    have hn := norm_apply_le (pullbackStarAlgEquiv h f) (h.symm y)
    simpa only [pullbackStarAlgEquiv_apply, h.apply_symm_apply] using hn

variable [Nonempty X] [Nonempty Y]

/-- The point map induced by the *given* whole-MF equivalence. -/
def pointEquivOfMaximalFilterEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ)) : X ≃ Y :=
  (pointMaximalFilterEquiv (X := X)).trans
    (h.trans (pointMaximalFilterEquiv (X := Y)).symm)

@[simp] theorem pointEquivOfMaximalFilterEquiv_apply
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ)) (x : X) :
    pointMaximalFilterEquiv (pointEquivOfMaximalFilterEquiv h x) =
      h (pointMaximalFilterEquiv x) := by
  simp only [pointEquivOfMaximalFilterEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem image_pointEquivOfMaximalFilterEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ)) (E : Set X) :
    pointMaximalFilterEquiv '' (pointEquivOfMaximalFilterEquiv h '' E) =
      h '' (pointMaximalFilterEquiv '' E) := by
  simp only [image_image, Function.comp_def, pointEquivOfMaximalFilterEquiv_apply]

theorem pointEquiv_preserves_meetClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S)) :
    ∀ E : Set X, pointEquivOfMaximalFilterEquiv h '' meetClosure E =
      meetClosure (pointEquivOfMaximalFilterEquiv h '' E) := by
  intro E
  apply (pointMaximalFilterEquiv (X := Y)).injective.image_injective
  rw [image_pointEquivOfMaximalFilterEquiv, image_meetClosure_pointMaximalFilterEquiv,
    hmeet, image_meetClosure_pointMaximalFilterEquiv,
    image_pointEquivOfMaximalFilterEquiv]

/-- Recovery of the original LCH topology from second closure alone, with the
same point map and the actual inverse. -/
def pointHomeomorphOfSecondClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S)) : X ≃ₜ Y :=
  homeomorphOfMeetClosure (pointEquivOfMaximalFilterEquiv h)
    (pointEquiv_preserves_meetClosure h hmeet)

/-- The resulting nonunital-compatible complex star-algebra isomorphism is
literal pullback by the inverse of the recovered prescribed point map. -/
def starAlgEquivOfSecondClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S)) :
    C₀(X, ℂ) ≃⋆ₐ[ℂ] C₀(Y, ℂ) :=
  pullbackStarAlgEquiv (pointHomeomorphOfSecondClosure h hmeet).symm

@[simp] theorem starAlgEquivOfSecondClosure_apply
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S))
    (f : C₀(X, ℂ)) (y : Y) :
    starAlgEquivOfSecondClosure h hmeet f y =
      f ((pointEquivOfMaximalFilterEquiv h).symm y) := rfl

@[simp] theorem starAlgEquivOfSecondClosure_symm_apply
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S))
    (f : C₀(Y, ℂ)) (x : X) :
    (starAlgEquivOfSecondClosure h hmeet).symm f x =
      f (pointEquivOfMaximalFilterEquiv h x) := rfl

theorem symm_image_maximalFilter_meetClosure (S :
    Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ))) :
    (pointMaximalFilterEquiv (X := X)).symm ''
        NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      meetClosure ((pointMaximalFilterEquiv (X := X)).symm '' S) := by
  have h := congrArg (fun T => (pointMaximalFilterEquiv (X := X)).symm '' T)
    (image_meetClosure_pointMaximalFilterEquiv
      ((pointMaximalFilterEquiv (X := X)).symm '' S))
  simpa only [Equiv.symm_image_image, Equiv.image_symm_image] using h.symm

/-- Binary-union preservation on the whole actual MF carrier, also for the
one-point exception where every raw closure is the whole carrier. -/
theorem maximalFilter_meetClosure_union
    (E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ))) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) (E ∪ F) =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) E ∪
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) F := by
  apply (pointMaximalFilterEquiv (X := X)).symm.injective.image_injective
  simp only [image_union, symm_image_maximalFilter_meetClosure, meetClosure_union]

theorem norm_starAlgEquivOfSecondClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S))
    (f : C₀(X, ℂ)) : ‖starAlgEquivOfSecondClosure h hmeet f‖ = ‖f‖ :=
  norm_pullbackStarAlgEquiv _ f

/-- The constructed isomorphism realizes the same prescribed filter map on
literal function sets, rather than merely proving object-level isomorphism. -/
theorem image_filter_starAlgEquivOfSecondClosure
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S))
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ)) :
    starAlgEquivOfSecondClosure h hmeet '' (U : Set C₀(X, ℂ)) =
      (h U : Set C₀(Y, ℂ)) := by
  obtain ⟨x, rfl⟩ := (pointMaximalFilterEquiv (X := X)).surjective U
  let e := pointEquivOfMaximalFilterEquiv h
  let T := starAlgEquivOfSecondClosure h hmeet
  have hpoint : h (evaluationFilter x) = evaluationFilter (e x) :=
    (pointEquivOfMaximalFilterEquiv_apply h x).symm
  change T '' (evaluationFilter x : Set C₀(X, ℂ)) =
    (h (evaluationFilter x) : Set C₀(Y, ℂ))
  rw [hpoint]
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    apply (mem_evaluationFilter (e x) (T f)).2
    change ‖T f (e x)‖ = ‖T f‖
    rw [starAlgEquivOfSecondClosure_apply, e.symm_apply_apply,
      norm_starAlgEquivOfSecondClosure]
    exact (mem_evaluationFilter x f).1 hf
  · intro hg
    refine ⟨T.symm g, ?_, T.apply_symm_apply g⟩
    apply (mem_evaluationFilter x (T.symm g)).2
    change ‖T.symm g x‖ = ‖T.symm g‖
    have hn : ‖T.symm g‖ = ‖g‖ := by
      have hn' := norm_starAlgEquivOfSecondClosure h hmeet (T.symm g)
      change ‖T (T.symm g)‖ = ‖T.symm g‖ at hn'
      rw [T.apply_symm_apply] at hn'
      exact hn'.symm
    rw [starAlgEquivOfSecondClosure_symm_apply, hn]
    exact (mem_evaluationFilter (e x) g).1 hg

theorem image_filter_starAlgEquivOfSecondClosure_symm
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ))
    (hmeet : ∀ S,
      h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S))
    (V : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ)) :
    (starAlgEquivOfSecondClosure h hmeet).symm '' (V : Set C₀(Y, ℂ)) =
      (h.symm V : Set C₀(X, ℂ)) := by
  have hforward := image_filter_starAlgEquivOfSecondClosure h hmeet (h.symm V)
  rw [h.apply_symm_apply] at hforward
  change (starAlgEquivOfSecondClosure h hmeet).toEquiv.symm ''
    (V : Set C₀(Y, ℂ)) = (h.symm V : Set C₀(X, ℂ))
  rw [← hforward]
  exact (starAlgEquivOfSecondClosure h hmeet).toEquiv.symm_image_image _

/-- Completeness of the second closure for actual nonzero `C₀` algebras. The
reverse implication uses the existing BJ-induced actual MF equivalence. -/
theorem nonempty_starAlgEquiv_iff_exists_secondClosureEquiv :
    Nonempty (C₀(X, ℂ) ≃⋆ₐ[ℂ] C₀(Y, ℂ)) ↔
      ∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) ≃
          NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(Y, ℂ),
        ∀ S, h '' NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) S =
          NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(Y, ℂ) (h '' S) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨maximalFilterEquivOfStarAlgEquiv e,
      image_meetClosure_maximalFilterEquivOfStarAlgEquiv e⟩
  · rintro ⟨h, hmeet⟩
    exact ⟨starAlgEquivOfSecondClosure h hmeet⟩

end MathlibAnnex.Analysis.CStarAlgebra.CZero
