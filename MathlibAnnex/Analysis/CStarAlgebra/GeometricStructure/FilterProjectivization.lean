/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/

import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterPairs
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitRepresentative

/-!
# Projective coordinates on actual coefficient-filter families

The target of the equivalence is the existing family subtype of maximal
Birkhoff--James filters. All representative independence follows from the
two-ray uniqueness theorem for coefficients on the original algebra.
-/


set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)

/-- A coefficient with unit vectors, viewed in the actual family subtype. -/
def coefficientFilterUnitPoint (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    coefficientMaximalBirkhoffJamesFilterFamily pi hpi :=
  ⟨coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy, x, y, hx, hy, rfl⟩

@[simp]
theorem coefficientFilterUnitPoint_val (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (coefficientFilterUnitPoint pi hpi x y hx hy).val =
      coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy := rfl

theorem coefficientFilterUnitPoint_eq_iff_span_eq_and_span_eq
    (x y z w : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    coefficientFilterUnitPoint pi hpi x y hx hy =
        coefficientFilterUnitPoint pi hpi z w hz hw ↔
      Submodule.span ℂ {x} = Submodule.span ℂ {z} ∧
        Submodule.span ℂ {y} = Submodule.span ℂ {w} := by
  rw [Subtype.ext_iff]
  exact coefficientMaximalBirkhoffJamesFilter_eq_iff_span_eq_and_span_eq
    pi hpi x y z w hx hy hz hw

/-- Nonzero representatives are normalized before constructing a coefficient
filter. No norm or phase choice enters the resulting pair of rays. -/
def coefficientFilterPoint (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    coefficientMaximalBirkhoffJamesFilterFamily pi hpi :=
  coefficientFilterUnitPoint pi hpi ((‖x‖⁻¹ : ℂ) • x) ((‖y‖⁻¹ : ℂ) • y)
    (norm_smul_inv_norm (𝕜 := ℂ) hx) (norm_smul_inv_norm (𝕜 := ℂ) hy)

theorem coefficientFilterPoint_eq_iff_projectivization_eq_and_eq
    (x y z w : H) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    coefficientFilterPoint pi hpi x y hx hy = coefficientFilterPoint pi hpi z w hz hw ↔
      Projectivization.mk ℂ x hx = Projectivization.mk ℂ z hz ∧
        Projectivization.mk ℂ y hy = Projectivization.mk ℂ w hw := by
  rw [coefficientFilterPoint, coefficientFilterPoint,
    coefficientFilterUnitPoint_eq_iff_span_eq_and_span_eq,
    Projectivization.span_normalized x hx, Projectivization.span_normalized z hz,
    Projectivization.span_normalized y hy, Projectivization.span_normalized w hw]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨Projectivization.submodule_injective h₁,
      Projectivization.submodule_injective h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨congrArg Projectivization.submodule h₁,
      congrArg Projectivization.submodule h₂⟩

@[simp]
theorem coefficientFilterPoint_of_norm_eq_one
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    coefficientFilterPoint pi hpi x y
        (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
        (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)) =
      coefficientFilterUnitPoint pi hpi x y hx hy := by
  simp [coefficientFilterPoint, hx, hy]

/-- Independent nonzero rescaling of either vector leaves the actual point unchanged. -/
theorem coefficientFilterPoint_smul
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    coefficientFilterPoint pi hpi (a • x) (b • y) (smul_ne_zero ha hx) (smul_ne_zero hb hy) =
      coefficientFilterPoint pi hpi x y hx hy := by
  apply (coefficientFilterPoint_eq_iff_projectivization_eq_and_eq
    pi hpi _ _ _ _ _ _ _ _).2
  exact ⟨(Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, rfl⟩,
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨b, rfl⟩⟩

/-- Forward coordinates with an explicit proof of membership in the actual family. -/
def coefficientFilterProjectivizationMap (p : (ℙ ℂ H) × (ℙ ℂ H)) :
    coefficientMaximalBirkhoffJamesFilterFamily pi hpi :=
  coefficientFilterUnitPoint pi hpi p.1.unitRepresentative p.2.unitRepresentative
    p.1.norm_unitRepresentative p.2.norm_unitRepresentative

theorem coefficientFilterProjectivizationMap_mk_of_norm_eq_one
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    coefficientFilterProjectivizationMap pi hpi
        (Projectivization.mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)),
          Projectivization.mk ℂ y (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))) =
      coefficientFilterUnitPoint pi hpi x y hx hy := by
  apply (coefficientFilterUnitPoint_eq_iff_span_eq_and_span_eq
    pi hpi _ _ _ _ _ _ _ _).2
  constructor <;> simp only [Projectivization.span_unitRepresentative,
    Projectivization.submodule_mk]

theorem coefficientFilterProjectivizationMap_injective :
    Function.Injective (coefficientFilterProjectivizationMap pi hpi) := by
  intro p q h
  have hlines := (coefficientFilterUnitPoint_eq_iff_span_eq_and_span_eq
    pi hpi _ _ _ _ _ _ _ _).1 h
  exact Prod.ext
    ((Projectivization.span_unitRepresentative_eq_iff p.1 q.1).1 hlines.1)
    ((Projectivization.span_unitRepresentative_eq_iff p.2 q.2).1 hlines.2)

theorem coefficientFilterProjectivizationMap_surjective :
    Function.Surjective (coefficientFilterProjectivizationMap pi hpi) := by
  rintro ⟨U, x, y, hx, hy, hU⟩
  refine ⟨(Projectivization.mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)),
      Projectivization.mk ℂ y (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))), ?_⟩
  rw [coefficientFilterProjectivizationMap_mk_of_norm_eq_one pi hpi x y hx hy]
  exact Subtype.ext hU

/-- Actual projective-pair coordinates on an irreducible coefficient-filter family. -/
def coefficientFilterProjectivizationEquiv :
    ((ℙ ℂ H) × (ℙ ℂ H)) ≃ coefficientMaximalBirkhoffJamesFilterFamily pi hpi :=
  Equiv.ofBijective (coefficientFilterProjectivizationMap pi hpi)
    ⟨coefficientFilterProjectivizationMap_injective pi hpi,
      coefficientFilterProjectivizationMap_surjective pi hpi⟩

@[simp]
theorem coefficientFilterProjectivizationEquiv_apply (p : (ℙ ℂ H) × (ℙ ℂ H)) :
    coefficientFilterProjectivizationEquiv pi hpi p =
      coefficientFilterProjectivizationMap pi hpi p := rfl

@[simp]
theorem coefficientFilterProjectivizationEquiv_mk_of_norm_eq_one
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    coefficientFilterProjectivizationEquiv pi hpi
        (Projectivization.mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)),
          Projectivization.mk ℂ y (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))) =
      coefficientFilterUnitPoint pi hpi x y hx hy :=
  coefficientFilterProjectivizationMap_mk_of_norm_eq_one pi hpi x y hx hy

@[simp]
theorem coefficientFilterProjectivizationEquiv_mk
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    coefficientFilterProjectivizationEquiv pi hpi
        (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy) =
      coefficientFilterPoint pi hpi x y hx hy := by
  apply (coefficientFilterUnitPoint_eq_iff_span_eq_and_span_eq
    pi hpi _ _ _ _ _ _ _ _).2
  constructor <;> simp only [Projectivization.span_unitRepresentative,
    Projectivization.submodule_mk, Projectivization.span_normalized x hx,
    Projectivization.span_normalized y hy]

@[simp]
theorem coefficientFilterProjectivizationEquiv_symm_coefficient
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (coefficientFilterProjectivizationEquiv pi hpi).symm
        (coefficientFilterUnitPoint pi hpi x y hx hy) =
      (Projectivization.mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)),
        Projectivization.mk ℂ y (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))) := by
  apply (coefficientFilterProjectivizationEquiv pi hpi).injective
  rw [Equiv.apply_symm_apply, coefficientFilterProjectivizationEquiv_mk_of_norm_eq_one]

@[simp]
theorem coefficientFilterProjectivizationEquiv_symm_point
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    (coefficientFilterProjectivizationEquiv pi hpi).symm
        (coefficientFilterPoint pi hpi x y hx hy) =
      (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy) := by
  apply (coefficientFilterProjectivizationEquiv pi hpi).injective
  rw [Equiv.apply_symm_apply, coefficientFilterProjectivizationEquiv_mk]

@[simp]
theorem coefficientFilterProjectivizationEquiv_symm_fst
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((coefficientFilterProjectivizationEquiv pi hpi).symm
      (coefficientFilterPoint pi hpi x y hx hy)).1 = Projectivization.mk ℂ x hx :=
  congrArg Prod.fst (coefficientFilterProjectivizationEquiv_symm_point pi hpi x y hx hy)

@[simp]
theorem coefficientFilterProjectivizationEquiv_symm_snd
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((coefficientFilterProjectivizationEquiv pi hpi).symm
      (coefficientFilterPoint pi hpi x y hx hy)).2 = Projectivization.mk ℂ y hy :=
  congrArg Prod.snd (coefficientFilterProjectivizationEquiv_symm_point pi hpi x y hx hy)

/-- The coordinate image is the entire existing graph component support. -/
theorem range_coefficientFilterProjectivizationEquiv_val_eq_component_support
    (p : (ℙ ℂ H) × (ℙ ℂ H)) :
    Set.range (fun q => (coefficientFilterProjectivizationEquiv pi hpi q).val) =
      ((NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A).pairAdjacencyGraph.connectedComponentMk (coefficientFilterProjectivizationEquiv pi hpi p).val).supp := by
  change Set.range (fun q => (coefficientFilterProjectivizationEquiv pi hpi q).val) =
    ((NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A).pairAdjacencyGraph.connectedComponentMk (coefficientMaximalBirkhoffJamesFilter pi hpi
        p.1.unitRepresentative p.2.unitRepresentative
        p.1.norm_unitRepresentative p.2.norm_unitRepresentative)).supp
  rw [connectedComponent_pairAdjacencyGraph_coefficientMaximalBirkhoffJamesFilter_supp_eq_family]
  ext U
  constructor
  · rintro ⟨q, rfl⟩
    exact (coefficientFilterProjectivizationEquiv pi hpi q).property
  · intro hU
    obtain ⟨q, hq⟩ := (coefficientFilterProjectivizationEquiv pi hpi).surjective ⟨U, hU⟩
    exact ⟨q, congrArg Subtype.val hq⟩

/-- The two inverse identities are the identities of the actual equivalence. -/
theorem coefficientFilterProjectivizationEquiv_inverse_identities :
    (∀ p, (coefficientFilterProjectivizationEquiv pi hpi).symm
      (coefficientFilterProjectivizationEquiv pi hpi p) = p) ∧
    (∀ U, coefficientFilterProjectivizationEquiv pi hpi
      ((coefficientFilterProjectivizationEquiv pi hpi).symm U) = U) :=
  ⟨(coefficientFilterProjectivizationEquiv pi hpi).symm_apply_apply,
    (coefficientFilterProjectivizationEquiv pi hpi).apply_symm_apply⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
