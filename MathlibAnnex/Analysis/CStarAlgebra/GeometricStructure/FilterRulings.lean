/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/

import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterProjectivization
import MathlibAnnex.Order.Closure.Induced
import MathlibAnnex.Topology.ClosureSpace.Induced
import MathlibAnnex.Topology.ClosureSpace.ProductCoordinates

/-!
# Rulings of actual coefficient-filter components

Only two-point closures are required to stay inside the coefficient family.
The family itself need not be closed under the ambient raw join closure.
Restriction uses the given ambient equivalence and its own inverse.
-/


set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)

private theorem coefficientAlgebraNontrivial
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    Nontrivial A := by
  obtain ⟨a, ha⟩ := hpi.1
  refine ⟨⟨a, 0, ?_⟩⟩
  intro hzero
  apply ha
  rw [hzero, map_zero]

/-- The ambient raw-join closure space, with its required nontriviality
derived from this nonzero irreducible representation. -/
def coefficientAmbientClosureSpace
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    ClosureSpace (NormedSpace.MaximalBirkhoffJamesFilter ℂ A) := by
  letI : Nontrivial A := coefficientAlgebraNontrivial pi hpi
  exact NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A

@[simp]
theorem coefficientAmbientClosureSpace_closure
    (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
    (coefficientAmbientClosureSpace pi hpi).closure S =
      NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A S := rfl

/-- The actual family equipped with its ambient subspace closure. -/
def coefficientFilterClosureSpace :
    ClosureSpace (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :=
  (coefficientAmbientClosureSpace pi hpi).subspace
    (coefficientMaximalBirkhoffJamesFilterFamily pi hpi)

@[simp]
theorem coefficientFilterClosureSpace_closure
    (S : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi)) :
    (coefficientFilterClosureSpace pi hpi).closure S =
      Subtype.val ⁻¹' NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
        (Subtype.val '' S) := rfl

/-- In ambient notation, relative closure is intersection with the family. -/
theorem image_coefficientFilterClosureSpace_closure
    (S : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi)) :
    Subtype.val '' (coefficientFilterClosureSpace pi hpi).closure S =
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi ∩
        NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A (Subtype.val '' S) :=
  ClosureSpace.image_subspace_closure _ _ S

/-- This is a two-point statement, not closedness of the whole family. -/
theorem joinClosure_pair_subset_coefficientFilterFamily
    (U V : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :
    NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A {U.val, V.val} ⊆
      coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
  obtain ⟨x, y, hx, hy, hU⟩ := U.property
  obtain ⟨z, w, hz, hw, hV⟩ := V.property
  rw [← hU, ← hV]
  exact joinClosure_pair_coefficientMaximalBirkhoffJamesFilter_subset_family
    pi hpi x y z w hx hy hz hw

/-- Two-point closedness is identical in the actual family and in the ambient
space because the ambient closure of that pair already lies in the family. -/
theorem isClosed_pair_coefficientFilterClosureSpace_iff
    (U V : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :
    (coefficientFilterClosureSpace pi hpi).IsClosed {U, V} ↔
      (coefficientAmbientClosureSpace pi hpi).IsClosed {U.val, V.val} := by
  rw [ClosureSpace.isClosed_iff_closure_subset,
    ClosureSpace.isClosed_iff_closure_subset]
  constructor
  · intro h W hW
    let Z : coefficientMaximalBirkhoffJamesFilterFamily pi hpi :=
      ⟨W, joinClosure_pair_subset_coefficientFilterFamily pi hpi U V hW⟩
    have hZ : Z ∈ (coefficientFilterClosureSpace pi hpi).closure {U, V} := by
      change W ∈ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
        (Subtype.val '' {U, V})
      simpa only [Set.image_pair, coefficientAmbientClosureSpace_closure] using hW
    rcases (show Z = U ∨ Z = V by simpa only [Set.mem_insert_iff,
      Set.mem_singleton_iff] using h hZ) with hZU | hZV
    · exact Set.mem_insert_iff.2 (Or.inl (congrArg Subtype.val hZU))
    · exact Set.mem_insert_iff.2 (Or.inr
        (Set.mem_singleton_iff.2 (congrArg Subtype.val hZV)))
  · intro h W hW
    have hW' : W.val ∈ (coefficientAmbientClosureSpace pi hpi).closure
        {U.val, V.val} := by
      change W.val ∈ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
        (Subtype.val '' {U, V}) at hW
      simpa only [Set.image_pair, coefficientAmbientClosureSpace_closure] using hW
    rcases (show W.val = U.val ∨ W.val = V.val by simpa only
      [Set.mem_insert_iff, Set.mem_singleton_iff] using h hW') with hWU | hWV
    · exact Set.mem_insert_iff.2 (Or.inl (Subtype.ext hWU))
    · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2 (Subtype.ext hWV)))

theorem linked_coefficientFilterClosureSpace_iff
    (U V : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :
    (coefficientFilterClosureSpace pi hpi).Linked U V ↔
      (coefficientAmbientClosureSpace pi hpi).Linked U.val V.val := by
  unfold ClosureSpace.Linked
  rw [isClosed_pair_coefficientFilterClosureSpace_iff]
  exact or_congr Subtype.ext_iff Iff.rfl

/-- The actual coordinates identify `Linked` with sharing a source or target ray. -/
theorem linked_coefficientFilterProjectivizationEquiv_iff
    (p q : (ℙ ℂ H) × (ℙ ℂ H)) :
    (coefficientFilterClosureSpace pi hpi).Linked
        (coefficientFilterProjectivizationEquiv pi hpi p)
        (coefficientFilterProjectivizationEquiv pi hpi q) ↔
      Prod.SharesCoordinate p q := by
  letI : Nontrivial A := coefficientAlgebraNontrivial pi hpi
  rw [linked_coefficientFilterClosureSpace_iff]
  change (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).Linked
      (coefficientMaximalBirkhoffJamesFilter pi hpi p.1.unitRepresentative p.2.unitRepresentative
        p.1.norm_unitRepresentative p.2.norm_unitRepresentative)
      (coefficientMaximalBirkhoffJamesFilter pi hpi q.1.unitRepresentative q.2.unitRepresentative
        q.1.norm_unitRepresentative q.2.norm_unitRepresentative) ↔ _
  rw [linked_coefficientMaximalBirkhoffJamesFilter_iff_span_eq_or_span_eq]
  change (_ ∨ _) ↔ (p.1 = q.1 ∨ p.2 = q.2)
  rw [Projectivization.span_unitRepresentative_eq_iff,
    Projectivization.span_unitRepresentative_eq_iff]

/-- Maximal linked subsets of a nontrivial component are its actual rows and
columns. The generic product-clique classification is reused unchanged. -/
theorem maximal_isLinkedSet_coefficientFilterClosureSpace_iff
    [Nontrivial (ℙ ℂ H)]
    (T : Set (coefficientMaximalBirkhoffJamesFilterFamily pi hpi)) :
    Maximal (coefficientFilterClosureSpace pi hpi).IsLinkedSet T ↔
      (∃ p : ℙ ℂ H, T = coefficientFilterProjectivizationEquiv pi hpi ''
        ({p} ×ˢ Set.univ)) ∨
      (∃ q : ℙ ℂ H, T = coefficientFilterProjectivizationEquiv pi hpi ''
        (Set.univ ×ˢ {q})) :=
  ClosureSpace.maximal_isLinkedSet_iff_eq_image_singleton_prod_or_prod_singleton
    (coefficientFilterProjectivizationEquiv pi hpi)
    (linked_coefficientFilterProjectivizationEquiv_iff pi hpi) T

/-- A one-ray Hilbert projectivization gives a singleton actual family. -/
theorem subsingleton_coefficientFilterFamily_of_subsingleton_projectivization
    [Subsingleton (ℙ ℂ H)] :
    Subsingleton (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) := by
  refine ⟨fun U V => ?_⟩
  apply (coefficientFilterProjectivizationEquiv pi hpi).symm.injective
  exact Subsingleton.elim _ _

variable {B : Type w} [NonUnitalCStarAlgebra B]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)

/-- Restrict the given ambient equivalence to its exact image family. -/
def coefficientFilterFamilyEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    coefficientMaximalBirkhoffJamesFilterFamily pi hpi ≃
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho where
  toFun U := ⟨h U.val, by rw [← hfamily]; exact ⟨U.val, U.property, rfl⟩⟩
  invFun V := ⟨h.symm V.val, by
    have hV : V.val ∈ h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
      rw [hfamily]
      exact V.property
    obtain ⟨U, hU, heq⟩ := hV
    rw [← heq, h.symm_apply_apply]
    exact hU⟩
  left_inv U := Subtype.ext (h.symm_apply_apply U.val)
  right_inv V := Subtype.ext (h.apply_symm_apply V.val)

@[simp]
theorem coefficientFilterFamilyEquiv_apply_val
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho)
    (U : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :
    (coefficientFilterFamilyEquiv pi hpi rho hrho h hfamily U).val = h U.val := rfl

@[simp]
theorem coefficientFilterFamilyEquiv_symm_apply_val
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho)
    (V : coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    ((coefficientFilterFamilyEquiv pi hpi rho hrho h hfamily).symm V).val =
      h.symm V.val := rfl

/-- Closure preservation restricts to the actual subspaces without any
ambient closedness assumption on either family. -/
def coefficientFilterFamilyHomeomorph
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    ClosureSpace.Homeomorph (coefficientFilterClosureSpace pi hpi)
      (coefficientFilterClosureSpace rho hrho) :=
  ClosureSpace.Homeomorph.ofImageClosure _ _
    (coefficientFilterFamilyEquiv pi hpi rho hrho h hfamily) (by
      intro S
      exact hj.induced
        (e := coefficientFilterFamilyEquiv pi hpi rho hrho h hfamily)
        (f := Subtype.val) (g := Subtype.val) (fun _ => rfl) S)

@[simp]
theorem coefficientFilterFamilyHomeomorph_apply_val
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho)
    (U : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :
    ((coefficientFilterFamilyHomeomorph pi hpi rho hrho h hj hfamily).toEquiv U).val =
      h U.val := rfl

/-- The product/swap alternative is for this component and this same ambient
map. No choice of orientation across other components is asserted. -/
theorem exists_projective_equivalences_or_swapped
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    (∃ f : (ℙ ℂ H) ≃ (ℙ ℂ K), ∃ g : (ℙ ℂ H) ≃ (ℙ ℂ K),
      ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
    (∃ f : (ℙ ℂ H) ≃ (ℙ ℂ K), ∃ g : (ℙ ℂ H) ≃ (ℙ ℂ K),
      ∀ p : (ℙ ℂ H) × (ℙ ℂ H),
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val) := by
  letI : Nontrivial H := nontrivial_of_isNonzero pi hpi.1
  let e := (coefficientFilterFamilyHomeomorph pi hpi rho hrho h hj hfamily).toFiniteHomeomorph
  have he := e.exists_prod_equivalences_or_swapped
    (coefficientFilterProjectivizationEquiv pi hpi)
    (coefficientFilterProjectivizationEquiv rho hrho)
    (linked_coefficientFilterProjectivizationEquiv_iff pi hpi)
    (linked_coefficientFilterProjectivizationEquiv_iff rho hrho)
  rcases he with ⟨f, g, he⟩ | ⟨f, g, he⟩
  · exact Or.inl ⟨f, g, fun p => congrArg Subtype.val (he p)⟩
  · exact Or.inr ⟨f, g, fun p => congrArg Subtype.val (he p)⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
