/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientLocalForm
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMixedTypes
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CyclicFilterComponents
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TwoDimensionalRigidity

/-!
# Same-map local form and coefficient-kernel transport

The fixed suppliers are proved from the original raw closure hypotheses.
The proof uses actual coefficient projective coordinates, product/swap,
finite-span preservation, common transition reparametrization, CP1 rigidity,
general Wigner realization, and the finite coefficient mixed-type obstruction.
The target in the second supplier is an actual cyclic representation selected
from an extreme functional of the target algebra.

No theorem in this file assumes a local-form datum or a Wigner realization as
an additional hypothesis in either of the two fixed public suppliers.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z

section LocalForm

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type w} {K : Type z}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
  (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
  (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
    NormedSpace.MaximalBirkhoffJamesFilter ℂ B)

/-- Numerical transition preservation and the actual coordinate action give
same-type realizations. This intermediate core is kept distinct from the
original-hypothesis suppliers below. Singleton components use two complex-linear
isometries; nontrivial components rule out both mixed types in either orientation. -/
theorem hasCoefficientLocalForm_of_projective_factors
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (f g : ℙ ℂ H ≃ ℙ ℂ K)
    (hf : ∀ p q, Projectivization.transitionProbability (f p) (f q) =
      Projectivization.transitionProbability p q)
    (hg : ∀ p q, Projectivization.transitionProbability (g p) (g q) =
      Projectivization.transitionProbability p q)
    (hp : (∀ p : ℙ ℂ H × ℙ ℂ H,
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val) ∨
      (∀ p : ℙ ℂ H × ℙ ℂ H,
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)) :
    HasCoefficientLocalForm pi hpi rho hrho h := by
  classical
  cases subsingleton_or_nontrivial (ℙ ℂ H) with
  | inl hsingle =>
    letI := hsingle
    obtain ⟨U, hU⟩ :=
      Projectivization.exists_linearIsometryEquiv_of_subsingleton_projectivization f hf
    obtain ⟨V, hV⟩ :=
      Projectivization.exists_linearIsometryEquiv_of_subsingleton_projectivization g hg
    rcases hp with hp | hp
    · exact Or.inl ⟨U, V, Or.inl
        (coefficientMaximalBirkhoffJamesFilter_action_of_projective_action
          pi hpi rho hrho h f g U V hU hV hp)⟩
    · exact Or.inl ⟨V, U, Or.inr
        (coefficientMaximalBirkhoffJamesFilter_action_of_projective_action_swapped
          pi hpi rho hrho h f g U V hU hV hp)⟩
  | inr hnontrivial =>
    letI := hnontrivial
    obtain ⟨e, he⟩ :=
      Projectivization.exists_orthonormal_pair_of_nontrivial_projectivization (H := H)
    rcases Projectivization.exists_linearIsometryEquiv_or_conjLinearIsometryEquiv f hf with
      ⟨U, hU⟩ | ⟨U, hU⟩
    · rcases Projectivization.exists_linearIsometryEquiv_or_conjLinearIsometryEquiv g hg with
        ⟨V, hV⟩ | ⟨V, hV⟩
      · rcases hp with hp | hp
        · exact Or.inl ⟨U, V, Or.inl
            (coefficientMaximalBirkhoffJamesFilter_action_of_projective_action
              pi hpi rho hrho h f g U V hU hV hp)⟩
        · exact Or.inl ⟨V, U, Or.inr
            (coefficientMaximalBirkhoffJamesFilter_action_of_projective_action_swapped
              pi hpi rho hrho h f g U V hU hV hp)⟩
      · exfalso
        rcases hp with hp | hp
        · exact not_linear_conj_coefficientFilterPoint_action
            pi hpi rho hrho h hj e he U V
            (coefficientFilterPoint_action_of_projective_action
              pi hpi rho hrho h f g U V hU hV hp)
        · exact not_conj_linear_coefficientFilterPoint_action_swapped
            pi hpi rho hrho h hj e he V U
            (coefficientFilterPoint_action_of_projective_action_swapped
              pi hpi rho hrho h f g U V hU hV hp)
    · rcases Projectivization.exists_linearIsometryEquiv_or_conjLinearIsometryEquiv g hg with
        ⟨V, hV⟩ | ⟨V, hV⟩
      · exfalso
        rcases hp with hp | hp
        · exact not_conj_linear_coefficientFilterPoint_action
            pi hpi rho hrho h hj e he U V
            (coefficientFilterPoint_action_of_projective_action
              pi hpi rho hrho h f g U V hU hV hp)
        · exact not_linear_conj_coefficientFilterPoint_action_swapped
            pi hpi rho hrho h hj e he V U
            (coefficientFilterPoint_action_of_projective_action_swapped
              pi hpi rho hrho h f g U V hU hV hp)
      · rcases hp with hp | hp
        · exact Or.inr ⟨U, V, Or.inl
            (coefficientMaximalBirkhoffJamesFilter_action_of_projective_action
              pi hpi rho hrho h f g U V hU hV hp)⟩
        · exact Or.inr ⟨V, U, Or.inr
            (coefficientMaximalBirkhoffJamesFilter_action_of_projective_action_swapped
              pi hpi rho hrho h f g U V hU hV hp)⟩

/-- The local form already follows from raw join preservation together with
local pair degeneracy on this actual family. No full meet-homeomorphism is
silently added to this reduced supplier. -/
theorem hasCoefficientLocalForm_of_pairDegeneracy_of_image_family_eq
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hdeg : PreservesCoefficientPairDegeneracy pi hpi h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    HasCoefficientLocalForm pi hpi rho hrho h := by
  obtain ⟨f, g, hfspan, hgspan, hp, F, hf, hg, hfinv, hginv⟩ :=
    exists_projective_factors_and_common_transitionReparametrization_of_pairDegeneracy
      pi hpi rho hrho h hj hdeg hfamily
  apply hasCoefficientLocalForm_of_projective_factors pi hpi rho hrho h hj f g
  · cases subsingleton_or_nontrivial (ℙ ℂ H) with
    | inl hs =>
      letI := hs
      intro p q
      rw [Subsingleton.elim p q]
      simp only [Projectivization.transitionProbability_self]
    | inr hn =>
      letI := hn
      exact Projectivization.transitionProbability_eq_of_reparametrization_of_finite_span
        f F hf (fun s hs p => (hfspan s hs p).symm)
  · cases subsingleton_or_nontrivial (ℙ ℂ H) with
    | inl hs =>
      letI := hs
      intro p q
      rw [Subsingleton.elim p q]
      simp only [Projectivization.transitionProbability_self]
    | inr hn =>
      letI := hn
      exact Projectivization.transitionProbability_eq_of_reparametrization_of_finite_span
        g F hg (fun s hs p => (hgspan s hs p).symm)
  · exact hp

/-- Same-type local form from the original two-closure hypotheses. -/
theorem hasCoefficientLocalForm_of_preservesClosures_of_image_family_eq
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    HasCoefficientLocalForm pi hpi rho hrho h := by
  obtain ⟨f, g, hfspan, hgspan, hp, F, hf, hg, hfinv, hginv⟩ :=
    exists_projective_factors_and_common_transitionReparametrization_of_preservesClosures
      pi hpi rho hrho h hh hfamily
  apply hasCoefficientLocalForm_of_projective_factors pi hpi rho hrho h hh.1 f g
  · cases subsingleton_or_nontrivial (ℙ ℂ H) with
    | inl hs =>
      letI := hs
      intro p q
      rw [Subsingleton.elim p q]
      simp only [Projectivization.transitionProbability_self]
    | inr hn =>
      letI := hn
      exact Projectivization.transitionProbability_eq_of_reparametrization_of_finite_span
        f F hf (fun s hs p => (hfspan s hs p).symm)
  · cases subsingleton_or_nontrivial (ℙ ℂ H) with
    | inl hs =>
      letI := hs
      intro p q
      rw [Subsingleton.elim p q]
      simp only [Projectivization.transitionProbability_self]
    | inr hn =>
      letI := hn
      exact Projectivization.transitionProbability_eq_of_reparametrization_of_finite_span
        g F hg (fun s hs p => (hgspan s hs p).symm)
  · exact hp

/-- Reduced transport supplier for raw join and local pair degeneracy. -/
theorem nonempty_coefficientKernelTransport_of_pairDegeneracy_of_image_family_eq
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hdeg : PreservesCoefficientPairDegeneracy pi hpi h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    Nonempty (CoefficientKernelTransport pi hpi rho hrho h) :=
  HasCoefficientLocalForm.nonempty_coefficientKernelTransport pi hpi rho hrho h
    (hasCoefficientLocalForm_of_pairDegeneracy_of_image_family_eq
      pi hpi rho hrho h hj hdeg hfamily)

end LocalForm

/-- Fixed B supplier: an actual image family and both raw closure identities
produce the shared operator datum for the same prescribed equivalence. -/
theorem nonempty_coefficientKernelTransport_of_preservesClosures_of_image_family_eq
    {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {H : Type w} {K : Type z}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho) :
    Nonempty (CoefficientKernelTransport pi hpi rho hrho h) :=
  HasCoefficientLocalForm.nonempty_coefficientKernelTransport pi hpi rho hrho h
    (hasCoefficientLocalForm_of_preservesClosures_of_image_family_eq
      pi hpi rho hrho h hh hfamily)

/-- Fixed B supplier with a genuine target cyclic representation obtained
from an extreme functional of the original target algebra. -/
theorem exists_cyclicRepresentation_coefficientKernelTransport_of_preservesClosures
    {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [Nontrivial B]
    {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    ∃ (f : StrongDual ℂ B) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ B) 1).extremePoints ℝ ∧
      ∃ hrho : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible,
        Nonempty (CoefficientKernelTransport pi hpi
          (NonUnitalFunctional.cyclicRepresentation f hf) hrho h) := by
  obtain ⟨f, hf, hext, hrho, hfamily⟩ :=
    exists_cyclicRepresentation_image_family_eq pi hpi h hh.1
  exact ⟨f, hf, hext, hrho,
    nonempty_coefficientKernelTransport_of_preservesClosures_of_image_family_eq
      pi hpi (NonUnitalFunctional.cyclicRepresentation f hf) hrho h hh hfamily⟩

/-- The actual-target supplier for the reduced pair-degeneracy hypotheses.
The target family is proved from raw join preservation, not supplied as an
extra premise, and no preservation of the entire second closure is assumed. -/
theorem exists_cyclicRepresentation_coefficientKernelTransport_of_pairDegeneracy
    {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [Nontrivial B]
    {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hdeg : PreservesCoefficientPairDegeneracy pi hpi h) :
    ∃ (f : StrongDual ℂ B) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ B) 1).extremePoints ℝ ∧
      ∃ hrho : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible,
        Nonempty (CoefficientKernelTransport pi hpi
          (NonUnitalFunctional.cyclicRepresentation f hf) hrho h) := by
  obtain ⟨f, hf, hext, hrho, hfamily⟩ :=
    exists_cyclicRepresentation_image_family_eq pi hpi h hj
  exact ⟨f, hf, hext, hrho,
    nonempty_coefficientKernelTransport_of_pairDegeneracy_of_image_family_eq
      pi hpi (NonUnitalFunctional.cyclicRepresentation f hf) hrho h hj hdeg hfamily⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
