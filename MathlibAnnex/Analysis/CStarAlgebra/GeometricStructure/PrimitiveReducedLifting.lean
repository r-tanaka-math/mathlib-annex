/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveKernelLiftingConsequences

/-!
# Primitive liftings from the reduced two-point condition

Only the first raw closure and the local two-point degeneracy relation are
assumed. The actual cyclic representation supplied by the local coefficient
theorem is faithful as a conclusion. Its operator transport descends to one
algebra equivalence whose inverse is the descent of the same inverse datum.

The adapter from raw meet top on nontrivial components treats singleton
components separately. In particular, it does not impose a top/zero-intersection
criterion on the one-dimensional complex exception.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

universe u v w z

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem nontrivial_coefficientFamily_of_nontrivial_projectivization
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    [Nontrivial (ℙ ℂ H)] :
    (coefficientMaximalBirkhoffJamesFilterFamily pi hpi).Nontrivial := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (ℙ ℂ H)
  let e := coefficientFilterProjectivizationEquiv pi hpi
  refine ⟨(e (p, p)).val, (e (p, p)).property,
    (e (q, p)).val, (e (q, p)).property, ?_⟩
  intro heq
  exact hpq (congrArg Prod.fst (e.injective (Subtype.ext heq)))

private theorem nontrivial_projectivization_of_nontrivial_coefficientFamily
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (hfamily : (coefficientMaximalBirkhoffJamesFilterFamily pi hpi).Nontrivial) :
    Nontrivial (ℙ ℂ H) := by
  classical
  rcases subsingleton_or_nontrivial (ℙ ℂ H) with hs | hn
  · letI := hs
    letI := subsingleton_coefficientFilterFamily_of_subsingleton_projectivization pi hpi
    obtain ⟨U, hU, V, hV, hUV⟩ := hfamily
    exact False.elim (hUV (congrArg Subtype.val
      (Subsingleton.elim
        (⟨U, hU⟩ : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) ⟨V, hV⟩)))
  · exact hn

variable {B : Type v} [NonUnitalCStarAlgebra B]
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The raw meet-top relation on a nontrivial actual component gives the
coefficient pair-degeneracy predicate. The target nontriviality is derived
from the same family equivalence; no second-closure equivalence is assumed. -/
theorem preservesCoefficientPairDegeneracy_of_pair_meetClosure_eq_univ
    [Nontrivial A] [Nontrivial B]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hfamily : h '' coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily rho hrho)
    (hpair : (coefficientMaximalBirkhoffJamesFilterFamily pi hpi).Nontrivial →
      ∀ U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
        ∀ V ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
          (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A {U, V} = Set.univ ↔
            NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B {h U, h V} = Set.univ)) :
    PreservesCoefficientPairDegeneracy pi hpi h := by
  classical
  rcases subsingleton_or_nontrivial (ℙ ℂ H) with hs | hn
  · letI := hs
    letI := subsingleton_coefficientFilterFamily_of_subsingleton_projectivization pi hpi
    intro U hU V hV
    have hUV : U = V := congrArg Subtype.val
      (Subsingleton.elim
        (⟨U, hU⟩ : coefficientMaximalBirkhoffJamesFilterFamily pi hpi) ⟨V, hV⟩)
    subst V
    have hleft : (U : Set A) ∩ (U : Set A) ≠ {0} := by
      obtain ⟨a, ha, ha0⟩ := U.exists_ne_zero
      intro heq
      have hz : a ∈ ({0} : Set A) := heq ▸ (show a ∈ (U : Set A) ∩ (U : Set A) from ⟨ha, ha⟩)
      exact ha0 (Set.mem_singleton_iff.mp hz)
    have hright : (h U : Set B) ∩ (h U : Set B) ≠ {0} := by
      obtain ⟨b, hb, hb0⟩ := (h U).exists_ne_zero
      intro heq
      have hz : b ∈ ({0} : Set B) := heq ▸ (show b ∈ (h U : Set B) ∩ (h U : Set B) from ⟨hb, hb⟩)
      exact hb0 (Set.mem_singleton_iff.mp hz)
    exact iff_of_false hleft hright
  · letI := hn
    have hsource := nontrivial_coefficientFamily_of_nontrivial_projectivization pi hpi
    have htarget : (coefficientMaximalBirkhoffJamesFilterFamily rho hrho).Nontrivial := by
      obtain ⟨U, hU, V, hV, hUV⟩ := hsource
      refine ⟨h U, ?_, h V, ?_, fun heq => hUV (h.injective heq)⟩
      · rw [← hfamily]
        exact ⟨U, hU, rfl⟩
      · rw [← hfamily]
        exact ⟨V, hV, rfl⟩
    letI := nontrivial_projectivization_of_nontrivial_coefficientFamily rho hrho htarget
    intro U hU V hV
    have hA := meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization
      pi hpi {U, V}
    have hB := meetClosure_eq_univ_iff_iInter_eq_zero_of_nontrivial_projectivization
      rho hrho {h U, h V}
    rw [Set.biInter_pair] at hA hB
    exact hA.symm.trans ((hpair hsource U hU V hV).trans hB)

/-- The actual target family needed by the preceding adapter is supplied by
raw join preservation. Singleton source components require no meet premise. -/
theorem preservesCoefficientPairDegeneracy_of_isClosureEquiv_of_pair_meetClosure_eq_univ
    [Nontrivial A] [Nontrivial B]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hpair : (coefficientMaximalBirkhoffJamesFilterFamily pi hpi).Nontrivial →
      ∀ U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
        ∀ V ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
          (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A {U, V} = Set.univ ↔
            NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B {h U, h V} = Set.univ)) :
    PreservesCoefficientPairDegeneracy pi hpi h := by
  obtain ⟨f, hf, _, hrho, hfamily⟩ :=
    exists_cyclicRepresentation_image_family_eq pi hpi h hj
  exact preservesCoefficientPairDegeneracy_of_pair_meetClosure_eq_univ
    pi hpi (NonUnitalFunctional.cyclicRepresentation f hf) hrho h hfamily hpair

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace NormedSpace.MaximalBirkhoffJamesFilter

open MathlibAnnex.Analysis.CStarAlgebra

variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]
variable {H : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The reduced supplier's actual irreducible cyclic target is faithful.
Its same operator datum is retained for the subsequent descent and inverse. -/
theorem exists_injective_cyclicRepresentation_coefficientKernelTransport_of_pairDegeneracy
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hdeg : NonUnitalCStarRepresentation.PreservesCoefficientPairDegeneracy pi hpi h) :
    ∃ (f : StrongDual ℂ B) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ B) 1).extremePoints ℝ ∧
      ∃ (hrho : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible),
        Function.Injective (NonUnitalFunctional.cyclicRepresentation f hf) ∧
          Nonempty (NonUnitalCStarRepresentation.CoefficientKernelTransport
            pi hpi (NonUnitalFunctional.cyclicRepresentation f hf) hrho h) := by
  obtain ⟨f, hf, hext, hrho, ⟨d⟩⟩ :=
    NonUnitalCStarRepresentation.exists_cyclicRepresentation_coefficientKernelTransport_of_pairDegeneracy
      pi hpi h hj hdeg
  exact ⟨f, hf, hext, hrho,
    (exists_isBirkhoffJamesLifting_of_coefficientKernelTransport
      pi hpi hpi_injective (NonUnitalFunctional.cyclicRepresentation f hf) hrho h hj d).1,
    ⟨d⟩⟩

/-- The original reduced hypotheses give all three liftings of the specified
map, with the same actual cyclic representation, represented value, parity,
inverse descent, and inverse liftings. -/
theorem exists_cyclicRepresentation_lifting_of_pairDegeneracy
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hdeg : NonUnitalCStarRepresentation.PreservesCoefficientPairDegeneracy pi hpi h) :
    ∃ (f : StrongDual ℂ B) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ B) 1).extremePoints ℝ ∧
      ∃ (hrho : (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible)
        (d : NonUnitalCStarRepresentation.CoefficientKernelTransport
          pi hpi (NonUnitalFunctional.cyclicRepresentation f hf) hrho h),
        Function.Injective (NonUnitalFunctional.cyclicRepresentation f hf) ∧
        ∃ S : A ≃ B,
          S = d.equiv hpi_injective hj ∧
          ((S.symm : B → A) = d.symm.descent hj.symm) ∧
          (∀ a, NonUnitalFunctional.cyclicRepresentation f hf (S a) =
            d.operatorEquiv (pi a)) ∧
          (∀ b, pi (S.symm b) =
            d.operatorEquiv.symm (NonUnitalFunctional.cyclicRepresentation f hf b)) ∧
          (∀ a b, S (a + b) = S a + S b) ∧
          (∀ (c : ℂ) a, S (c • a) =
            (if d.conjugatesScalars then star c else c) • S a) ∧
          (∀ a, ‖S a‖ = ‖a‖) ∧
          IsKernelLifting h S ∧ IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S ∧
          IsKernelLifting h.symm S.symm ∧
          IsBirkhoffJamesLifting h.symm S.symm ∧ IsFilterLifting h.symm S.symm ∧
          PreservesClosures h := by
  obtain ⟨f, hf, hext, hrho, hinj, ⟨d⟩⟩ :=
    exists_injective_cyclicRepresentation_coefficientKernelTransport_of_pairDegeneracy
      pi hpi hpi_injective h hj hdeg
  have hK := d.isKernelLifting_equiv hpi_injective hj
  have hBJ := d.isBirkhoffJamesLifting_equiv hpi_injective hj
  have hF := d.isFilterLifting_equiv hpi_injective hj
  exact ⟨f, hf, hext, hrho, d, hinj, d.equiv hpi_injective hj,
    rfl, rfl, d.apply_equiv hpi_injective hj, d.apply_equiv_symm hpi_injective hj,
    d.map_add_equiv hpi_injective hj, d.map_smul_equiv hpi_injective hj,
    d.norm_equiv hpi_injective hj, hK, hBJ, hF, hK.symm, hBJ.symm, hF.symm,
    hBJ.preservesClosures⟩

/-- Reduced data recover preservation of both raw closures by the original
specified equivalence. No choice of a replacement maximal-filter map occurs. -/
theorem preservesClosures_of_pairDegeneracy_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hdeg : NonUnitalCStarRepresentation.PreservesCoefficientPairDegeneracy pi hpi h) :
    PreservesClosures h := by
  obtain ⟨f, hf, _, hrho, ⟨d⟩⟩ :=
    NonUnitalCStarRepresentation.exists_cyclicRepresentation_coefficientKernelTransport_of_pairDegeneracy
      pi hpi h hj hdeg
  exact preservesClosures_of_coefficientKernelTransport
    pi hpi hpi_injective (NonUnitalFunctional.cyclicRepresentation f hf) hrho h hj d

/-- A faithful source component and the reduced condition provide a
surjective complex-linear or conjugate-linear isometry, with all three
lifting predicates for the same prescribed equivalence. -/
theorem exists_isKernelLifting_of_pairDegeneracy_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hdeg : NonUnitalCStarRepresentation.PreservesCoefficientPairDegeneracy pi hpi h) :
    ∃ S : A ≃ B,
      (∀ a b, S (a + b) = S a + S b) ∧
      ((∀ (c : ℂ) a, S (c • a) = c • S a) ∨
        (∀ (c : ℂ) a, S (c • a) = star c • S a)) ∧
      (∀ a, ‖S a‖ = ‖a‖) ∧
      IsKernelLifting h S ∧ IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S := by
  obtain ⟨f, hf, _, hrho, ⟨d⟩⟩ :=
    NonUnitalCStarRepresentation.exists_cyclicRepresentation_coefficientKernelTransport_of_pairDegeneracy
      pi hpi h hj hdeg
  obtain ⟨_, S, _, hadd, hsmul, hnorm, hK, hBJ, hF⟩ :=
    exists_isBirkhoffJamesLifting_of_coefficientKernelTransport
      pi hpi hpi_injective (NonUnitalFunctional.cyclicRepresentation f hf) hrho h hj d
  refine ⟨S, hadd, ?_, hnorm, hK, hBJ, hF⟩
  cases htype : d.conjugatesScalars
  · exact Or.inl (by simpa [htype] using hsmul)
  · exact Or.inr (by simpa [htype] using hsmul)

/-- The reduced condition classifies every already bijective kernel lift.
The scalar function is not asserted to turn an arbitrary assignment into a
bijection. The faithful target representation is a consequence of descent. -/
theorem exists_classified_lifting_of_pairDegeneracy_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hdeg : NonUnitalCStarRepresentation.PreservesCoefficientPairDegeneracy pi hpi h) :
    ∃ S : A ≃ B,
      (∀ a b, S (a + b) = S a + S b) ∧
      ((∀ (c : ℂ) a, S (c • a) = c • S a) ∨
        (∀ (c : ℂ) a, S (c • a) = star c • S a)) ∧
      (∀ a, ‖S a‖ = ‖a‖) ∧
      IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S ∧
      ∀ T : A ≃ B,
        (IsKernelLifting h T ↔ T 0 = 0 ∧
          ∃ scalar : {a : A // a ≠ 0} → ℂ,
            ∀ a : {a : A // a ≠ 0}, scalar a ≠ 0 ∧ T a = scalar a • S a) ∧
        (IsKernelLifting h T → IsBirkhoffJamesLifting h T ∧ IsFilterLifting h T) := by
  exact exists_classified_lifting_of_preservesClosures_of_injective
    pi hpi hpi_injective h
      (preservesClosures_of_pairDegeneracy_of_injective pi hpi hpi_injective h hj hdeg)

/-- Unimodular uniqueness under the reduced hypotheses has the same
semilinearity and non-`ℂ` restrictions as the full primitive theorem. The
equality of the two scalar parities remains a conclusion. -/
theorem IsKernelLifting.exists_unimodular_smul_of_pairDegeneracy_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hdeg : NonUnitalCStarRepresentation.PreservesCoefficientPairDegeneracy pi hpi h)
    {S T : A ≃ B} (hT : IsKernelLifting h T) (hS : IsKernelLifting h S)
    (hA : ¬ Nonempty (A ≃⋆ₐ[ℂ] ℂ)) (p q : Bool)
    (hS_add : ∀ a b : A, S (a + b) = S a + S b)
    (hS_smul : ∀ (c : ℂ) (a : A), S (c • a) =
      (if p then star c else c) • S a)
    (hS_norm : ∀ a : A, ‖S a‖ = ‖a‖)
    (hT_add : ∀ a b : A, T (a + b) = T a + T b)
    (hT_smul : ∀ (c : ℂ) (a : A), T (c • a) =
      (if q then star c else c) • T a)
    (hT_norm : ∀ a : A, ‖T a‖ = ‖a‖) :
    p = q ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ a : A, T a = c • S a := by
  exact hT.exists_unimodular_smul_of_preservesClosures_of_injective
    pi hpi hpi_injective
    (preservesClosures_of_pairDegeneracy_of_injective pi hpi hpi_injective h hj hdeg)
    hS hA p q hS_add hS_smul hS_norm hT_add hT_smul hT_norm

/-- The literal reduced hypothesis from the paper implies full preservation
by the same `h`, in the primitive case. The meet premise is vacuous on a
singleton component, where the pair-degeneracy adapter proves both sides false. -/
theorem preservesClosures_of_pair_meetClosure_eq_univ_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hpair : (NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilterFamily
        pi hpi).Nontrivial →
      ∀ U ∈ NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
        ∀ V ∈ NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
          (meetClosure ℂ A {U, V} = Set.univ ↔
            meetClosure ℂ B {h U, h V} = Set.univ)) :
    PreservesClosures h := by
  apply preservesClosures_of_pairDegeneracy_of_injective pi hpi hpi_injective h hj
  exact NonUnitalCStarRepresentation.preservesCoefficientPairDegeneracy_of_isClosureEquiv_of_pair_meetClosure_eq_univ
    pi hpi h hj hpair

/-- A raw-join homeomorphism satisfying the paper's two-point condition on
the faithful component has a surjective semilinear isometric BJ lifting of
that prescribed map, and therefore preserves the complete second raw closure. -/
theorem exists_isBirkhoffJamesLifting_of_pair_meetClosure_eq_univ_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (hpair : (NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilterFamily
        pi hpi).Nontrivial →
      ∀ U ∈ NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
        ∀ V ∈ NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
          (meetClosure ℂ A {U, V} = Set.univ ↔
            meetClosure ℂ B {h U, h V} = Set.univ)) :
    PreservesClosures h ∧ ∃ S : A ≃ B,
      (∀ a b, S (a + b) = S a + S b) ∧
      ((∀ (c : ℂ) a, S (c • a) = c • S a) ∨
        (∀ (c : ℂ) a, S (c • a) = star c • S a)) ∧
      (∀ a, ‖S a‖ = ‖a‖) ∧
      IsKernelLifting h S ∧ IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S := by
  have hdeg :=
    NonUnitalCStarRepresentation.preservesCoefficientPairDegeneracy_of_isClosureEquiv_of_pair_meetClosure_eq_univ
      pi hpi h hj hpair
  exact ⟨preservesClosures_of_pairDegeneracy_of_injective pi hpi hpi_injective h hj hdeg,
    exists_isKernelLifting_of_pairDegeneracy_of_injective pi hpi hpi_injective h hj hdeg⟩

end NormedSpace.MaximalBirkhoffJamesFilter
