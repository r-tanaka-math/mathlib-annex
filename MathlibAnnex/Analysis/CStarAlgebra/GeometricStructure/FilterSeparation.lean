/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.ExtremeMaximalFace
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.UnitCoefficient
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CommonNorming
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.PrimitiveSeparation
import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterClosures
import MathlibAnnex.Analysis.Normed.GeometricStructure.SpecifiedSupport

/-!
# Coefficient maximal filters and separation of zero

Unit matrix coefficients of irreducible representations of a possibly nonunital
C*-algebra define maximal Birkhoff-James filters. The construction uses
coefficient extremality, maximal support faces, and the existing norming-cone
provider, with spectral order and nontriviality supplied internally.

For a noncommutative algebra, an irreducible representation detecting a nonzero
commutator has Hilbert-space rank greater than one. A unit coefficient vanishing
on any prescribed element then separates every nonzero element from some
maximal filter. Consequently, the intersection of all maximal filters is `{0}`,
and the raw meet closure of an arbitrary family is the whole carrier exactly
when the family's intersection is `{0}`.

The final theorem transports the common-normer criterion for two coefficients
to the existing typed maximal-filter carrier through its set-valued formula.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The absolute norm-attainment set of an irreducible unit coefficient is a
maximal Birkhoff--James filter in the original, possibly nonunital algebra. -/
theorem isMaximalBirkhoffJamesFilter_absoluteNormAttainmentSet_matrixCoefficient
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    NormedSpace.IsMaximalBirkhoffJamesFilter ℂ
      (NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi xi eta)) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
  obtain ⟨a, ha, -⟩ :=
    exists_norm_eq_one_matrixCoefficient_eq_one_of_isIrreducible pi hpi xi eta hxi heta
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let : Nontrivial A := ⟨⟨a, 0, ha0⟩⟩
  have hf : ‖matrixCoefficient pi xi eta‖ ≤ 1 := by
    simpa only [hxi, heta, one_mul] using norm_matrixCoefficient_le pi xi eta
  exact NormedSpace.isMaximalBirkhoffJamesFilter_absoluteNormAttainmentSet_of_isMaximalFace
    ℂ hf
    (MathlibAnnex.Analysis.CStarAlgebra.isMaximalFace_unitBallSupportFace_of_mem_extremePoints_dual_closedBall
      (matrixCoefficient_mem_extremePoints_dual_closedBall_of_isIrreducible
        pi hpi xi eta hxi heta))

/-- The existing maximal-filter carrier packages the same coefficient norming set. -/
def coefficientMaximalBirkhoffJamesFilter
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ A :=
  ⟨NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi xi eta),
    isMaximalBirkhoffJamesFilter_absoluteNormAttainmentSet_matrixCoefficient
      pi hpi xi eta hxi heta⟩

/-- The set carrier of a coefficient maximal filter is its original norming set. -/
theorem coe_coefficientMaximalBirkhoffJamesFilter
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta : Set A) =
      NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi xi eta) := rfl

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace MathlibAnnex.Analysis.CStarAlgebra

private theorem one_lt_rank_of_noncommuting_operators
    {H : Type v} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S T : H →L[ℂ] H) (hST : S * T ≠ T * S) :
    1 < Module.rank ℂ H := by
  apply lt_of_not_ge
  intro hdim
  obtain ⟨x, hx⟩ := (rank_le_one_iff (K := ℂ) (V := H)).mp hdim
  obtain ⟨s, hs⟩ := hx (S x)
  obtain ⟨t, ht⟩ := hx (T x)
  apply hST
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨r, rfl⟩ := hx y
  change S (T (r • x)) = T (S (r • x))
  simp only [map_smul, ← hs, ← ht, smul_smul]
  congr 1
  ring

private theorem exists_unit_inner_eq_zero_of_one_lt_rank
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : 1 < Module.rank ℂ H) (y : H) :
    ∃ eta : H, ‖eta‖ = 1 ∧ inner ℂ eta y = 0 := by
  classical
  let L : Submodule ℂ H := ℂ ∙ y
  have : FiniteDimensional ℂ L := by
    dsimp [L]
    infer_instance
  have hL : L ≠ ⊤ := by
    intro htop
    apply (not_le_of_gt hdim)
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

private theorem exists_irreducible_unit_coefficient_eq_zero_of_not_commutative
    {A : Type u} [NonUnitalCStarAlgebra A]
    (hcomm : ∃ b c : A, b * c ≠ c * b) (a : A) :
    ∃ (H : Type u) (instN : NormedAddCommGroup H),
      let := instN
      ∃ instI : InnerProductSpace ℂ H,
        let := instI
        ∃ instC : CompleteSpace H,
          let := instC
          ∃ pi : NonUnitalCStarRepresentation A H,
            pi.IsIrreducible ∧ ∃ xi eta : H,
              ‖xi‖ = 1 ∧ ‖eta‖ = 1 ∧
                NonUnitalCStarRepresentation.matrixCoefficient pi xi eta a = 0 := by
  classical
  obtain ⟨b, c, hbc⟩ := hcomm
  have hbot : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := by
    change IsClosed ({0} : Set A)
    exact isClosed_singleton
  have hnotmem : b * c - c * b ∉ (⊥ : TwoSidedIdeal A) := by
    simpa only [TwoSidedIdeal.mem_bot, sub_eq_zero] using hbc
  obtain ⟨H, instN, h⟩ :=
    exists_isIrreducible_annihilating_ideal_of_not_mem
      (⊥ : TwoSidedIdeal A) hbot (b * c - c * b) hnotmem
  let : NormedAddCommGroup H := instN
  obtain ⟨instI, h⟩ := h
  let : InnerProductSpace ℂ H := instI
  obtain ⟨instC, pi, hpi, hdetect, _⟩ := h
  let : CompleteSpace H := instC
  have hnoncomm : pi b * pi c ≠ pi c * pi b := by
    intro heq
    apply hdetect
    simp only [map_sub, map_mul, heq, sub_self]
  have hdim : 1 < Module.rank ℂ H :=
    one_lt_rank_of_noncommuting_operators (pi b) (pi c) hnoncomm
  let : Nontrivial H := pi.nontrivial_of_isNonzero hpi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let xi : H := (‖x‖⁻¹ : ℂ) • x
  have hxi : ‖xi‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  obtain ⟨eta, heta, hinner⟩ :=
    exists_unit_inner_eq_zero_of_one_lt_rank hdim (pi a xi)
  exact ⟨H, instN, instI, instC, pi, hpi, xi, eta, hxi, heta, hinner⟩

end MathlibAnnex.Analysis.CStarAlgebra

namespace MathlibAnnex.Analysis.CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- Every nonzero element of a noncommutative C*-algebra is omitted by some
maximal Birkhoff-James filter. -/
theorem exists_maximalBirkhoffJamesFilter_notMem_of_ne_zero_of_not_commutative
    (hcomm : ∃ b c : A, b * c ≠ c * b) (a : A) (ha : a ≠ 0) :
    ∃ U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A, a ∉ U := by
  obtain ⟨H, instN, h⟩ :=
    exists_irreducible_unit_coefficient_eq_zero_of_not_commutative hcomm a
  let : NormedAddCommGroup H := instN
  obtain ⟨instI, h⟩ := h
  let : InnerProductSpace ℂ H := instI
  obtain ⟨instC, pi, hpi, xi, eta, hxi, heta, hzero⟩ := h
  let : CompleteSpace H := instC
  refine ⟨NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilter
    pi hpi xi eta hxi heta, ?_⟩
  intro hmem
  change ‖NonUnitalCStarRepresentation.matrixCoefficient pi xi eta a‖ = ‖a‖ at hmem
  rw [hzero, norm_zero] at hmem
  exact ha (norm_eq_zero.mp hmem.symm)

/-- The intersection of all maximal Birkhoff-James filters of a
noncommutative C*-algebra is exactly the singleton zero. -/
theorem iInter_maximalBirkhoffJamesFilter_eq_singleton_zero_of_not_commutative
    (hcomm : ∃ b c : A, b * c ≠ c * b) :
    (⋂ U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A, (U : Set A)) = {0} := by
  ext a
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hmem
    by_contra ha
    obtain ⟨U, hU⟩ :=
      exists_maximalBirkhoffJamesFilter_notMem_of_ne_zero_of_not_commutative hcomm a ha
    exact hU (Set.mem_iInter.mp hmem U)
  · rintro rfl
    exact Set.mem_iInter.mpr fun U => U.zero_mem

end MathlibAnnex.Analysis.CStarAlgebra

namespace NormedSpace.MaximalBirkhoffJamesFilter

open MathlibAnnex.Analysis.CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- The raw meet closure of an arbitrary family of maximal filters is the
whole carrier exactly when the corresponding intersection is the singleton zero. -/
theorem meetClosure_eq_univ_iff_iInter_eq_singleton_zero_of_not_commutative
    (hcomm : ∃ b c : A, b * c ≠ c * b)
    (S : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A)) :
    meetClosure ℂ A S = Set.univ ↔ (⋂ U ∈ S, (U : Set A)) = {0} := by
  constructor
  · intro htop
    calc
      (⋂ U ∈ S, (U : Set A)) =
          ⋂ U ∈ meetClosure ℂ A S, (U : Set A) :=
        (iInter_meetClosure ℂ A S).symm
      _ = ⋂ U : MaximalBirkhoffJamesFilter ℂ A, (U : Set A) := by
        simp only [htop, Set.mem_univ, Set.iInter_true]
      _ = {0} :=
        iInter_maximalBirkhoffJamesFilter_eq_singleton_zero_of_not_commutative hcomm
  · intro hzero
    apply Set.eq_univ_of_forall
    intro U
    rw [mem_meetClosure, hzero]
    exact Set.singleton_subset_iff.mpr U.zero_mem

end NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The common-normer criterion transported to the existing maximal-filter carrier. -/
theorem coefficientMaximalBirkhoffJamesFilter_inter_ne_singleton_zero_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    ((coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta : Set A) ∩
      (coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta : Set A)) ≠
        ({0} : Set A) ↔
      ‖inner ℂ xi zeta‖ = ‖inner ℂ eta theta‖ := by
  rw [coe_coefficientMaximalBirkhoffJamesFilter, coe_coefficientMaximalBirkhoffJamesFilter]
  exact absoluteNormAttainmentSet_matrixCoefficient_inter_ne_singleton_zero_iff
    pi hpi xi eta zeta theta hxi heta hzeta htheta

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
