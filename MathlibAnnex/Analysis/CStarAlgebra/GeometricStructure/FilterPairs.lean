/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterComponents
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ExtremeKernel
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientComponents
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProjective
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientPair
import MathlibAnnex.Topology.ClosureSpace.PairAdjacency
import MathlibAnnex.Analysis.Normed.Module.DualKernelPair

/-!
# Pairs of actual maximal Birkhoff--James filters

Pair exchange is proved from the actual continuous-functional kernels of the
three filters. It is not an axiom about a general closure space.
-/

set_option autoImplicit false
noncomputable section

open MathlibAnnex.Analysis.CStarAlgebra

namespace NormedSpace.MaximalBirkhoffJamesFilter

universe u

/-- An actual maximal-filter right kernel is represented by an extreme,
norm-one, nonzero continuous functional on the original algebra. -/
private theorem exists_extreme_functional_ker_eq_birkhoffJamesKernel
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A]
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    ∃ f : StrongDual ℂ A,
      f ∈ (Metric.closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ ∧
      ‖f‖ = 1 ∧ f ≠ 0 ∧ (f.ker : Set A) = birkhoffJamesKernel ℂ (U : Set A) := by
  let I := toGeometricStructureSpace ℂ A U
  obtain ⟨f, hf, hfker⟩ :=
    (mem_geometricStructureFamily_iff_exists_mem_extremePoints_dual_closedBall I.val).mp
      I.property
  have hfnorm : ‖f‖ = 1 := norm_eq_one_of_mem_extremePoints_dual_closedBall hf
  have hf0 : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hfnorm]; exact one_ne_zero)
  exact ⟨f, hf, hfnorm, hf0, hfker⟩

/-- Exchange for actual maximal-filter pair closure follows from two-kernel
factorization. Distinct filters supply nontriviality locally. -/
theorem mem_joinClosure_pair_exchange
    {A : Type u} [NonUnitalCStarAlgebra A]
    {U V W : MaximalBirkhoffJamesFilter ℂ A}
    (hWU : W ≠ U) (hW : W ∈ joinClosure ℂ A ({U, V} : Set _)) :
    V ∈ joinClosure ℂ A ({U, W} : Set _) := by
  classical
  let : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · have hEq : W = U := by
        apply Subtype.ext
        ext a
        have ha : a = 0 := @Subsingleton.elim A hA a 0
        rw [ha]
        exact iff_of_true W.zero_mem U.zero_mem
      exact (hWU hEq).elim
    · exact hA
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨f, _hfextreme, _hfnorm, hf0, hfker⟩ :=
    exists_extreme_functional_ker_eq_birkhoffJamesKernel U
  obtain ⟨g, _hgextreme, _hgnorm, _hg0, hgker⟩ :=
    exists_extreme_functional_ker_eq_birkhoffJamesKernel V
  obtain ⟨q, _hqextreme, _hqnorm, hq0, hqker⟩ :=
    exists_extreme_functional_ker_eq_birkhoffJamesKernel W
  have hWsub := (mem_joinClosure_iff_iInter_kernel_subset ℂ A).mp hW
  have hfgq : f.ker ⊓ g.ker ≤ q.ker := by
    intro a ha
    have haW : a ∈ birkhoffJamesKernel ℂ (W : Set A) := by
      apply hWsub
      apply Set.mem_iInter.mpr
      intro S
      apply Set.mem_iInter.mpr
      intro hS
      rcases Set.mem_insert_iff.mp hS with rfl | hS
      · rw [← hfker]
        exact ha.1
      · have hSV : S = V := Set.mem_singleton_iff.mp hS
        subst S
        rw [← hgker]
        exact ha.2
    change a ∈ (q.ker : Set A)
    rw [hqker]
    exact haW
  obtain ⟨a, b, hq⟩ :=
    (ContinuousLinearMap.inf_ker_le_ker_iff_exists_smul_add_smul f g q).mp hfgq
  have hb : b ≠ 0 := by
    intro hb
    have hqaf : q = a • f := by
      ext x
      have hx := congrArg (fun l : StrongDual ℂ A => l x) hq
      change q x = a * f x + b * g x at hx
      change q x = a * f x
      simpa only [hb, zero_mul, add_zero] using hx
    have ha : a ≠ 0 := by
      intro ha
      apply hq0
      ext x
      have hx := congrArg (fun l : StrongDual ℂ A => l x) hqaf
      change q x = a * f x at hx
      change q x = 0
      simpa only [ha, zero_mul] using hx
    have hker : f.ker = q.ker :=
      (ContinuousLinearMap.ker_eq_ker_iff_exists_ne_zero_smul hf0).mpr ⟨a, ha, hqaf⟩
    apply hWU
    apply toGeometricStructureSpace_injective ℂ A
    apply Subtype.ext
    change birkhoffJamesKernel ℂ (W : Set A) = birkhoffJamesKernel ℂ (U : Set A)
    calc
      birkhoffJamesKernel ℂ (W : Set A) = (q.ker : Set A) := hqker.symm
      _ = (f.ker : Set A) := congrArg (fun L : Submodule ℂ A => (L : Set A)) hker.symm
      _ = birkhoffJamesKernel ℂ (U : Set A) := hfker
  have hfqg : f.ker ⊓ q.ker ≤ g.ker := by
    intro x hx
    have hf_x : f x = 0 := hx.1
    have hq_x : q x = 0 := hx.2
    have heval := congrArg (fun l : StrongDual ℂ A => l x) hq
    change q x = a * f x + b * g x at heval
    rw [hf_x, hq_x, mul_zero, zero_add] at heval
    exact (mul_eq_zero.mp heval.symm).resolve_left hb
  apply (mem_joinClosure_iff_iInter_kernel_subset ℂ A).mpr
  intro x hx
  have hxU : x ∈ birkhoffJamesKernel ℂ (U : Set A) :=
    Set.mem_iInter.mp (Set.mem_iInter.mp hx U) (by simp)
  have hxW : x ∈ birkhoffJamesKernel ℂ (W : Set A) :=
    Set.mem_iInter.mp (Set.mem_iInter.mp hx W) (by simp)
  rw [← hgker]
  apply hfqg
  constructor
  · rw [hfker]
    exact hxU
  · rw [hqker]
    exact hxW

end NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Irreducibility supplies a nonzero element of the original algebra. -/
private theorem nontrivial_algebra_of_isIrreducible_for_pairs
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    Nontrivial A := by
  obtain ⟨a, ha⟩ := hpi.1
  refine ⟨⟨a, 0, ?_⟩⟩
  intro hzero
  exact ha (by rw [hzero, map_zero])

/-- The actual right-polar map has the same coefficient-kernel value. -/
private theorem toGeometricStructureSpace_coefficient_eq_for_pairs
    [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hxi0 : xi ≠ 0) (heta0 : eta ≠ 0) :
    NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta) =
        matrixCoefficientKernel pi hpi xi eta hxi0 heta0 := by
  apply Subtype.ext
  exact birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta

/-- Every point of the raw join of a same-representation coefficient pair lies
in the actual coefficient family. The third-point step uses functional exchange. -/
theorem joinClosure_pair_coefficientMaximalBirkhoffJamesFilter_subset_family
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
      {coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta,
        coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta} ⊆
        coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible_for_pairs pi hpi
  let P := coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta
  let Q := coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta
  let c := NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A
  intro W hW
  change W ∈ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A {P, Q} at hW
  by_cases hPQ : P = Q
  · have hWQ : W = Q := by simpa [hPQ] using hW
    exact hWQ.symm ▸ ⟨zeta, theta, hzeta, htheta, rfl⟩
  by_cases hWP : W = P
  · exact hWP.symm ▸ ⟨xi, eta, hxi, heta, rfl⟩
  by_cases hWQ : W = Q
  · exact hWQ.symm ▸ ⟨zeta, theta, hzeta, htheta, rfl⟩
  have hQ : Q ∈ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A {P, W} :=
    NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_pair_exchange hWP hW
  have hlink : c.Linked P W := by
    apply Or.inr
    exact (ClosureOperator.not_isClosed_pair_iff_exists_mem_ne
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A) P W).mpr
        ⟨Q, hQ, Ne.symm hPQ, Ne.symm hWQ⟩
  have hcomponent : W ∈ c.component P := c.related_of_linked hlink
  change W ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component
    (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta) at hcomponent
  rw [component_coefficientMaximalBirkhoffJamesFilter_eq_family] at hcomponent
  exact hcomponent

/-- If both coordinate lines differ, the full raw closure of the coefficient
pair contains only its two endpoints. -/
theorem joinClosure_pair_coefficientMaximalBirkhoffJamesFilter_eq_pair_of_span_ne
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1)
    (hx : Submodule.span ℂ {xi} ≠ Submodule.span ℂ {zeta})
    (hy : Submodule.span ℂ {eta} ≠ Submodule.span ℂ {theta}) :
    NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
      {coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta,
        coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta} =
      {coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta,
        coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta} := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible_for_pairs pi hpi
  have hxi0 : xi ≠ 0 := norm_ne_zero_iff.mp (by rw [hxi]; exact one_ne_zero)
  have heta0 : eta ≠ 0 := norm_ne_zero_iff.mp (by rw [heta]; exact one_ne_zero)
  have hzeta0 : zeta ≠ 0 := norm_ne_zero_iff.mp (by rw [hzeta]; exact one_ne_zero)
  have htheta0 : theta ≠ 0 := norm_ne_zero_iff.mp (by rw [htheta]; exact one_ne_zero)
  have hf0 := (matrixCoefficient_ne_zero_iff pi hpi xi eta).mpr ⟨hxi0, heta0⟩
  have hg0 := (matrixCoefficient_ne_zero_iff pi hpi zeta theta).mpr ⟨hzeta0, htheta0⟩
  apply Set.Subset.antisymm
  · intro W hW
    obtain ⟨mu, nu, hmu, hnu, rfl⟩ :=
      joinClosure_pair_coefficientMaximalBirkhoffJamesFilter_subset_family
        pi hpi xi eta zeta theta hxi heta hzeta htheta hW
    have hmu0 : mu ≠ 0 := norm_ne_zero_iff.mp (by rw [hmu]; exact one_ne_zero)
    have hnu0 : nu ≠ 0 := norm_ne_zero_iff.mp (by rw [hnu]; exact one_ne_zero)
    have hq0 := (matrixCoefficient_ne_zero_iff pi hpi mu nu).mpr ⟨hmu0, hnu0⟩
    have hsub :=
      (NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
        ℂ A).mp hW
    have hker : (matrixCoefficient pi xi eta).ker ⊓ (matrixCoefficient pi zeta theta).ker ≤
        (matrixCoefficient pi mu nu).ker := by
      intro a ha
      have hamem : a ∈ ⋂ V ∈
          ({coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta,
            coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta} : Set _),
          NormedSpace.birkhoffJamesKernel ℂ (V : Set A) := by
        refine Set.mem_iInter.mpr fun V => Set.mem_iInter.mpr fun hV => ?_
        rcases Set.mem_insert_iff.mp hV with rfl | hV
        · simpa only [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter] using ha.1
        · rcases Set.mem_singleton_iff.mp hV with rfl
          simpa only [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter] using ha.2
      have hqmem := hsub hamem
      rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter] at hqmem
      change matrixCoefficient pi mu nu a = 0 at hqmem ⊢
      exact hqmem
    obtain ⟨alpha, beta, hab⟩ :=
      (ContinuousLinearMap.inf_ker_le_ker_iff_exists_smul_add_smul
        (matrixCoefficient pi xi eta) (matrixCoefficient pi zeta theta)
        (matrixCoefficient pi mu nu)).mp hker
    rcases eq_zero_or_eq_zero_of_matrixCoefficient_eq_smul_add_smul
      pi hpi hxi0 hzeta0 heta0 htheta0 hx hy hab with halpha | hbeta
    · have hh : matrixCoefficient pi mu nu = beta • matrixCoefficient pi zeta theta := by
        ext a
        have heval := congrArg (fun f : A →L[ℂ] ℂ => f a) hab
        change matrixCoefficient pi mu nu a =
          alpha * matrixCoefficient pi xi eta a + beta * matrixCoefficient pi zeta theta a at heval
        change matrixCoefficient pi mu nu a = beta * matrixCoefficient pi zeta theta a
        simpa only [halpha, zero_mul, zero_add] using heval
      have hb0 : beta ≠ 0 := by
        intro hb
        apply hq0
        ext a
        have heval := congrArg (fun f : A →L[ℂ] ℂ => f a) hh
        change matrixCoefficient pi mu nu a = beta * matrixCoefficient pi zeta theta a at heval
        change matrixCoefficient pi mu nu a = 0
        simpa only [hb, zero_mul] using heval
      have hk : (matrixCoefficient pi zeta theta).ker = (matrixCoefficient pi mu nu).ker :=
        (ContinuousLinearMap.ker_eq_ker_iff_exists_ne_zero_smul hg0).mpr ⟨beta, hb0, hh⟩
      have heq : coefficientMaximalBirkhoffJamesFilter pi hpi mu nu hmu hnu =
          coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta := by
        apply NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_injective ℂ A
        apply Subtype.ext
        change NormedSpace.birkhoffJamesKernel ℂ
            (coefficientMaximalBirkhoffJamesFilter pi hpi mu nu hmu hnu : Set A) =
          NormedSpace.birkhoffJamesKernel ℂ
            (coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta : Set A)
        rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter,
          birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
        exact congrArg (fun P : Submodule ℂ A => (P : Set A)) hk.symm
      exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr heq)
    · have hh : matrixCoefficient pi mu nu = alpha • matrixCoefficient pi xi eta := by
        ext a
        have heval := congrArg (fun f : A →L[ℂ] ℂ => f a) hab
        change matrixCoefficient pi mu nu a =
          alpha * matrixCoefficient pi xi eta a + beta * matrixCoefficient pi zeta theta a at heval
        change matrixCoefficient pi mu nu a = alpha * matrixCoefficient pi xi eta a
        simpa only [hbeta, zero_mul, add_zero] using heval
      have ha0 : alpha ≠ 0 := by
        intro ha
        apply hq0
        ext a
        have heval := congrArg (fun f : A →L[ℂ] ℂ => f a) hh
        change matrixCoefficient pi mu nu a = alpha * matrixCoefficient pi xi eta a at heval
        change matrixCoefficient pi mu nu a = 0
        simpa only [ha, zero_mul] using heval
      have hk : (matrixCoefficient pi xi eta).ker = (matrixCoefficient pi mu nu).ker :=
        (ContinuousLinearMap.ker_eq_ker_iff_exists_ne_zero_smul hf0).mpr ⟨alpha, ha0, hh⟩
      have heq : coefficientMaximalBirkhoffJamesFilter pi hpi mu nu hmu hnu =
          coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta := by
        apply NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_injective ℂ A
        apply Subtype.ext
        change NormedSpace.birkhoffJamesKernel ℂ
            (coefficientMaximalBirkhoffJamesFilter pi hpi mu nu hmu hnu : Set A) =
          NormedSpace.birkhoffJamesKernel ℂ
            (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta : Set A)
        rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter,
          birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
        exact congrArg (fun P : Submodule ℂ A => (P : Set A)) hk.symm
      exact Set.mem_insert_iff.mpr (Or.inl heq)
  · exact (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A).le_closure _

/-- The reflexive linked relation is characterized by sharing at least one
of the two projective coordinate lines. -/
theorem linked_coefficientMaximalBirkhoffJamesFilter_iff_span_eq_or_span_eq
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).Linked
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
      (coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta) ↔
      Submodule.span ℂ {xi} = Submodule.span ℂ {zeta} ∨
        Submodule.span ℂ {eta} = Submodule.span ℂ {theta} := by
  let P := coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta
  let Q := coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta
  let c := NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A
  constructor
  · intro hlink
    rcases hlink with heq | hnc
    · exact Or.inl ((coefficientMaximalBirkhoffJamesFilter_eq_iff_span_eq_and_span_eq
        pi hpi xi eta zeta theta hxi heta hzeta htheta).mp heq).1
    · by_contra h
      have hx : Submodule.span ℂ {xi} ≠ Submodule.span ℂ {zeta} :=
        fun hx => h (Or.inl hx)
      have hy : Submodule.span ℂ {eta} ≠ Submodule.span ℂ {theta} :=
        fun hy => h (Or.inr hy)
      exact hnc ((c.isClosed_iff {P, Q}).mpr
        (joinClosure_pair_coefficientMaximalBirkhoffJamesFilter_eq_pair_of_span_ne
          pi hpi xi eta zeta theta hxi heta hzeta htheta hx hy))
  · intro hlines
    let : PartialOrder A := CStarAlgebra.spectralOrder A
    let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    have hxi0 : xi ≠ 0 := norm_ne_zero_iff.mp (by rw [hxi]; exact one_ne_zero)
    have heta0 : eta ≠ 0 := norm_ne_zero_iff.mp (by rw [heta]; exact one_ne_zero)
    have hzeta0 : zeta ≠ 0 := norm_ne_zero_iff.mp (by rw [hzeta]; exact one_ne_zero)
    have htheta0 : theta ≠ 0 := norm_ne_zero_iff.mp (by rw [htheta]; exact one_ne_zero)
    let e := NormedSpace.MaximalBirkhoffJamesFilter.joinClosureHomeomorphGeometricStructureSpace
      ℂ A
    suffices hlinked : (NormedSpace.geometricStructureClosure ℂ A).Linked
        (e.toEquiv P) (e.toEquiv Q) by
      have hback := e.toFiniteHomeomorph.finitelyContinuous_invFun.linked
        e.toEquiv.symm.injective hlinked
      change c.Linked (e.toEquiv.symm (e.toEquiv P))
        (e.toEquiv.symm (e.toEquiv Q)) at hback
      simpa only [Equiv.symm_apply_apply] using hback
    rcases hlines with hx | hy
    · have hQ : Q = coefficientMaximalBirkhoffJamesFilter pi hpi xi theta hxi htheta :=
        (coefficientMaximalBirkhoffJamesFilter_eq_iff_span_eq_and_span_eq
          pi hpi zeta theta xi theta hzeta htheta hxi htheta).mpr ⟨hx.symm, rfl⟩
      rw [hQ]
      change (NormedSpace.geometricStructureClosure ℂ A).Linked
        (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
          (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta))
        (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
          (coefficientMaximalBirkhoffJamesFilter pi hpi xi theta hxi htheta))
      rw [toGeometricStructureSpace_coefficient_eq_for_pairs pi hpi xi eta hxi heta hxi0 heta0,
        toGeometricStructureSpace_coefficient_eq_for_pairs pi hpi xi theta hxi htheta hxi0 htheta0]
      exact linked_matrixCoefficientKernel_right pi hpi xi eta theta hxi0 heta0 htheta0
    · have hQ : Q = coefficientMaximalBirkhoffJamesFilter pi hpi zeta eta hzeta heta :=
        (coefficientMaximalBirkhoffJamesFilter_eq_iff_span_eq_and_span_eq
          pi hpi zeta theta zeta eta hzeta htheta hzeta heta).mpr ⟨rfl, hy.symm⟩
      rw [hQ]
      change (NormedSpace.geometricStructureClosure ℂ A).Linked
        (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
          (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta))
        (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
          (coefficientMaximalBirkhoffJamesFilter pi hpi zeta eta hzeta heta))
      rw [toGeometricStructureSpace_coefficient_eq_for_pairs pi hpi xi eta hxi heta hxi0 heta0,
        toGeometricStructureSpace_coefficient_eq_for_pairs pi hpi zeta eta hzeta heta hzeta0 heta0]
      exact linked_matrixCoefficientKernel_left pi hpi xi zeta eta hxi0 hzeta0 heta0

/-- A strict third-point edge requires distinct coefficient filters and one
shared coordinate line. -/
theorem pairAdjacencyGraph_adj_coefficientMaximalBirkhoffJamesFilter_iff
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A).pairAdjacencyGraph.Adj
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
      (coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta) ↔
      coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta ≠
        coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta ∧
        (Submodule.span ℂ {xi} = Submodule.span ℂ {zeta} ∨
          Submodule.span ℂ {eta} = Submodule.span ℂ {theta}) := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible_for_pairs pi hpi
  let c := NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A
  have hbridge := c.linked_iff_eq_or_adj_pairAdjacencyGraph
    (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
    (coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta)
  have hlines := linked_coefficientMaximalBirkhoffJamesFilter_iff_span_eq_or_span_eq
    pi hpi xi eta zeta theta hxi heta hzeta htheta
  constructor
  · intro hadj
    refine ⟨((ClosureOperator.pairAdjacencyGraph_adj
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A) _ _).mp hadj).1, ?_⟩
    exact hlines.mp (hbridge.mpr (Or.inr hadj))
  · rintro ⟨hne, hshared⟩
    rcases hbridge.mp (hlines.mpr hshared) with heq | hadj
    · exact (hne heq).elim
    · exact hadj

/-- The support of the actual third-point graph component at a coefficient
anchor is exactly the existing same-representation coefficient family. -/
theorem connectedComponent_pairAdjacencyGraph_coefficientMaximalBirkhoffJamesFilter_supp_eq_family
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    ((NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A).pairAdjacencyGraph.connectedComponentMk
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)).supp =
        coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible_for_pairs pi hpi
  exact (ClosureSpace.connectedComponent_pairAdjacencyGraph_supp_eq_component
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A)
    (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)).trans
      (component_coefficientMaximalBirkhoffJamesFilter_eq_family pi hpi xi eta hxi heta)

variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A coefficient pair from inequivalent irreducible representations is closed
under the original algebra's raw maximal-filter join. -/
theorem joinClosure_pair_coefficientMaximalBirkhoffJamesFilter_eq_pair_of_not_unitaryEquivalent
    (pi : NonUnitalCStarRepresentation A H) (rho : NonUnitalCStarRepresentation A K)
    (hpi : pi.IsIrreducible) (hrho : rho.IsIrreducible)
    (hne : ¬ pi.UnitaryEquivalent rho)
    (xi eta : H) (zeta theta : K)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
      {coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta,
        coefficientMaximalBirkhoffJamesFilter rho hrho zeta theta hzeta htheta} =
      {coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta,
        coefficientMaximalBirkhoffJamesFilter rho hrho zeta theta hzeta htheta} := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible_for_pairs pi hpi
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hxi0 : xi ≠ 0 := norm_ne_zero_iff.mp (by rw [hxi]; exact one_ne_zero)
  have heta0 : eta ≠ 0 := norm_ne_zero_iff.mp (by rw [heta]; exact one_ne_zero)
  have hzeta0 : zeta ≠ 0 := norm_ne_zero_iff.mp (by rw [hzeta]; exact one_ne_zero)
  have htheta0 : theta ≠ 0 := norm_ne_zero_iff.mp (by rw [htheta]; exact one_ne_zero)
  let P := coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta
  let Q := coefficientMaximalBirkhoffJamesFilter rho hrho zeta theta hzeta htheta
  let c := NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A
  let e := NormedSpace.MaximalBirkhoffJamesFilter.joinClosureHomeomorphGeometricStructureSpace
    ℂ A
  have hclosed := isClosed_pair_matrixCoefficientKernel_of_not_unitaryEquivalent
    pi rho hpi hrho hne xi eta zeta theta hxi0 heta0 hzeta0 htheta0
  have himage : e.toEquiv '' ({P, Q} : Set _) =
      {matrixCoefficientKernel pi hpi xi eta hxi0 heta0,
        matrixCoefficientKernel rho hrho zeta theta hzeta0 htheta0} := by
    have hP : e.toEquiv P = matrixCoefficientKernel pi hpi xi eta hxi0 heta0 :=
      toGeometricStructureSpace_coefficient_eq_for_pairs pi hpi xi eta hxi heta hxi0 heta0
    have hQ : e.toEquiv Q = matrixCoefficientKernel rho hrho zeta theta hzeta0 htheta0 :=
      toGeometricStructureSpace_coefficient_eq_for_pairs
        rho hrho zeta theta hzeta htheta hzeta0 htheta0
    rw [Set.image_pair, hP, hQ]
  have hclosed_image : (NormedSpace.geometricStructureClosure ℂ A).IsClosed
      (e.toEquiv '' ({P, Q} : Set _)) := by
    rw [himage]
    exact hclosed
  have hclosed_source : c.IsClosed {P, Q} :=
    (e.isClosureEquiv.isClosed_image_iff {P, Q}).mp hclosed_image
  exact (c.isClosed_iff {P, Q}).mp hclosed_source

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
