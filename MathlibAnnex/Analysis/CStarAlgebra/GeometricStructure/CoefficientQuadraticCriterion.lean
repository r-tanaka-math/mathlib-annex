/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.AtomicMonotoneOrder
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplier
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.MonotoneCanonical
import MathlibAnnex.Analysis.CStarAlgebra.MonotoneWeakConvergence
import MathlibAnnex.Analysis.CStarAlgebra.QuadraticRange
import Mathlib.Tactic.NoncommRing

/-!
# The quadratic criterion on the actual atomic representation

The actual coefficient-class representation is nondegenerate and contains
every original pure-state class. Both properties are used. The positive
decreasing quadratic error has a literal full-bidual limit. Its atomic
value is zero by strong approximate-unit convergence; the proved monotone
atomic order reflection then makes its full-bidual value zero. Monotone
weak convergence gives the required original norm limit.

This is specific to the actual coefficient representation. The analogous
claim for an arbitrary faithful star embedding is false without additional
nondegeneracy and state information.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Filter Set Topology
open scoped CStarAlgebra
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector
attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix
attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

set_option maxHeartbeats 5800000 in
/-- Quadratic original-range recognition in the actual atomic Hilbert
representation. The coefficient representation's nondegeneracy is used
in the strong-limit step, not assumed of an arbitrary embedding. -/
theorem mem_range_coefficientAtomicRepresentation_of_star_mul_self_mem_of_forall_mul_mem
    (c : CoefficientAtomicHilbertSpace A →L[ℂ] CoefficientAtomicHilbertSpace A)
    (hc : star c * c ∈ Set.range (coefficientAtomicRepresentation (A := A)))
    (hleft : ∀ a : A, coefficientAtomicRepresentation (A := A) a * c ∈
      Set.range (coefficientAtomicRepresentation (A := A))) :
    c ∈ Set.range (coefficientAtomicRepresentation (A := A)) := by
  let f := coefficientAtomicRepresentation (A := A)
  have hf : Function.Injective f := coefficientAtomicRepresentation_injective
  have hfiso : Isometry f := NonUnitalStarAlgHom.isometry f hf
  have hfmono : Monotone f := (f.toOrderEmbedding hf).monotone
  obtain ⟨z, hz⟩ := hc
  change f z = star c * c at hz
  let s : Set A := {a | 0 ≤ a ∧ ‖a‖ < 1}
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  have hdir : DirectedOn (· ≤ ·) s := by
    have hs : s = {x : A | 0 ≤ x} ∩ Metric.ball 0 1 := by
      ext a
      simp only [s, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    rw [hs]
    exact _root_.CStarAlgebra.directedOn_nonneg_ball
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  have happrox : Tendsto (fun a : s => a.val) atTop
      (_root_.CStarAlgebra.approximateUnit A) := by
    apply (_root_.CStarAlgebra.hasBasis_approximateUnit A).tendsto_right_iff.mpr
    intro a ha
    filter_upwards [eventually_ge_atTop (⟨a, ha⟩ : s)] with b hb
    exact ⟨hb, by simpa only [Metric.mem_closedBall, dist_zero_right] using b.property.2.le⟩
  have hfe : ∀ a : s, f a.val ∈ Set.Icc 0 1 := by
    intro a
    have ha0 : 0 ≤ f a.val := by
      simpa only [map_zero] using hfmono a.property.1
    refine ⟨ha0, ?_⟩
    apply (_root_.CStarAlgebra.norm_le_one_iff_of_nonneg (f a.val) ha0).mp
    rw [NonUnitalStarAlgHom.norm_map f hf]
    exact a.property.2.le
  let b : s → A := fun a => Classical.choose (hleft (CFC.sqrt a.val))
  have hb : ∀ a : s, f (b a) = f (CFC.sqrt a.val) * c :=
    fun a => Classical.choose_spec (hleft (CFC.sqrt a.val))
  let d : s → A := fun a => z - star (b a) * b a
  have estimates {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (f : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (c : K →L[ℂ] K) (hf : Function.Injective f)
      (hfmono : Monotone f) (hz : f z = star c * c)
      (hfe : ∀ a : s, f a.val ∈ Set.Icc 0 1)
      (hb : ∀ a : s, f (b a) = f (CFC.sqrt a.val) * c) :
      (∀ a : s, f (d a) = star c * (1 - f a.val) * c) ∧
      (∀ a : s, 0 ≤ d a) ∧ Antitone d ∧ (∀ a : s, d a ≤ z) := by
    have hdval : ∀ a : s, f (d a) = star c * (1 - f a.val) * c := by
      intro a
      have hrootstar : star (f (CFC.sqrt a.val)) = f (CFC.sqrt a.val) := by
        have hrootpos : 0 ≤ f (CFC.sqrt a.val) := by
          simpa only [map_zero] using hfmono (CFC.sqrt_nonneg a.val)
        exact hrootpos.star_eq
      have hrootmul : f (CFC.sqrt a.val) * f (CFC.sqrt a.val) = f a.val := by
        rw [← map_mul, CFC.sqrt_mul_sqrt_self a.val a.property.1]
      calc
        f (d a) = f z - star (f (b a)) * f (b a) := by
          simp only [d, map_sub, map_mul, map_star]
        _ = star c * c - star (f (CFC.sqrt a.val) * c) *
            (f (CFC.sqrt a.val) * c) := by rw [hz, hb]
        _ = star c * c - star c * f a.val * c := by
          rw [star_mul, hrootstar]
          simp only [mul_assoc, ← hrootmul]
        _ = star c * (1 - f a.val) * c := by rw [mul_sub, mul_one, sub_mul]
    have hdpos : ∀ a : s, 0 ≤ d a := by
      intro a
      apply (NonUnitalStarAlgHom.map_le_map_iff f hf).mp
      rw [map_zero, hdval]
      exact star_left_conjugate_nonneg (sub_nonneg.mpr (hfe a).2) c
    have hdanti : Antitone d := by
      intro a b hab
      apply (NonUnitalStarAlgHom.map_le_map_iff f hf).mp
      rw [hdval, hdval]
      exact star_left_conjugate_le_conjugate (sub_le_sub_left (hfmono hab) 1) c
    have hdle : ∀ a : s, d a ≤ z := by
      intro a
      apply (NonUnitalStarAlgHom.map_le_map_iff f hf).mp
      have hm := star_left_conjugate_le_conjugate (sub_le_self (1 : _) (hfe a).1) c
      exact (hdval a).trans_le (hm.trans_eq
        ((congrArg (fun x => x * c) (mul_one (star c))).trans hz.symm))
    exact ⟨hdval, hdpos, hdanti, hdle⟩
  obtain ⟨hdval, hdpos, hdanti, hdle⟩ := estimates f c hf hfmono hz hfe hb
  obtain ⟨F, hFpos, hdweak⟩ :=
    Bidual.exists_weakStarCanonical_limit_of_antitone_of_nonneg_of_le d hdanti hdpos z hdle
  have hdstrong : ContinuousLinearMap.StronglyConverges (fun a : s => f (d a)) atTop 0 := by
    intro xi
    have he : Tendsto (fun a : s => f a.val (c xi)) atTop (𝓝 (c xi)) := by
      have h := ((stronglyConverges_approximateUnit f
        isNondegenerate_coefficientAtomicRepresentation) (c xi)).comp happrox
      simpa only [Function.comp_def, ContinuousLinearMap.one_apply] using! h
    have hgap : Tendsto (fun a : s => c xi - f a.val (c xi)) atTop (𝓝 0) := by
      simpa only [sub_self] using! (tendsto_const_nhds (x := c xi)).sub he
    have h := (star c).continuous.continuousAt.tendsto.comp hgap
    simp_rw [hdval]
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.zero_apply, map_zero, Function.comp_def] using! h
  have hdwot : Tendsto (fun a : s => ContinuousLinearMapWOT.ofCLM (f (d a))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension f F))) := by
    have h := (extension_weakStar_wotContinuous f).continuousAt.tendsto.comp hdweak
    change Tendsto (fun a : s => ContinuousLinearMapWOT.ofCLM
      (extension f (NormedSpace.inclusionInDoubleDual ℂ A (d a)))) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (extension f F))) at h
    simpa only [extension_canonical] using! h
  have hExt : extension f F = 0 :=
    congrArg ContinuousLinearMapWOT.toCLM (tendsto_nhds_unique hdwot hdstrong.tendsto_wot)
  have hatomic : (coefficientProductBidualExtension (A := A)) F = 0 := by
    apply OperatorBoundedProduct.diagonalRepresentation_injective
    exact (extension_coefficientAtomicRepresentation_eq_diagonal F).symm.trans
      (hExt.trans (map_zero (OperatorBoundedProduct.diagonalRepresentation
        (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)))).symm)
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  have hFnonpos : (bidualEnvelopingEquiv (A := A)) F ≤ 0 :=
    bidualEnvelopingEquiv_nonpos_of_antitone_of_atomic_nonpos d hdanti F
      (IsSelfAdjoint.of_nonneg hFpos) hdweak (fun q => by
        simpa only [hatomic, lp.coeFn_zero, Pi.zero_apply] using
          (le_rfl : (0 : CoefficientComponentHilbert q →L[ℂ] CoefficientComponentHilbert q) ≤ 0))
  have hFzero : F = 0 := by
    apply (bidualEnvelopingEquiv (A := A)).injective
    exact (le_antisymm hFnonpos hFpos).trans (bidualEnvelopingEquiv (A := A)).map_zero.symm
  have hdnorm : Tendsto d atTop (𝓝 0) :=
    _root_.CStarAlgebra.tendsto_zero_of_antitone_of_nonneg_of_weakStarCanonical
      d hdanti hdpos (by simpa only [hFzero, map_zero] using! hdweak)
  have hnorm := finishEstimate s d f c hf hfe hdval hdnorm
  exact hfiso.isClosedEmbedding.isClosed_range.mem_of_tendsto hnorm
    (Eventually.of_forall fun a => hleft a.val)
where
  finishEstimate {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (s : Set A) (d : s → A) (f : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (c : K →L[ℂ] K)
      (hf : Function.Injective f) (hfe : ∀ a : s, f a.val ∈ Set.Icc 0 1)
      (hdval : ∀ a : s, f (d a) = star c * (1 - f a.val) * c)
      (hdnorm : Tendsto d atTop (𝓝 0)) :
      Tendsto (fun a : s => f a.val * c) atTop (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    filter_upwards [Metric.tendsto_nhds.mp hdnorm ((ε / 2) ^ 2) (sq_pos_of_pos hhalf)] with e he
    have hsmall : ‖d e‖ < (ε / 2) ^ 2 := by
      simpa only [dist_zero_right] using he
    have hbound : ‖star c * (1 - f e.val) * c‖ ≤ (ε / 2) ^ 2 := by
      rw [← hdval, NonUnitalStarAlgHom.norm_map f hf]
      exact hsmall.le
    have hest := _root_.CStarAlgebra.norm_sub_mul_self_le c (hfe e).1
      (show f e.val ∈ Set.Icc (f e.val) 1 from ⟨le_rfl, (hfe e).2⟩)
      hhalf.le hbound
    rw [dist_comm, dist_eq_norm]
    exact hest.trans_lt (half_lt_self hε)

/-- The same quadratic criterion on the actual bounded coefficient
product, transported through its injective diagonal representation. -/
theorem mem_range_coefficientProductEmbedding_of_star_mul_self_mem_of_forall_mul_mem
    (c : CoefficientOperatorProduct A)
    (hc : star c * c ∈ Set.range (coefficientProductEmbedding (A := A)))
    (hleft : ∀ a : A, coefficientProductEmbedding (A := A) a * c ∈
      Set.range (coefficientProductEmbedding (A := A))) :
    c ∈ Set.range (coefficientProductEmbedding (A := A)) := by
  let D := OperatorBoundedProduct.diagonalRepresentation
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
  have hD : ∀ a : A, D ((coefficientProductEmbedding (A := A)) a) = (coefficientAtomicRepresentation (A := A)) a := by
    intro a
    simpa only [coefficientProductBidualExtension_canonical, extension_canonical] using
      (extension_coefficientAtomicRepresentation_eq_diagonal
        (NormedSpace.inclusionInDoubleDual ℂ A a)).symm
  have hquad : star (D c) * D c ∈ Set.range (coefficientAtomicRepresentation (A := A)) := by
    obtain ⟨z, hz⟩ := hc
    refine ⟨z, ?_⟩
    exact (hD z).symm.trans ((congrArg D hz).trans
      ((map_mul D (star c) c).trans (congrArg (fun x => x * D c) (map_star D c))))
  have hprod : ∀ a : A, (coefficientAtomicRepresentation (A := A)) a * D c ∈
      Set.range (coefficientAtomicRepresentation (A := A)) := by
    intro a
    obtain ⟨b, hb⟩ := hleft a
    refine ⟨b, ?_⟩
    exact (hD b).symm.trans ((congrArg D hb).trans
      ((map_mul D (coefficientProductEmbedding (A := A) a) c).trans
        (congrArg (fun x => x * D c) (hD a))))
  obtain ⟨a, ha⟩ :=
    mem_range_coefficientAtomicRepresentation_of_star_mul_self_mem_of_forall_mul_mem
      (D c) hquad hprod
  refine ⟨a, ?_⟩
  apply OperatorBoundedProduct.diagonalRepresentation_injective
  exact (hD a).trans ha

set_option maxHeartbeats 4650000 in
/-- Actual diagonal values for the same selfadjoint atomic operator and
its square recover both original-algebra multiplier actions. -/
theorem mem_rangeIdealizer_coefficientProductEmbedding_of_isSelfAdjoint_of_quadratic_of_square_quadratic
    (X : CoefficientOperatorProduct A) (hX : IsSelfAdjoint X)
    (hquad : ∀ a : A,
      star (coefficientProductEmbedding (A := A) a) * X * (coefficientProductEmbedding (A := A)) a ∈
        Set.range (coefficientProductEmbedding (A := A)))
    (hsquare : ∀ a : A,
      star (coefficientProductEmbedding (A := A) a) * (X * X) * (coefficientProductEmbedding (A := A)) a ∈
        Set.range (coefficientProductEmbedding (A := A))) :
    X ∈ (coefficientProductEmbedding (A := A)).rangeIdealizer := by
  have via {D : Type u} [NonUnitalCStarAlgebra D] (f : A →⋆ₙₐ[ℂ] D) (X : D)
      (hX : IsSelfAdjoint X)
      (hquad : ∀ a : A, star (f a) * X * f a ∈ Set.range f)
      (hsquare : ∀ a : A, star (f a) * (X * X) * f a ∈ Set.range f)
      (recognize : ∀ c : D, star c * c ∈ Set.range f →
        (∀ a : A, f a * c ∈ Set.range f) → c ∈ Set.range f) :
      X ∈ f.rangeIdealizer := by
    have hquasi : ∀ a b : A, f a * X * f b ∈ Set.range f :=
      f.mul_mul_mem_range_of_quadratic X hquad
    have hsquasi : ∀ a b : A, f a * (X * X) * f b ∈ Set.range f :=
      f.mul_mul_mem_range_of_quadratic (X * X) hsquare
    have hleft : ∀ a : A, X * f a ∈ Set.range f := by
      intro a
      apply recognize (X * f a)
      · simpa only [star_mul, map_star, hX.star_eq, mul_assoc] using hsquasi (star a) a
      · intro b
        simpa only [mul_assoc] using hquasi b a
    refine ⟨hleft, ?_⟩
    intro a
    obtain ⟨b, hb⟩ := hleft (star a)
    refine ⟨star b, ?_⟩
    rw [map_star, hb, star_mul, map_star, star_star, hX.star_eq]
  exact via (coefficientProductEmbedding (A := A)) X hX hquad hsquare
    (mem_range_coefficientProductEmbedding_of_star_mul_self_mem_of_forall_mul_mem (A := A))

/-- The actual native multiplier range follows from the independently
proved diagonal and square-diagonal original values. This uses the fixed
existing inverse `DoubleCentralizer.ofIdealizer`. -/
theorem mem_range_coefficientMultiplierEmbedding_of_isSelfAdjoint_of_quadratic_of_square_quadratic
    (X : CoefficientOperatorProduct A) (hX : IsSelfAdjoint X)
    (hquad : ∀ a : A,
      star (coefficientProductEmbedding (A := A) a) * X * (coefficientProductEmbedding (A := A)) a ∈
        Set.range (coefficientProductEmbedding (A := A)))
    (hsquare : ∀ a : A,
      star (coefficientProductEmbedding (A := A) a) * (X * X) * (coefficientProductEmbedding (A := A)) a ∈
        Set.range (coefficientProductEmbedding (A := A))) :
    X ∈ Set.range (coefficientMultiplierEmbedding (A := A)) :=
  (mem_range_coefficientMultiplierEmbedding_iff X).mpr
    (mem_rangeIdealizer_coefficientProductEmbedding_of_isSelfAdjoint_of_quadratic_of_square_quadratic
      X hX hquad hsquare)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
