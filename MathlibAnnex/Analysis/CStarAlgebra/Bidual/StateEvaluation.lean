/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.Akemann
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.PureState
import MathlibAnnex.Analysis.CStarAlgebra.PureState
import MathlibAnnex.Analysis.Convex.LinearMapSemicontinuous
import MathlibAnnex.Topology.Order.SemicontinuousNet

/-!
# State evaluations of open and closed bidual projections

Compactness is used on the state space of the unitization. Before evaluating
a closed projection we sandwich it by an actual original-algebra element.
Consequently the complementary unit term is the continuous evaluation at
`star a * a`; no continuity of the norm of a restricted state is assumed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ComplexOrder Convex
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

local instance weakDualIsScalarTower : IsScalarTower ℝ ℂ (WeakDual ℂ (Unitization ℂ A)) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ (Unitization ℂ A)))

local instance weakDualLocallyConvexSpace :
    LocallyConvexSpace ℝ (WeakDual ℂ (Unitization ℂ A)) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℂ (Unitization ℂ A))))

/-- Real evaluation of an actual bidual element on a restricted unitization
functional. This is a linear map, with no continuity claim. -/
def weakUnitizationEvaluation (F : StrongDual ℂ (StrongDual ℂ A)) :
    WeakDual ℂ (Unitization ℂ A) →ₗ[ℝ] ℝ where
  toFun phi := (F (unitizationRestriction phi.toStrongDual)).re
  map_add' phi psi := by
    have h : unitizationRestriction (phi + psi).toStrongDual =
        unitizationRestriction phi.toStrongDual + unitizationRestriction psi.toStrongDual := by
      ext a
      rfl
    change (F (unitizationRestriction (phi + psi).toStrongDual)).re = _
    rw [h, map_add, Complex.add_re]
  map_smul' r phi := by
    have h : unitizationRestriction (r • phi).toStrongDual =
        r • unitizationRestriction phi.toStrongDual := by
      ext a
      rfl
    change (F (unitizationRestriction (r • phi).toStrongDual)).re = _
    rw [h, ContinuousLinearMap.map_smul_of_tower]
    simp only [Complex.real_smul, smul_eq_mul, RingHom.id_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]

@[simp]
theorem weakUnitizationEvaluation_apply (F : StrongDual ℂ (StrongDual ℂ A))
    (phi : WeakDual ℂ (Unitization ℂ A)) :
    weakUnitizationEvaluation F phi = (F (unitizationRestriction phi.toStrongDual)).re := rfl

@[simp]
theorem weakUnitizationEvaluation_canonical (a : A)
    (phi : WeakDual ℂ (Unitization ℂ A)) :
    weakUnitizationEvaluation (NormedSpace.inclusionInDoubleDual ℂ A a) phi =
      (phi (Unitization.inr a)).re := rfl

theorem continuous_weakUnitizationEvaluation_canonical (a : A) :
    Continuous (weakUnitizationEvaluation (NormedSpace.inclusionInDoubleDual ℂ A a)) :=
  Complex.continuous_re.comp (WeakDual.eval_continuous (Unitization.inr a))

@[simp]
theorem weakUnitizationEvaluation_add (F G : StrongDual ℂ (StrongDual ℂ A))
    (phi : WeakDual ℂ (Unitization ℂ A)) :
    weakUnitizationEvaluation (F + G) phi =
      weakUnitizationEvaluation F phi + weakUnitizationEvaluation G phi := rfl

@[simp]
theorem weakUnitizationEvaluation_sub (F G : StrongDual ℂ (StrongDual ℂ A))
    (phi : WeakDual ℂ (Unitization ℂ A)) :
    weakUnitizationEvaluation (F - G) phi =
      weakUnitizationEvaluation F phi - weakUnitizationEvaluation G phi := rfl

/-- An increasing actual original-algebra net gives lower semicontinuity
of its specified weak-star limit on unitization states. -/
theorem lowerSemicontinuousOn_weakUnitizationEvaluation_of_monotone
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (n : ι → A) (hn : Monotone n) (F : StrongDual ℂ (StrongDual ℂ A))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (n i))) atTop
      (𝓝 (StrongDual.toWeakDual F))) :
    LowerSemicontinuousOn (weakUnitizationEvaluation F)
      (weakStateSpace (Unitization ℂ A)) := by
  apply lowerSemicontinuousOn_of_monotone_tendsto
    (fun i phi => (phi (Unitization.inr (n i))).re)
  · intro i
    exact (Complex.continuous_re.comp (WeakDual.eval_continuous _)).continuousOn
  · intro phi hphi i j hij
    have h := (Complex.nonneg_iff.mp (unitizationRestriction_nonnegative
      phi.toStrongDual hphi _ (sub_nonneg.mpr (hn hij)))).1
    simpa only [map_sub, unitizationRestriction_apply, Complex.sub_re, sub_nonneg] using! h
  · intro phi _
    have h := (WeakDual.eval_continuous (unitizationRestriction phi.toStrongDual)).continuousAt.tendsto.comp hlim
    exact Complex.continuous_re.continuousAt.tendsto.comp h

/-- A decreasing actual original-algebra net gives upper semicontinuity
of its specified weak-star limit. Positivity of the terms is not required. -/
theorem upperSemicontinuousOn_weakUnitizationEvaluation_of_antitone
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (n : ι → A) (hn : Antitone n) (F : StrongDual ℂ (StrongDual ℂ A))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (n i))) atTop
      (𝓝 (StrongDual.toWeakDual F))) :
    UpperSemicontinuousOn (weakUnitizationEvaluation F)
      (weakStateSpace (Unitization ℂ A)) := by
  apply upperSemicontinuousOn_of_antitone_tendsto
    (fun i phi => (phi (Unitization.inr (n i))).re)
  · intro i
    exact (Complex.continuous_re.comp (WeakDual.eval_continuous _)).continuousOn
  · intro phi hphi i j hij
    have h := (Complex.nonneg_iff.mp (unitizationRestriction_nonnegative
      phi.toStrongDual hphi _ (sub_nonneg.mpr (hn hij)))).1
    simpa only [map_sub, unitizationRestriction_apply, Complex.sub_re, sub_nonneg] using! h
  · intro phi _
    have h := (WeakDual.eval_continuous (unitizationRestriction phi.toStrongDual)).continuousAt.tendsto.comp hlim
    exact Complex.continuous_re.continuousAt.tendsto.comp h

/-- The actual bidual sandwich `a* F a`, with the original element on
both sides and with the Arens product in its fixed order. -/
def quadraticBidual (a : A) (F : StrongDual ℂ (StrongDual ℂ A)) :
    StrongDual ℂ (StrongDual ℂ A) :=
  arensProduct (NormedSpace.inclusionInDoubleDual ℂ A (star a))
    (arensProduct F (NormedSpace.inclusionInDoubleDual ℂ A a))

theorem quadraticBidual_apply (a : A) (F : StrongDual ℂ (StrongDual ℂ A))
    (f : StrongDual ℂ A) :
    quadraticBidual a F f =
      F (f.comp ((ContinuousLinearMap.mul ℂ A (star a)).comp
        ((ContinuousLinearMap.mul ℂ A).flip a))) := by
  rw [quadraticBidual, arensProduct_canonical_left, arensProduct_canonical_right]
  rfl

@[simp]
theorem quadraticBidual_canonical (a b : A) :
    quadraticBidual a (NormedSpace.inclusionInDoubleDual ℂ A b) =
      NormedSpace.inclusionInDoubleDual ℂ A (star a * b * a) := by
  simp only [quadraticBidual, arensProduct_canonical, mul_assoc]

@[simp]
theorem quadraticBidual_bidualUnit (a : A) :
    quadraticBidual a (bidualUnit (A := A)) =
      NormedSpace.inclusionInDoubleDual ℂ A (star a * a) := by
  rw [quadraticBidual, arensProduct_bidualUnit_left, arensProduct_canonical]

@[simp]
theorem quadraticBidual_add (a : A) (F G : StrongDual ℂ (StrongDual ℂ A)) :
    quadraticBidual a (F + G) = quadraticBidual a F + quadraticBidual a G := by
  ext f
  simp only [quadraticBidual_apply, ContinuousLinearMap.add_apply]

@[simp]
theorem quadraticBidual_sub (a : A) (F G : StrongDual ℂ (StrongDual ℂ A)) :
    quadraticBidual a (F - G) = quadraticBidual a F - quadraticBidual a G := by
  ext f
  simp only [quadraticBidual_apply, ContinuousLinearMap.sub_apply]

theorem weakUnitizationEvaluation_quadratic_complement
    (a : A) (F : StrongDual ℂ (StrongDual ℂ A))
    (phi : WeakDual ℂ (Unitization ℂ A)) :
    weakUnitizationEvaluation (quadraticBidual a (complement F)) phi =
      (phi (Unitization.inr (star a * a))).re -
        weakUnitizationEvaluation (quadraticBidual a F) phi := by
  simp only [complement, quadraticBidual_sub, quadraticBidual_bidualUnit,
    weakUnitizationEvaluation_sub, weakUnitizationEvaluation_canonical]

/-- Evaluation of an open projection, after an actual original sandwich,
is lower semicontinuous on the compact unitization state carrier. -/
theorem lowerSemicontinuousOn_weakUnitizationEvaluation_quadratic_of_isAkemannOpen
    {p : StrongDual ℂ (StrongDual ℂ A)} (hp : IsAkemannOpen p) (a : A) :
    LowerSemicontinuousOn (weakUnitizationEvaluation (quadraticBidual a p))
      (weakStateSpace (Unitization ℂ A)) := by
  obtain ⟨_, s, hne, hdir, hpos, hlim⟩ := hp
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  let g : s → WeakDual ℂ (Unitization ℂ A) → ℝ :=
    fun b phi => (phi (Unitization.inr (star a * b.val * a))).re
  apply lowerSemicontinuousOn_of_monotone_tendsto g
  · intro b
    exact (Complex.continuous_re.comp (WeakDual.eval_continuous _)).continuousOn
  · intro phi hphi b c hbc
    have hc : 0 ≤ star a * (c.val - b.val) * a :=
      star_left_conjugate_nonneg (sub_nonneg.mpr (show b.val ≤ c.val from hbc)) a
    have hp := (Complex.nonneg_iff.mp
      (unitizationRestriction_nonnegative phi.toStrongDual hphi _ hc)).1
    have he : (unitizationRestriction phi.toStrongDual
        (star a * (c.val - b.val) * a)).re = g c phi - g b phi := by
      simp only [mul_sub, sub_mul, map_sub, Complex.sub_re]
      rfl
    rw [he] at hp
    exact sub_nonneg.mp hp
  · intro phi _
    let f : StrongDual ℂ A := (unitizationRestriction phi.toStrongDual).comp
      ((ContinuousLinearMap.mul ℂ A (star a)).comp
        ((ContinuousLinearMap.mul ℂ A).flip a))
    have ht := (WeakDual.eval_continuous f).continuousAt.tendsto.comp hlim
    have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
    simpa only [g, f, weakUnitizationEvaluation_apply, quadraticBidual_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.flip_apply, unitizationRestriction_apply, mul_assoc, Function.comp_def] using! hr

/-- Closed projection sandwiches are upper semicontinuous. The upper
approximants are actual `a* a - a* b a` in the original algebra. -/
theorem upperSemicontinuousOn_weakUnitizationEvaluation_quadratic_of_isAkemannClosed
    {p : StrongDual ℂ (StrongDual ℂ A)} (hp : IsAkemannClosed p) (a : A) :
    UpperSemicontinuousOn (weakUnitizationEvaluation (quadraticBidual a p))
      (weakStateSpace (Unitization ℂ A)) := by
  have hl := lowerSemicontinuousOn_weakUnitizationEvaluation_quadratic_of_isAkemannOpen hp a
  intro phi hphi r hr
  let c : WeakDual ℂ (Unitization ℂ A) → ℝ :=
    fun psi => (psi (Unitization.inr (star a * a))).re
  let q := weakUnitizationEvaluation (quadraticBidual a (complement p))
  have hid (psi : WeakDual ℂ (Unitization ℂ A)) :
      c psi - q psi = weakUnitizationEvaluation (quadraticBidual a p) psi := by
    unfold q
    rw [weakUnitizationEvaluation_quadratic_complement]
    dsimp [c]
    ring
  let e := (r - weakUnitizationEvaluation (quadraticBidual a p) phi) / 2
  have he : 0 < e := half_pos (sub_pos.mpr hr)
  have hc : ∀ᶠ psi in 𝓝[weakStateSpace (Unitization ℂ A)] phi, c psi < c phi + e :=
    ((Complex.continuous_re.comp (WeakDual.eval_continuous _)).continuousWithinAt).eventually (eventually_lt_nhds (lt_add_of_pos_right _ he))
  have hq : ∀ᶠ psi in 𝓝[weakStateSpace (Unitization ℂ A)] phi, q phi - e < q psi :=
    hl phi hphi _ (sub_lt_self _ he)
  filter_upwards [hc, hq] with psi hcpsi hqpsi
  rw [← hid psi]
  have hphiEq := hid phi
  dsimp [e] at *
  linarith

/-- The ordinary weak-star unitization state carrier is compact, also
when the original algebra has no unit or is the zero algebra. -/
theorem isCompact_weakUnitizationStateSpace :
    IsCompact (weakStateSpace (Unitization ℂ A)) := by
  apply (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := Unitization ℂ A) 0 1).of_isClosed_subset isClosed_weakStateSpace
  intro phi hphi
  simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using
    norm_le_one_of_mem_weakStateSpace hphi

/-- Extremality is unaffected by the weak/strong dual type synonym.
Only the algebraic state carrier and its real segments enter this lemma. -/
theorem isPureState_of_mem_extremePoints_weakUnitizationStateSpace
    {phi : WeakDual ℂ (Unitization ℂ A)}
    (hphi : phi ∈ (weakStateSpace (Unitization ℂ A)).extremePoints ℝ) :
    IsPureState (Unitization ℂ A) phi.toStrongDual := by
  rw [IsPureState, mem_extremePoints_iff_left]
  rw [mem_extremePoints_iff_left] at hphi
  refine ⟨hphi.1, ?_⟩
  intro alpha halpha beta hbeta hseg
  let alpha' : WeakDual ℂ (Unitization ℂ A) := StrongDual.toWeakDual alpha
  let beta' : WeakDual ℂ (Unitization ℂ A) := StrongDual.toWeakDual beta
  have hs : phi ∈ openSegment ℝ alpha' beta' := by
    obtain ⟨s, t, hs, ht, hst, hconv⟩ := hseg
    refine ⟨s, t, hs, ht, hst, ?_⟩
    apply DFunLike.ext
    intro b
    exact congrArg (fun f : StrongDual ℂ (Unitization ℂ A) => f b) hconv
  have h := hphi.2 alpha' halpha beta' hbeta hs
  apply ContinuousLinearMap.ext
  intro b
  exact congrArg (fun f : WeakDual ℂ (Unitization ℂ A) => f b) h

/-- For an upper semicontinuous actual bidual evaluation, a bound on all
pure nonunital states extends to every unitization state. The zero
restriction of the scalar unitization state is handled separately. -/
theorem weakUnitizationEvaluation_le_of_forall_pureNonUnitalState
    (F : StrongDual ℂ (StrongDual ℂ A))
    (husc : UpperSemicontinuousOn (weakUnitizationEvaluation F)
      (weakStateSpace (Unitization ℂ A)))
    (hpure : ∀ omega : PureNonUnitalState A, (F omega.val).re ≤ 0) :
    ∀ phi ∈ weakStateSpace (Unitization ℂ A), weakUnitizationEvaluation F phi ≤ 0 := by
  apply (weakUnitizationEvaluation F).le_of_forall_mem_extremePoints_of_upperSemicontinuousOn
      isCompact_weakUnitizationStateSpace husc
  intro phi hphi
  by_cases hzero : unitizationRestriction phi.toStrongDual = 0
  · simp only [weakUnitizationEvaluation_apply, hzero, map_zero, Complex.zero_re, le_refl]
  · exact hpure ⟨unitizationRestriction phi.toStrongDual,
      isPureNonUnitalState_unitizationRestriction phi.toStrongDual
        (isPureState_of_mem_extremePoints_weakUnitizationStateSpace hphi) hzero⟩

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
