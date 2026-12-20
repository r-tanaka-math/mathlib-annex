/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.Akemann
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.Bidual
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.Idealizer
import MathlibAnnex.Analysis.CStarAlgebra.MonotoneWeakConvergence
import MathlibAnnex.Analysis.CStarAlgebra.QuadraticRange
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# A quadratic criterion in the actual enveloping algebra

If `A c` is contained in the actual image of `A` and `c* c` belongs to that
image, then `c` itself belongs to the image. The proof uses the positive
contractive approximate unit of the original, possibly nonunital algebra.
Its positive quadratic error is an actual decreasing net in `A`; weak-star
convergence to zero and monotone weak convergence give norm convergence.

Consequently a selfadjoint quasi-multiplier whose square is again a
quasi-multiplier is an actual multiplier. All statements retain the same
ambient operator. No separability, unit, or nonzero hypothesis is added.
-/

set_option autoImplicit false
set_option maxHeartbeats 3800000
open scoped CStarAlgebra
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open Filter Set Topology
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Complex polarization turns actual diagonal quadratic values into
actual mixed sandwich values. This is an algebraic statement and does
not require selfadjointness of the specified operator. -/
theorem envelopingInclusion_mul_mul_mem_range_of_quadratic
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (hquad : ∀ a : A,
      star (envelopingInclusion (A := A) a) * X * envelopingInclusion (A := A) a ∈
        Set.range (envelopingInclusion (A := A)))
    (a b : A) :
    envelopingInclusion (A := A) a * X * envelopingInclusion (A := A) b ∈
      Set.range (envelopingInclusion (A := A)) :=
  NonUnitalStarAlgHom.mul_mul_mem_range_of_quadratic (envelopingInclusion (A := A)) X hquad a b

/-- The quadratic original-range criterion. The algebra element recovered
is a preimage of the specified operator `c`, not an abstractly isomorphic
representative. -/
theorem mem_range_envelopingInclusion_of_star_mul_self_mem_of_forall_mul_mem
    (c : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (hc : star c * c ∈ Set.range (envelopingInclusion (A := A)))
    (hleft : ∀ a : A,
      envelopingInclusion (A := A) a * c ∈ Set.range (envelopingInclusion (A := A))) :
    c ∈ Set.range (envelopingInclusion (A := A)) := by
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (f : A →⋆ₙₐ[ℂ] M.toStarSubalgebra) (hinj : Function.Injective f)
      (E : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
      (hcanon : ∀ a : A, E (NormedSpace.inclusionInDoubleDual ℂ A a) = f a)
      (hprod : ∀ F G : StrongDual ℂ (StrongDual ℂ A), E (arensProduct F G) = E F * E G)
      (hstar : ∀ F : StrongDual ℂ (StrongDual ℂ A), E (bidualStar F) = star (E F))
      (hone : E (bidualUnit (A := A)) = 1)
      (c : M.toStarSubalgebra)
      (hc : star c * c ∈ Set.range f)
      (hleft : ∀ a : A,
        f a * c ∈ Set.range f) :
      c ∈ Set.range f := by
    letI : StarOrderedRing M.toStarSubalgebra :=
      Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
    have hf : Function.Injective f := hinj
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
    have hunit : Tendsto (fun a : s => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A a.val)) atTop
        (𝓝 (StrongDual.toWeakDual (bidualUnit (A := A)))) :=
      Bidual.tendsto_weakStar_canonical_approximateUnit.comp happrox
    have hfe : ∀ a : s, f a.val ∈ Set.Icc 0 1 := by
      intro a
      have ha0 : 0 ≤ f a.val := by
        simpa only [map_zero] using! hfmono a.property.1
      refine ⟨ha0, ?_⟩
      apply (_root_.CStarAlgebra.norm_le_one_iff_of_nonneg (f a.val) ha0).mp
      rw [NonUnitalStarAlgHom.norm_map f hf]
      exact a.property.2.le
    let b : s → A := fun a => Classical.choose (hleft (CFC.sqrt a.val))
    have hb : ∀ a : s, f (b a) = f (CFC.sqrt a.val) * c :=
      fun a => Classical.choose_spec (hleft (CFC.sqrt a.val))
    let d : s → A := fun a => z - star (b a) * b a
    have hdval : ∀ a : s, f (d a) = star c * (1 - f a.val) * c := by
      intro a
      have hrootstar : star (f (CFC.sqrt a.val)) = f (CFC.sqrt a.val) := by
        have hrootpos : 0 ≤ f (CFC.sqrt a.val) := by
          simpa only [map_zero] using! hfmono (CFC.sqrt_nonneg a.val)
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
        _ = star c * (1 - f a.val) * c := by noncomm_ring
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
    let F : StrongDual ℂ (StrongDual ℂ A) := E.symm c
    have hdcanonical : ∀ a : s, NormedSpace.inclusionInDoubleDual ℂ A (d a) =
        arensProduct (arensProduct (bidualStar F)
          (bidualUnit - NormedSpace.inclusionInDoubleDual ℂ A a.val)) F := by
      intro a
      apply E.injective
      simp only [hcanon, hprod,
        hstar, LinearIsometryEquiv.map_sub, hone,
        F, LinearIsometryEquiv.apply_symm_apply]
      exact hdval a
    have hzero : arensProduct (arensProduct (bidualStar F) 0) F = 0 := by
      apply E.injective
      simp only [hprod, LinearIsometryEquiv.map_zero, mul_zero, zero_mul]
    have hdiff : Tendsto (fun a : s => StrongDual.toWeakDual
        (bidualUnit (A := A) - NormedSpace.inclusionInDoubleDual ℂ A a.val))
        atTop (𝓝 0) := by
      change Tendsto (fun a : s => StrongDual.toWeakDual (bidualUnit (A := A)) -
        StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a.val)) atTop (𝓝 0)
      simpa only [sub_self] using! (tendsto_const_nhds (x := StrongDual.toWeakDual (bidualUnit (A := A)))).sub hunit
    have hdweak : Tendsto (fun a : s => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A (d a))) atTop (𝓝 0) := by
      have h₁ := (Bidual.continuous_arensProduct_right (bidualStar F)).continuousAt.tendsto.comp hdiff
      have h₂ := (MathlibAnnex.RepresentedBidual.continuous_arensProduct_left F).continuousAt.tendsto.comp h₁
      simpa only [Function.comp_def, StrongDual.toStrongDual_toWeakDual, map_zero,
        ← hdcanonical, hzero] using! h₂
    have hdnorm : Tendsto d atTop (𝓝 0) :=
      _root_.CStarAlgebra.tendsto_zero_of_antitone_of_nonneg_of_weakStarCanonical
        d hdanti hdpos hdweak
    have hnorm : Tendsto (fun a : s => f a.val * c) atTop (𝓝 c) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hhalf : 0 < ε / 2 := half_pos hε
      filter_upwards [Metric.tendsto_nhds.mp hdnorm ((ε / 2) ^ 2) (sq_pos_of_pos hhalf)] with e ha
      have hsmall : ‖d e‖ < (ε / 2) ^ 2 := by
        simpa only [dist_zero_right] using! ha
      have hbound : ‖star c * (1 - f e.val) * c‖ ≤ (ε / 2) ^ 2 := by
        rw [← hdval, NonUnitalStarAlgHom.norm_map f hf]
        exact hsmall.le
      have hest := _root_.CStarAlgebra.norm_sub_mul_self_le c (hfe e).1
        (show f e.val ∈ Set.Icc (f e.val) 1 from ⟨le_rfl, (hfe e).2⟩)
        hhalf.le hbound
      simpa only [dist_eq_norm, norm_sub_rev] using hest.trans_lt (half_lt_self hε)
    exact hfiso.isClosedEmbedding.isClosed_range.mem_of_tendsto hnorm
      (Eventually.of_forall fun a => hleft a.val)
  have result := bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (envelopingInclusion (A := A))
    (envelopingInclusion_injective (A := A)) (bidualEnvelopingEquiv (A := A))
    (bidualEnvelopingEquiv_canonical (A := A)) (bidualEnvelopingEquiv_arensProduct (A := A))
    (bidualEnvelopingEquiv_bidualStar (A := A)) (bidualEnvelopingEquiv_bidualUnit (A := A))
    c hc hleft
  exact result

/-- Quasi-multiplier sandwich values and a quadratic sandwich value give
the actual left product with each specified original element. -/
theorem mul_envelopingInclusion_mem_range_of_quasi_of_quadratic
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (hquasi : ∀ a b : A,
      envelopingInclusion (A := A) a * X * envelopingInclusion (A := A) b ∈
        Set.range (envelopingInclusion (A := A)))
    (hquad : ∀ a : A,
      star (envelopingInclusion (A := A) a) * (star X * X) * envelopingInclusion (A := A) a ∈
        Set.range (envelopingInclusion (A := A)))
    (a : A) :
    X * envelopingInclusion (A := A) a ∈
      Set.range (envelopingInclusion (A := A)) := by
  apply mem_range_envelopingInclusion_of_star_mul_self_mem_of_forall_mul_mem
    (X * envelopingInclusion (A := A) a)
  · simpa only [star_mul, mul_assoc] using hquad a
  · intro b
    simpa only [mul_assoc] using hquasi b a

/-- A selfadjoint quasi-multiplier whose square is a quasi-multiplier
idealizes the actual original algebra on both sides. -/
theorem mem_rangeIdealizer_of_isSelfAdjoint_of_quasi_of_square_quasi
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (hX : IsSelfAdjoint X)
    (hquasi : ∀ a b : A,
      envelopingInclusion (A := A) a * X * envelopingInclusion (A := A) b ∈
        Set.range (envelopingInclusion (A := A)))
    (hsquare : ∀ a b : A,
      envelopingInclusion (A := A) a * (X * X) * envelopingInclusion (A := A) b ∈
        Set.range (envelopingInclusion (A := A))) :
    X ∈ (envelopingInclusion (A := A)).rangeIdealizer := by
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (f : A →⋆ₙₐ[ℂ] M.toStarSubalgebra)
      (step : ∀ (X : M.toStarSubalgebra)
    (hquasi : ∀ a b : A,
      f a * X * f b ∈
        Set.range f)
    (hquad : ∀ a : A,
      star (f a) * (star X * X) * f a ∈
        Set.range f)
    (a : A),
    X * f a ∈ Set.range f)
      (X : M.toStarSubalgebra)
      (hX : IsSelfAdjoint X)
      (hquasi : ∀ a b : A,
        f a * X * f b ∈
          Set.range f)
      (hsquare : ∀ a b : A,
        f a * (X * X) * f b ∈
          Set.range f) :
      X ∈ f.rangeIdealizer := by
    have hleft : ∀ a : A, X * f a ∈
        Set.range f := by
      apply step X hquasi
      intro a
      simpa only [map_star, hX.star_eq, mul_assoc] using hsquare (star a) a
    refine ⟨hleft, ?_⟩
    intro a
    obtain ⟨b, hb⟩ := hleft (star a)
    refine ⟨star b, ?_⟩
    rw [map_star, hb, star_mul, map_star, star_star, hX.star_eq]
  have result := bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (envelopingInclusion (A := A))
    (mul_envelopingInclusion_mem_range_of_quasi_of_quadratic (A := A)) X hX hquasi hsquare
  exact result

/-- The idealizer construction has exactly the specified operator as its
actual enveloping-algebra value. Equality follows from its original left
action and the original approximate unit, not from an unrelated choice of
a multiplier realization. -/
theorem bidualEnvelopingEquiv_bidualValue_ofIdealizer
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (hX : X ∈ (envelopingInclusion (A := A)).rangeIdealizer) :
    bidualEnvelopingEquiv (A := A)
      ((DoubleCentralizer.ofIdealizer (envelopingInclusion (A := A))
        (NonUnitalStarAlgHom.isometry _ envelopingInclusion_injective) X hX).bidualValue) = X := by
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (f : A →⋆ₙₐ[ℂ] M.toStarSubalgebra) (hinj : Function.Injective f)
      (E : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
      (hcanon : ∀ a : A, E (NormedSpace.inclusionInDoubleDual ℂ A a) = f a)
      (hprod : ∀ F G : StrongDual ℂ (StrongDual ℂ A), E (arensProduct F G) = E F * E G)
      (X : M.toStarSubalgebra)
      (hX : X ∈ f.rangeIdealizer) :
      E
        ((DoubleCentralizer.ofIdealizer f
          (NonUnitalStarAlgHom.isometry _ hinj) X hX).bidualValue) = X := by
    let hf : Isometry f := NonUnitalStarAlgHom.isometry f hinj
    let m : DoubleCentralizer ℂ A := DoubleCentralizer.ofIdealizer f hf X hX
    let F : StrongDual ℂ (StrongDual ℂ A) := E.symm X
    have heq : ∀ a : A,
        arensProduct m.bidualValue (NormedSpace.inclusionInDoubleDual ℂ A a) =
          arensProduct F (NormedSpace.inclusionInDoubleDual ℂ A a) := by
      intro a
      rw [DoubleCentralizer.bidualValue_mul_canonical]
      apply E.injective
      simp only [hcanon, hprod,
        F, LinearIsometryEquiv.apply_symm_apply]
      exact DoubleCentralizer.map_ofIdealizer_fst f hf X hX a
    have hlimm : Tendsto (fun a : A => StrongDual.toWeakDual
        (arensProduct m.bidualValue (NormedSpace.inclusionInDoubleDual ℂ A a)))
        (_root_.CStarAlgebra.approximateUnit A) (𝓝 (StrongDual.toWeakDual m.bidualValue)) := by
      have h := (Bidual.continuous_arensProduct_right m.bidualValue).continuousAt.tendsto.comp
        (Bidual.tendsto_weakStar_canonical_approximateUnit (A := A))
      change Tendsto (fun a : A => StrongDual.toWeakDual
        (arensProduct m.bidualValue (NormedSpace.inclusionInDoubleDual ℂ A a)))
        (_root_.CStarAlgebra.approximateUnit A)
        (𝓝 (StrongDual.toWeakDual (arensProduct m.bidualValue (bidualUnit (A := A))))) at h
      simpa only [arensProduct_bidualUnit_right] using! h
    have hlimF : Tendsto (fun a : A => StrongDual.toWeakDual
        (arensProduct F (NormedSpace.inclusionInDoubleDual ℂ A a)))
        (_root_.CStarAlgebra.approximateUnit A) (𝓝 (StrongDual.toWeakDual F)) := by
      have h := (Bidual.continuous_arensProduct_right F).continuousAt.tendsto.comp
        (Bidual.tendsto_weakStar_canonical_approximateUnit (A := A))
      change Tendsto (fun a : A => StrongDual.toWeakDual
        (arensProduct F (NormedSpace.inclusionInDoubleDual ℂ A a)))
        (_root_.CStarAlgebra.approximateUnit A)
        (𝓝 (StrongDual.toWeakDual (arensProduct F (bidualUnit (A := A))))) at h
      simpa only [arensProduct_bidualUnit_right] using! h
    have heqfun : (fun a : A => StrongDual.toWeakDual
        (arensProduct m.bidualValue (NormedSpace.inclusionInDoubleDual ℂ A a))) =
        (fun a : A => StrongDual.toWeakDual
          (arensProduct F (NormedSpace.inclusionInDoubleDual ℂ A a))) :=
      funext fun a => congrArg StrongDual.toWeakDual (heq a)
    rw [heqfun] at hlimm
    have hmF : m.bidualValue = F :=
      StrongDual.toWeakDual.injective (tendsto_nhds_unique hlimm hlimF)
    change E m.bidualValue = X
    rw [hmF]
    exact E.apply_symm_apply X
  have result := bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (envelopingInclusion (A := A))
    (envelopingInclusion_injective (A := A)) (bidualEnvelopingEquiv (A := A))
    (bidualEnvelopingEquiv_canonical (A := A)) (bidualEnvelopingEquiv_arensProduct (A := A)) X hX
  exact result

/-- Exact range equality between native multiplier values and the
idealizer of the literal original image. -/
theorem mem_range_bidualEnvelopingEquiv_bidualValue_iff_rangeIdealizer
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra) :
    X ∈ Set.range (fun m : DoubleCentralizer ℂ A =>
      bidualEnvelopingEquiv (A := A) m.bidualValue) ↔
      X ∈ (envelopingInclusion (A := A)).rangeIdealizer := by
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (f : A →⋆ₙₐ[ℂ] M.toStarSubalgebra) (hinj : Function.Injective f)
      (E : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
      (hcanon : ∀ a : A, E (NormedSpace.inclusionInDoubleDual ℂ A a) = f a)
      (hprod : ∀ F G : StrongDual ℂ (StrongDual ℂ A), E (arensProduct F G) = E F * E G)
      (ideal : ∀ (X : M.toStarSubalgebra)
          (hX : X ∈ f.rangeIdealizer),
          E
            ((DoubleCentralizer.ofIdealizer f
              (NonUnitalStarAlgHom.isometry _ hinj) X hX).bidualValue) = X)
      (X : M.toStarSubalgebra) :
      X ∈ Set.range (fun m : DoubleCentralizer ℂ A =>
        E m.bidualValue) ↔
        X ∈ f.rangeIdealizer := by
    constructor
    · rintro ⟨m, rfl⟩
      constructor
      · intro a
        refine ⟨m.fst a, ?_⟩
        rw [← hcanon (m.fst a),
          ← DoubleCentralizer.bidualValue_mul_canonical,
          hprod, hcanon]
      · intro a
        refine ⟨m.snd a, ?_⟩
        rw [← hcanon (m.snd a),
          ← DoubleCentralizer.canonical_mul_bidualValue,
          hprod, hcanon]
    · intro hX
      exact ⟨DoubleCentralizer.ofIdealizer f
        (NonUnitalStarAlgHom.isometry _ hinj) X hX,
        ideal X hX⟩
  have result := bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (envelopingInclusion (A := A))
    (envelopingInclusion_injective (A := A)) (bidualEnvelopingEquiv (A := A))
    (bidualEnvelopingEquiv_canonical (A := A)) (bidualEnvelopingEquiv_arensProduct (A := A))
    (bidualEnvelopingEquiv_bidualValue_ofIdealizer (A := A)) X
  exact result

/-- The quadratic quasi-multiplier criterion produces one actual native
multiplier, with its literal value and both actions specified. Uniqueness
is uniqueness of this same value, not merely of a scalar orbit. -/
theorem existsUnique_multiplier_of_isSelfAdjoint_of_quasi_of_square_quasi
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (hX : IsSelfAdjoint X)
    (hquasi : ∀ a b : A,
      envelopingInclusion (A := A) a * X * envelopingInclusion (A := A) b ∈
        Set.range (envelopingInclusion (A := A)))
    (hsquare : ∀ a b : A,
      envelopingInclusion (A := A) a * (X * X) * envelopingInclusion (A := A) b ∈
        Set.range (envelopingInclusion (A := A))) :
    ∃! m : DoubleCentralizer ℂ A,
      bidualEnvelopingEquiv (A := A) m.bidualValue = X ∧
      (∀ a : A, envelopingInclusion (A := A) (m.fst a) = X * envelopingInclusion (A := A) a) ∧
      (∀ a : A, envelopingInclusion (A := A) (m.snd a) = envelopingInclusion (A := A) a * X) := by
  let hideal := mem_rangeIdealizer_of_isSelfAdjoint_of_quasi_of_square_quasi
    X hX hquasi hsquare
  let f := envelopingInclusion (A := A)
  let hf : Isometry f := NonUnitalStarAlgHom.isometry f envelopingInclusion_injective
  let m := DoubleCentralizer.ofIdealizer f hf X hideal
  have hm : bidualEnvelopingEquiv (A := A) m.bidualValue = X :=
    bidualEnvelopingEquiv_bidualValue_ofIdealizer X hideal
  refine ⟨m, ⟨hm, DoubleCentralizer.map_ofIdealizer_fst f hf X hideal,
    DoubleCentralizer.map_ofIdealizer_snd f hf X hideal⟩, ?_⟩
  intro n hn
  apply DoubleCentralizer.bidualValue_injective
  apply (bidualEnvelopingEquiv (A := A)).injective
  exact hn.1.trans hm.symm

/-- Diagonal quadratic original-range values for `X` and `X²` suffice to
recover the native multiplier with the same actual value and both native
actions. Polarization supplies all mixed sandwiches internally. -/
theorem existsUnique_multiplier_of_isSelfAdjoint_of_quadratic_of_square_quadratic
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (hX : IsSelfAdjoint X)
    (hquad : ∀ a : A,
      star (envelopingInclusion (A := A) a) * X * envelopingInclusion (A := A) a ∈
        Set.range (envelopingInclusion (A := A)))
    (hsquare : ∀ a : A,
      star (envelopingInclusion (A := A) a) * (X * X) * envelopingInclusion (A := A) a ∈
        Set.range (envelopingInclusion (A := A))) :
    ∃! m : DoubleCentralizer ℂ A,
      bidualEnvelopingEquiv (A := A) m.bidualValue = X ∧
      (∀ a : A, envelopingInclusion (A := A) (m.fst a) = X * envelopingInclusion (A := A) a) ∧
      (∀ a : A, envelopingInclusion (A := A) (m.snd a) = envelopingInclusion (A := A) a * X) :=
  existsUnique_multiplier_of_isSelfAdjoint_of_quasi_of_square_quasi X hX
    (envelopingInclusion_mul_mul_mem_range_of_quadratic X hquad)
    (envelopingInclusion_mul_mul_mem_range_of_quadratic (X * X) hsquare)

end MathlibAnnex.Analysis.CStarAlgebra
