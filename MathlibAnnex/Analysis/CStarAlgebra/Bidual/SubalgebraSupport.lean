/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.AkemannNet
import MathlibAnnex.Analysis.CStarAlgebra.Hereditary.Generated

/-!
# Actual open support of a closed nonunital star subalgebra

The support is the existing projection onto the closed span of all
represented ranges in the all-state envelope. The positive strict
contractions of the actual subalgebra form its approximate-unit net.
Its strong limit is proved to be this specified support, then pulled back
by the same bidual equivalence. No ambient unit or countability is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open Filter Set Topology
open scoped InnerProduct CStarAlgebra
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The actual envelope support, formed from all represented subalgebra ranges. -/
def subalgebraEnvelopingSupport (D : NonUnitalStarSubalgebra ℂ A) :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
  (envelopingVonNeumannAlgebra (A := A)).iSupProjection
    (fun a : D => (envelopingVonNeumannAlgebra (A := A)).leftSupport
      (envelopingInclusion (A := A) a.val))
    (fun _ => (envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport _)

theorem isStarProjection_subalgebraEnvelopingSupport (D : NonUnitalStarSubalgebra ℂ A) :
    _root_.IsStarProjection (subalgebraEnvelopingSupport D) :=
  (envelopingVonNeumannAlgebra (A := A)).isStarProjection_iSupProjection
    (fun a : D => (envelopingVonNeumannAlgebra (A := A)).leftSupport
      (envelopingInclusion (A := A) a.val))
    (fun a : D => (envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport
      (envelopingInclusion (A := A) a.val))

theorem subalgebraEnvelopingSupport_mul (D : NonUnitalStarSubalgebra ℂ A) (a : D) :
    subalgebraEnvelopingSupport D * envelopingInclusion (A := A) a.val =
      envelopingInclusion (A := A) a.val := by
  apply ((envelopingVonNeumannAlgebra (A := A)).leftSupport_le_iff _
    (isStarProjection_subalgebraEnvelopingSupport D)).mp
  exact (envelopingVonNeumannAlgebra (A := A)).le_iSupProjection
    (fun a : D => (envelopingVonNeumannAlgebra (A := A)).leftSupport
      (envelopingInclusion (A := A) a.val))
    (fun a : D => (envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport
      (envelopingInclusion (A := A) a.val)) a

theorem mul_subalgebraEnvelopingSupport (D : NonUnitalStarSubalgebra ℂ A) (a : D) :
    envelopingInclusion (A := A) a.val * subalgebraEnvelopingSupport D =
      envelopingInclusion (A := A) a.val := by
  have h := congrArg star (subalgebraEnvelopingSupport_mul D (star a))
  simpa only [star_mul, (isStarProjection_subalgebraEnvelopingSupport D).isSelfAdjoint.star_eq,
    ← map_star, star_star, StarMemClass.coe_star] using h

/-- The same support on the original literal Banach bidual carrier. -/
def subalgebraSupport (D : NonUnitalStarSubalgebra ℂ A) :
    StrongDual ℂ (StrongDual ℂ A) :=
  (bidualEnvelopingEquiv (A := A)).symm (subalgebraEnvelopingSupport D)

@[simp]
theorem bidualEnvelopingEquiv_subalgebraSupport (D : NonUnitalStarSubalgebra ℂ A) :
    bidualEnvelopingEquiv (A := A) (subalgebraSupport D) = subalgebraEnvelopingSupport D :=
  (bidualEnvelopingEquiv (A := A)).apply_symm_apply (subalgebraEnvelopingSupport D)

theorem isStarProjection_subalgebraSupport (D : NonUnitalStarSubalgebra ℂ A) :
    IsStarProjection (subalgebraSupport D) := by
  change _root_.IsStarProjection (bidualEnvelopingEquiv (A := A) (subalgebraSupport D))
  exact Eq.mpr (congrArg (fun t => _root_.IsStarProjection t)
    (bidualEnvelopingEquiv_subalgebraSupport D)) (isStarProjection_subalgebraEnvelopingSupport D)

theorem arensProduct_subalgebraSupport_canonical
    (D : NonUnitalStarSubalgebra ℂ A) (a : D) :
    arensProduct (subalgebraSupport D) (NormedSpace.inclusionInDoubleDual ℂ A a.val) =
      NormedSpace.inclusionInDoubleDual ℂ A a.val := by
  apply (bidualEnvelopingEquiv (A := A)).injective
  refine (bidualEnvelopingEquiv_arensProduct (A := A)
    (subalgebraSupport D) (NormedSpace.inclusionInDoubleDual ℂ A a.val)).trans ?_
  refine (congrArg₂ (· * ·) (bidualEnvelopingEquiv_subalgebraSupport D)
    (bidualEnvelopingEquiv_canonical (A := A) a.val)).trans ?_
  exact (subalgebraEnvelopingSupport_mul D a).trans
    (bidualEnvelopingEquiv_canonical (A := A) a.val).symm

theorem arensProduct_canonical_subalgebraSupport
    (D : NonUnitalStarSubalgebra ℂ A) (a : D) :
    arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a.val) (subalgebraSupport D) =
      NormedSpace.inclusionInDoubleDual ℂ A a.val := by
  apply (bidualEnvelopingEquiv (A := A)).injective
  refine (bidualEnvelopingEquiv_arensProduct (A := A)
    (NormedSpace.inclusionInDoubleDual ℂ A a.val) (subalgebraSupport D)).trans ?_
  refine (congrArg₂ (· * ·) (bidualEnvelopingEquiv_canonical (A := A) a.val)
    (bidualEnvelopingEquiv_subalgebraSupport D)).trans ?_
  exact (mul_subalgebraEnvelopingSupport D a).trans
    (bidualEnvelopingEquiv_canonical (A := A) a.val).symm

/-- The actual strict positive contractions of a closed star subalgebra
converge strongly to its specified support in the all-state representation. -/
theorem stronglyConverges_positiveContractions_subalgebraSupport
    (D : NonUnitalStarSubalgebra ℂ A) (hD : IsClosed (D : Set A)) :
    letI : IsClosed (D : Set A) := hD
    letI : StarOrderedRing D := Subtype.starOrderedRing (𝕜 := ℂ) D
    ContinuousLinearMap.StronglyConverges
      (fun e : {a : D | 0 ≤ a ∧ ‖a‖ < 1} =>
        universalRepresentation (A := A) e.val.val) atTop
      (subalgebraEnvelopingSupport D : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A) := by
  letI : IsClosed (D : Set A) := hD
  letI : StarOrderedRing D := Subtype.starOrderedRing (𝕜 := ℂ) D
  let s : Set D := {a | 0 ≤ a ∧ ‖a‖ < 1}
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  have hdir : DirectedOn (· ≤ ·) s := by
    have hs : s = {a : D | 0 ≤ a} ∩ Metric.ball 0 1 := by
      ext a
      simp only [s, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    rw [hs]
    exact CStarAlgebra.directedOn_nonneg_ball
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  have happrox : Tendsto (fun e : s => e.val) atTop (CStarAlgebra.approximateUnit D) := by
    apply (CStarAlgebra.hasBasis_approximateUnit D).tendsto_right_iff.mpr
    intro a ha
    filter_upwards [eventually_ge_atTop (⟨a, ha⟩ : s)] with b hb
    exact ⟨hb, by simpa only [Metric.mem_closedBall, dist_zero_right] using b.property.2.le⟩
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (pi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
      (j : A →⋆ₙₐ[ℂ] M.toStarSubalgebra)
      (hcoe : ∀ a : A, (j a).val = pi a)
      (hmem : ∀ T : H →L[ℂ] H, T ∈ M ↔ ContinuousLinearMapWOT.ofCLM T ∈
        closure (ContinuousLinearMapWOT.ofCLM '' Set.range pi))
      (P : M.toStarSubalgebra)
      (hdef : P = M.iSupProjection (fun a : D => M.leftSupport (j a.val))
        (fun a => M.isStarProjection_leftSupport (j a.val)))
      (hP : _root_.IsStarProjection P)
      (hpmul : ∀ a : D, (P : H →L[ℂ] H) * pi a.val = pi a.val) :
      ContinuousLinearMap.StronglyConverges (fun e : s => pi e.val.val) atTop
        (P : H →L[ℂ] H) := by
    letI : StarOrderedRing M.toStarSubalgebra :=
      Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
    let rho : D →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
      pi.comp (NonUnitalStarSubalgebraClass.subtype (R := ℂ) D)
    let f : s → H →L[ℂ] H := fun e => rho e.val
    have hfmono : Monotone f := fun _ _ h => (OrderHomClass.mono rho) h
    have hfpos : ∀ e, 0 ≤ f e := by
      intro e
      simpa only [f, map_zero] using! (OrderHomClass.mono rho) e.property.1
    have hfbound : ∀ e, ‖f e‖ ≤ 1 :=
      fun e => (NonUnitalStarAlgHom.norm_apply_le rho e.val).trans e.property.2.le
    obtain ⟨T, hTpos, _, hTlim⟩ :=
      ContinuousLinearMap.exists_isLUB_stronglyConverges_of_monotone f hfmono hfpos ⟨1, hfbound⟩
    have hfix (a : D) : T * rho a = rho a := by
      have hnorm : Tendsto (fun e : s => rho (e.val * a)) atTop (𝓝 (rho a)) :=
        (map_continuous rho).continuousAt.tendsto.comp
          ((CStarAlgebra.increasingApproximateUnit D).tendsto_mul_right a |>.comp happrox)
      have hs := ContinuousLinearMap.stronglyConverges_of_tendsto hnorm
      apply ContinuousLinearMap.ext
      intro xi
      exact tendsto_nhds_unique (hTlim (rho a xi)) (by simpa only [map_mul] using! hs xi)
    have hTT : T * T = T := by
      apply ContinuousLinearMap.ext
      intro xi
      apply tendsto_nhds_unique_of_eventuallyEq
        (T.continuous.continuousAt.tendsto.comp (hTlim xi)) (hTlim xi)
      exact Eventually.of_forall fun e => congrArg (fun X : H →L[ℂ] H => X xi) (hfix e.val)
    have hTproj : _root_.IsStarProjection T := ⟨hTT, IsSelfAdjoint.of_nonneg hTpos⟩
    have hTmem : T ∈ M := by
      apply (hmem T).mpr
      apply isClosed_closure.mem_of_tendsto hTlim.tendsto_wot
      exact Eventually.of_forall fun e => subset_closure
        ⟨pi e.val.val, ⟨e.val.val, rfl⟩, rfl⟩
    let t : M.toStarSubalgebra := ⟨T, hTmem⟩
    have ht : _root_.IsStarProjection t := by
      constructor
      · exact Subtype.ext hTT
      · exact Subtype.ext hTproj.isSelfAdjoint.star_eq
    have hPT : P ≤ t := by
      rw [hdef]
      apply M.iSupProjection_le _ _ ht
      intro a
      apply (M.leftSupport_le_iff _ ht).mpr
      apply Subtype.ext
      change T * (j a.val).val = (j a.val).val
      rw [hcoe]
      exact hfix a
    have hTP : t ≤ P := by
      apply (ht.le_iff_mul_eq_right hP).mpr
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro xi
      apply tendsto_nhds_unique_of_eventuallyEq
        ((P : H →L[ℂ] H).continuous.continuousAt.tendsto.comp (hTlim xi)) (hTlim xi)
      exact Eventually.of_forall fun e => congrArg (fun X : H →L[ℂ] H => X xi) (hpmul e.val)
    have hTeq : T = (P : H →L[ℂ] H) := congrArg Subtype.val (le_antisymm hTP hPT)
    exact hTeq ▸ hTlim
  have result := bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (universalRepresentation (A := A)) (envelopingInclusion (A := A)) (fun _ => rfl)
    (mem_envelopingVonNeumannAlgebra_iff_mem_wotClosure (A := A))
    (subalgebraEnvelopingSupport D) rfl (isStarProjection_subalgebraEnvelopingSupport D)
    (fun a => congrArg Subtype.val (subalgebraEnvelopingSupport_mul D a))
  exact result

/-- The support of every actual closed nonunital star subalgebra is open. -/
theorem isAkemannOpen_subalgebraSupport
    (D : NonUnitalStarSubalgebra ℂ A) (hD : IsClosed (D : Set A)) :
    IsAkemannOpen (subalgebraSupport D) := by
  letI : IsClosed (D : Set A) := hD
  letI : StarOrderedRing D := Subtype.starOrderedRing (𝕜 := ℂ) D
  let s : Set D := {a | 0 ≤ a ∧ ‖a‖ < 1}
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  have hdir : DirectedOn (· ≤ ·) s := by
    have hs : s = {a : D | 0 ≤ a} ∩ Metric.ball 0 1 := by
      ext a
      simp only [s, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    rw [hs]
    exact CStarAlgebra.directedOn_nonneg_ball
  have hnet : IsAkemannOpenNet.{u, u} (subalgebraSupport D) := by
    refine ⟨isStarProjection_subalgebraSupport D, s, inferInstance,
      hne.to_subtype, hdir.isDirectedOrder, (fun e : s => e.val.val), ?_, ?_, ?_⟩
    · exact fun _ _ h => h
    · intro e
      exact e.property.1
    · apply tendsto_weakStar_canonical_of_stronglyConverges_universalRepresentation
      have hs := stronglyConverges_positiveContractions_subalgebraSupport D hD
      have he := extension_bidualEnvelopingEquiv_symm (A := A) (subalgebraEnvelopingSupport D)
      exact Eq.mpr (congrArg (fun t => ContinuousLinearMap.StronglyConverges
        (fun e : s => universalRepresentation (A := A) e.val.val) atTop t) he) hs
  exact hnet.isAkemannOpen

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
