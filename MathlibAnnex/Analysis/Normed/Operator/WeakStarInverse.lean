/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.Module.ClosedDualSeparation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# The actual inverse of a bijective weak-star continuous dual map

Weak representation supplies a genuine preadjoint. Hahn--Banach makes
it bounded. Surjectivity of the dual map makes the preadjoint bounded
below; injectivity and closed-range separation then make it onto.
Consequently the literal inverse of the original map is weak-star
continuous. No assertion that arbitrary weak-star convergent nets are
norm bounded is used, and zero predual spaces are included.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousLinearMap

universe u v
variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The specified norm-bounded dual map on the actual weak-star carriers. -/
def weakStarLinearMap (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F) :
    WeakDual ℂ E →ₗ[ℂ] WeakDual ℂ F :=
  StrongDual.toWeakDual.toLinearMap.comp
    (T.toLinearMap.comp WeakDual.toStrongDual.toLinearMap)

@[simp]
theorem weakStarLinearMap_apply (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (phi : WeakDual ℂ E) (y : F) : T.weakStarLinearMap phi y = T phi.toStrongDual y := rfl

/-- Every target predual vector has an actual source predual representative
under pullback by a weak-star continuous map. -/
theorem exists_weakStarPreadjointValue (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (y : F) :
    ∃ x : E, ∀ phi : StrongDual ℂ E, phi x = T phi y := by
  let f : WeakDual ℂ E →L[ℂ] ℂ :=
    { toFun := fun phi => T phi.toStrongDual y
      map_add' := by intros; simp only [map_add, ContinuousLinearMap.add_apply]
      map_smul' := by intros; simp only [map_smul, ContinuousLinearMap.smul_apply, RingHom.id_apply]
      cont := (WeakDual.eval_continuous y).comp hT }
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ E) f
  refine ⟨x, fun phi => ?_⟩
  exact congrArg (fun g : WeakDual ℂ E →L[ℂ] ℂ => g phi.toWeakDual) hx

/-- A specific preadjoint value. Its characterization proves independence
from the choice made in weak representation. -/
def weakStarPreadjointValue (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (y : F) : E :=
  Classical.choose (T.exists_weakStarPreadjointValue hT y)

@[simp]
theorem weakStarPreadjointValue_pairing (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (y : F) (phi : StrongDual ℂ E) :
    phi (T.weakStarPreadjointValue hT y) = T phi y :=
  Classical.choose_spec (T.exists_weakStarPreadjointValue hT y) phi

theorem norm_weakStarPreadjointValue_le (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (y : F) :
    ‖T.weakStarPreadjointValue hT y‖ ≤ ‖T‖ * ‖y‖ := by
  obtain ⟨phi, hphi, hv⟩ := exists_dual_vector'' ℂ (T.weakStarPreadjointValue hT y)
  calc
    ‖T.weakStarPreadjointValue hT y‖ = ‖phi (T.weakStarPreadjointValue hT y)‖ := by
      rw [hv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ = ‖T phi y‖ := by rw [weakStarPreadjointValue_pairing]
    _ ≤ ‖T phi‖ * ‖y‖ := (T phi).le_opNorm y
    _ ≤ (‖T‖ * ‖phi‖) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (T.le_opNorm phi) (norm_nonneg y)
    _ ≤ ‖T‖ * ‖y‖ := by
      have h := mul_le_mul_of_nonneg_left hphi (norm_nonneg T)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h (norm_nonneg y)

/-- The preadjoint is a bounded complex-linear map, with values fixed by
the same evaluation identity. -/
def weakStarPreadjoint (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) : F →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := T.weakStarPreadjointValue hT
      map_add' := by
        intro x y
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
        intro phi
        simp only [weakStarPreadjointValue_pairing, map_add]
      map_smul' := by
        intro c y
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
        intro phi
        simp only [weakStarPreadjointValue_pairing, map_smul, RingHom.id_apply] }
    ‖T‖ (T.norm_weakStarPreadjointValue_le hT)

@[simp]
theorem weakStarPreadjoint_pairing (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (y : F) (phi : StrongDual ℂ E) :
    phi (T.weakStarPreadjoint hT y) = T phi y :=
  T.weakStarPreadjointValue_pairing hT y phi

theorem weakStarPreadjoint_unique (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (S : F →L[ℂ] E)
    (hS : ∀ y phi, phi (S y) = T phi y) : T.weakStarPreadjoint hT = S := by
  ext y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro phi
  rw [weakStarPreadjoint_pairing, hS]

/-- Onto dual maps give a quantitative lower bound on their actual
preadjoint. Hahn--Banach uses norm at most one, so zero spaces are allowed. -/
theorem exists_bound_weakStarPreadjoint_of_surjective
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hs : Function.Surjective T) :
    ∃ C > 0, ∀ y : F, ‖y‖ ≤ C * ‖T.weakStarPreadjoint hT y‖ := by
  obtain ⟨C, hC, hpre⟩ := T.exists_preimage_norm_le hs
  refine ⟨C, hC, fun y => ?_⟩
  obtain ⟨psi, hpsi, hv⟩ := exists_dual_vector'' ℂ y
  obtain ⟨phi, hphi, hn⟩ := hpre psi
  calc
    ‖y‖ = ‖psi y‖ := by
      rw [hv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)]
    _ = ‖phi (T.weakStarPreadjoint hT y)‖ := by
      rw [weakStarPreadjoint_pairing, hphi]
    _ ≤ ‖phi‖ * ‖T.weakStarPreadjoint hT y‖ := phi.le_opNorm _
    _ ≤ (C * ‖psi‖) * ‖T.weakStarPreadjoint hT y‖ :=
      mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ ≤ C * ‖T.weakStarPreadjoint hT y‖ := by
      have h := mul_le_mul_of_nonneg_left hpsi hC.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem weakStarPreadjoint_injective_of_surjective
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hs : Function.Surjective T) :
    Function.Injective (T.weakStarPreadjoint hT) := by
  obtain ⟨C, hC, hb⟩ := T.exists_bound_weakStarPreadjoint_of_surjective hT hs
  intro x y hxy
  have hz : T.weakStarPreadjoint hT (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h := hb (x - y)
  rw [hz, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

variable [CompleteSpace F]

/-- The preadjoint has closed range; completeness is used on its domain,
and no weak-star compactness or bounded-net premise is inserted. -/
theorem isClosed_range_weakStarPreadjoint_of_surjective
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hs : Function.Surjective T) :
    IsClosed (Set.range (T.weakStarPreadjoint hT)) := by
  obtain ⟨C, hC, hb⟩ := T.exists_bound_weakStarPreadjoint_of_surjective hT hs
  have ha : AntilipschitzWith ⟨C, hC.le⟩ (T.weakStarPreadjoint hT) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hb (x - y)
  exact ha.isClosed_range (T.weakStarPreadjoint hT).uniformContinuous

/-- The preadjoint of a bijective weak-star continuous map is onto the
whole source predual. Separation is on the actual closed norm range. -/
theorem weakStarPreadjoint_surjective_of_bijective
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hb : Function.Bijective T) :
    Function.Surjective (T.weakStarPreadjoint hT) := by
  intro x
  have hx : x ∈ (T.weakStarPreadjoint hT).range := by
    apply (Submodule.mem_iff_forall_continuous_annihilator
      (T.weakStarPreadjoint hT).range
      (T.isClosed_range_weakStarPreadjoint_of_surjective hT hb.2) x).mpr
    intro phi hphi
    have hz : T phi = 0 := by
      ext y
      rw [← weakStarPreadjoint_pairing T hT]
      exact hphi _ ⟨y, rfl⟩
    have hzero : phi = 0 := hb.1 (hz.trans (T.map_zero).symm)
    simp only [hzero, zero_apply]
  exact hx

/-- The same preadjoint, now on its full actual range, with the actual
linear inverse. Its existence is proved, not a field of the normal map. -/
def weakStarPreadjointEquivOfBijective
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hb : Function.Bijective T) : F ≃L[ℂ] E := by
  let e : F ≃ₗ[ℂ] E := LinearEquiv.ofBijective (T.weakStarPreadjoint hT).toLinearMap
    ⟨T.weakStarPreadjoint_injective_of_surjective hT hb.2,
      T.weakStarPreadjoint_surjective_of_bijective hT hb⟩
  refine { toLinearEquiv := e
           continuous_toFun := (T.weakStarPreadjoint hT).continuous
           continuous_invFun := ?_ }
  obtain ⟨C, _, hbound⟩ := T.exists_bound_weakStarPreadjoint_of_surjective hT hb.2
  have hinv : ∀ x : E, ‖e.symm x‖ ≤ C * ‖x‖ := by
    intro x
    have h := hbound (e.symm x)
    change ‖e.symm x‖ ≤ C * ‖e (e.symm x)‖ at h
    simpa only [e.apply_symm_apply] using h
  exact (e.symm.toLinearMap.mkContinuous C hinv).continuous

/-- Weak-star continuity of the literal inverse of the original dual map.
The preadjoint is only used to prove continuity of each evaluation. -/
theorem continuous_weakStar_symm_of_bijective
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hb : Function.Bijective T) :
    Continuous (fun psi : WeakDual ℂ F => StrongDual.toWeakDual
      ((ContinuousLinearEquiv.ofBijective T
        (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)).symm psi.toStrongDual)) := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  obtain ⟨y, rfl⟩ := T.weakStarPreadjoint_surjective_of_bijective hT hb x
  have he : (fun psi : WeakDual ℂ F =>
      ((ContinuousLinearEquiv.ofBijective T
        (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)).symm psi.toStrongDual)
        (T.weakStarPreadjoint hT y)) = fun psi : WeakDual ℂ F => psi y := by
    funext psi
    rw [weakStarPreadjoint_pairing]
    exact congrArg (fun g : StrongDual ℂ F => g y)
      ((ContinuousLinearEquiv.ofBijective T
        (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)).apply_symm_apply psi.toStrongDual)
  change Continuous (fun psi : WeakDual ℂ F =>
      ((ContinuousLinearEquiv.ofBijective T
        (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)).symm psi.toStrongDual)
        (T.weakStarPreadjoint hT y))
  rw [he]
  exact WeakDual.eval_continuous y

/-- A bijective normal dual map is a homeomorphism of the existing weak
dual spaces. Both directions are the specified map and its actual inverse. -/
def weakStarHomeomorphOfBijective
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hb : Function.Bijective T) :
    WeakDual ℂ E ≃ₜ WeakDual ℂ F where
  toEquiv := (WeakDual.toStrongDual.toEquiv.trans
    (ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)).toEquiv).trans
        StrongDual.toWeakDual.toEquiv
  continuous_toFun := hT
  continuous_invFun := T.continuous_weakStar_symm_of_bijective hT hb

@[simp]
theorem weakStarHomeomorphOfBijective_apply
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hb : Function.Bijective T)
    (phi : WeakDual ℂ E) (y : F) :
    T.weakStarHomeomorphOfBijective hT hb phi y = T phi.toStrongDual y := rfl

@[simp]
theorem weakStarHomeomorphOfBijective_symm_apply
    (T : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
    (hT : Continuous T.weakStarLinearMap) (hb : Function.Bijective T)
    (psi : WeakDual ℂ F) (x : E) :
    (T.weakStarHomeomorphOfBijective hT hb).symm psi x =
      (ContinuousLinearEquiv.ofBijective T
        (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)).symm psi.toStrongDual x := rfl

end ContinuousLinearMap
