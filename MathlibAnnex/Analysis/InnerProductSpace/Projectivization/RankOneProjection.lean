/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitRepresentative
import MathlibAnnex.Analysis.InnerProductSpace.RankOne
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The actual rank-one projection of a complex projective ray

The definition is the existing rank-one operator on the chosen unit
representative. Its operator range is the actual ray submodule. Neither
separability nor a dimension bound is used. The order tests are in the
existing Loewner order on bounded operators.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Loewner order on orthogonal projections is the inclusion order of
their actual operator ranges. -/
theorem IsStarProjection.le_iff_range_le_range
    {P Q : H →L[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ P.range ≤ Q.range :=
  (ContinuousLinearMap.coe_le_coe_iff (f := P) (g := Q)).symm.trans
    (((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection (T := P)).mp hP).le_iff_range_le_range
      ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection (T := Q)).mp hQ))

end ContinuousLinearMap

namespace Projectivization

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual orthogonal rank-one projection attached to a complex ray. -/
def rankOneProjection (p : ℙ ℂ H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ p.unitRepresentative p.unitRepresentative

theorem isStarProjection_rankOneProjection (p : ℙ ℂ H) :
    IsStarProjection p.rankOneProjection :=
  MathlibAnnex.Analysis.InnerProductSpace.isStarProjection_rankOne_self
    p.unitRepresentative p.norm_unitRepresentative

/-- The operator range is precisely the submodule already attached to the ray. -/
@[simp]
theorem range_rankOneProjection (p : ℙ ℂ H) :
    p.rankOneProjection.range = p.submodule := by
  rw [rankOneProjection,
    MathlibAnnex.Analysis.InnerProductSpace.range_rankOne_self
      p.unitRepresentative p.norm_unitRepresentative,
    p.span_unitRepresentative]

@[simp]
theorem norm_rankOneProjection (p : ℙ ℂ H) : ‖p.rankOneProjection‖ = 1 := by
  simp only [rankOneProjection, InnerProductSpace.norm_rankOne,
    p.norm_unitRepresentative, one_mul]

theorem rankOneProjection_ne_zero (p : ℙ ℂ H) : p.rankOneProjection ≠ 0 := by
  intro hp
  have h := p.norm_rankOneProjection
  rw [hp, norm_zero] at h
  exact zero_ne_one h

@[simp]
theorem rankOneProjection_apply_unitRepresentative (p : ℙ ℂ H) :
    p.rankOneProjection p.unitRepresentative = p.unitRepresentative := by
  simp [rankOneProjection, InnerProductSpace.rankOne_apply,
    inner_self_eq_norm_sq_to_K, p.norm_unitRepresentative]

@[simp]
theorem star_rankOneProjection (p : ℙ ℂ H) :
    star p.rankOneProjection = p.rankOneProjection :=
  p.isStarProjection_rankOneProjection.isSelfAdjoint.star_eq

/-- This agrees with the orthogonal projection onto the actual ray, for any
instance of the existing orthogonal-projection structure on that submodule. -/
theorem starProjection_eq_rankOneProjection (p : ℙ ℂ H)
    [p.submodule.HasOrthogonalProjection] :
    p.submodule.starProjection = p.rankOneProjection :=
  MathlibAnnex.Analysis.InnerProductSpace.starProjection_eq_rankOne_of_eq_span
    p.submodule p.unitRepresentative p.norm_unitRepresentative
    p.span_unitRepresentative.symm

/-- On every given unit vector the value is its literal rank-one operator;
the internal choice of representative does not alter that value. -/
@[simp]
theorem rankOneProjection_mk_of_norm_eq_one (x : H) (hx : ‖x‖ = 1) {hx0 : x ≠ 0} :
    (Projectivization.mk ℂ x hx0).rankOneProjection = InnerProductSpace.rankOne ℂ x x := by
  apply ContinuousLinearMap.IsStarProjection.ext
    (isStarProjection_rankOneProjection _)
    (MathlibAnnex.Analysis.InnerProductSpace.isStarProjection_rankOne_self x hx)
  rw [range_rankOneProjection, Projectivization.submodule_mk,
    MathlibAnnex.Analysis.InnerProductSpace.range_rankOne_self x hx]

theorem rankOneProjection_injective :
    Function.Injective (rankOneProjection (H := H)) := by
  intro p q hpq
  apply Projectivization.submodule_injective
  simpa only [range_rankOneProjection] using
    congrArg (fun T : H →L[ℂ] H => T.range) hpq

@[simp]
theorem rankOneProjection_eq_iff (p q : ℙ ℂ H) :
    p.rankOneProjection = q.rankOneProjection ↔ p = q :=
  rankOneProjection_injective.eq_iff

/-- The actual set-theoretic range consists exactly of the orthogonal
projections with the span of a unit vector as their operator range. -/
theorem mem_range_rankOneProjection_iff (P : H →L[ℂ] H) :
    P ∈ Set.range (rankOneProjection (H := H)) ↔
      IsStarProjection P ∧ ∃ x : H, ‖x‖ = 1 ∧ P.range = ℂ ∙ x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.isStarProjection_rankOneProjection, p.unitRepresentative,
      p.norm_unitRepresentative,
      p.range_rankOneProjection.trans p.span_unitRepresentative.symm⟩
  · rintro ⟨hP, x, hx, hrange⟩
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
    refine ⟨Projectivization.mk ℂ x hx0, ?_⟩
    apply ContinuousLinearMap.IsStarProjection.ext
      (isStarProjection_rankOneProjection _) hP
    rw [range_rankOneProjection, Projectivization.submodule_mk, hrange]

/-- Left annihilation of the projection tests the same chosen unit vector. -/
theorem mul_rankOneProjection_eq_zero_iff (p : ℙ ℂ H) (T : H →L[ℂ] H) :
    T * p.rankOneProjection = 0 ↔ T p.unitRepresentative = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun S : H →L[ℂ] H => S p.unitRepresentative) h
    simpa only [ContinuousLinearMap.mul_apply,
      rankOneProjection_apply_unitRepresentative, ContinuousLinearMap.zero_apply] using hv
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply, rankOneProjection,
      InnerProductSpace.rankOne_apply, map_smul, h, smul_zero,
      ContinuousLinearMap.zero_apply]

/-- Right annihilation is the corresponding test for the actual adjoint. -/
theorem rankOneProjection_mul_eq_zero_iff (p : ℙ ℂ H) (T : H →L[ℂ] H) :
    p.rankOneProjection * T = 0 ↔ (star T) p.unitRepresentative = 0 := by
  rw [← p.mul_rankOneProjection_eq_zero_iff (star T)]
  constructor
  · intro h
    simpa only [star_mul, star_rankOneProjection, star_zero] using congrArg star h
  · intro h
    simpa only [star_mul, star_rankOneProjection, star_star, star_zero] using congrArg star h

/-- A ray projection is below a projection exactly when its actual line is
contained in the latter's range. -/
theorem rankOneProjection_le_iff (p : ℙ ℂ H) (P : H →L[ℂ] H)
    (hP : IsStarProjection P) :
    p.rankOneProjection ≤ P ↔ p.submodule ≤ P.range := by
  rw [ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
      p.isStarProjection_rankOneProjection hP,
    range_rankOneProjection]

theorem rankOneProjection_le_iff_unitRepresentative_mem (p : ℙ ℂ H)
    (P : H →L[ℂ] H) (hP : IsStarProjection P) :
    p.rankOneProjection ≤ P ↔ p.unitRepresentative ∈ P.range := by
  rw [p.rankOneProjection_le_iff P hP, ← p.span_unitRepresentative]
  constructor
  · intro hp
    exact hp (Submodule.mem_span_singleton_self p.unitRepresentative)
  · intro hx
    apply Submodule.span_le.mpr
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact hx

/-- Every projection is determined in the actual operator order by the
rank-one projections below it, including on the zero Hilbert space. -/
theorem le_iff_forall_rankOneProjection_le {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ ∀ p : ℙ ℂ H, p.rankOneProjection ≤ P → p.rankOneProjection ≤ Q := by
  constructor
  · intro hPQ p hp
    exact le_trans hp hPQ
  · intro h
    apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range hP hQ).2
    intro x hx
    by_cases hx0 : x = 0
    · simpa only [hx0] using Q.range.zero_mem
    · let p := Projectivization.mk ℂ x hx0
      have hp : p.rankOneProjection ≤ P := by
        apply (p.rankOneProjection_le_iff P hP).2
        change Submodule.span ℂ {x} ≤ P.range
        apply Submodule.span_le.mpr
        intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact hx
      have hsub := (p.rankOneProjection_le_iff Q hQ).1 (h p hp)
      apply hsub
      exact Submodule.mem_span_singleton_self x

/-- Equality of the actual rank-one lower tests implies equality of the
projections themselves. -/
theorem eq_iff_forall_rankOneProjection_le_iff {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P = Q ↔ ∀ p : ℙ ℂ H, (p.rankOneProjection ≤ P ↔ p.rankOneProjection ≤ Q) := by
  constructor
  · rintro rfl p
    rfl
  · intro h
    apply le_antisymm
    · exact (le_iff_forall_rankOneProjection_le hP hQ).2 (fun p hp => (h p).1 hp)
    · exact (le_iff_forall_rankOneProjection_le hQ hP).2 (fun p hp => (h p).2 hp)

/-- A projection below a ray projection is either zero or that same ray
projection. This uses the actual one-dimensional range, not a finite-rank
approximation or a basis for the whole Hilbert space. -/
theorem eq_zero_or_eq_rankOneProjection_of_le (p : ℙ ℂ H)
    (Q : H →L[ℂ] H) (hQ : IsStarProjection Q) (hQp : Q ≤ p.rankOneProjection) :
    Q = 0 ∨ Q = p.rankOneProjection := by
  classical
  by_cases hQ0 : Q = 0
  · exact Or.inl hQ0
  · right
    have hex : ∃ x : H, Q x ≠ 0 := by
      by_contra hn
      apply hQ0
      ext x
      by_contra hx
      exact hn ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hex
    have hmem : Q x ∈ p.submodule := by
      rw [← p.range_rankOneProjection]
      exact (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
        hQ p.isStarProjection_rankOneProjection).1 hQp ⟨x, rfl⟩
    rw [← p.span_unitRepresentative] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := by
      intro hz
      apply hx
      simpa only [hz, zero_smul] using hc.symm
    have hpMem : p.unitRepresentative ∈ Q.range := by
      have h := Q.range.smul_mem c⁻¹ (show Q x ∈ Q.range from ⟨x, rfl⟩)
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
      exact h
    exact le_antisymm hQp ((p.rankOneProjection_le_iff_unitRepresentative_mem Q hQ).2 hpMem)

/-- The range consists of all the nonzero minimal orthogonal projections
in the existing Loewner order. -/
theorem mem_range_rankOneProjection_iff_minimal (P : H →L[ℂ] H) :
    P ∈ Set.range (rankOneProjection (H := H)) ↔
      IsStarProjection P ∧ P ≠ 0 ∧
        ∀ Q : H →L[ℂ] H, IsStarProjection Q → Q ≤ P → Q = 0 ∨ Q = P := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.isStarProjection_rankOneProjection, p.rankOneProjection_ne_zero,
      p.eq_zero_or_eq_rankOneProjection_of_le⟩
  · rintro ⟨hP, hP0, hmin⟩
    classical
    have hex : ∃ x : H, P x ≠ 0 := by
      by_contra hn
      apply hP0
      ext x
      by_contra hx
      exact hn ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hex
    let p := Projectivization.mk ℂ (P x) hx
    have hp : p.rankOneProjection ≤ P := by
      apply (p.rankOneProjection_le_iff P hP).2
      change Submodule.span ℂ {P x} ≤ P.range
      apply Submodule.span_le.mpr
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact ⟨x, rfl⟩
    rcases hmin p.rankOneProjection p.isStarProjection_rankOneProjection hp with hz | heq
    · exact False.elim (p.rankOneProjection_ne_zero hz)
    · exact ⟨p, heq⟩

end Projectivization
