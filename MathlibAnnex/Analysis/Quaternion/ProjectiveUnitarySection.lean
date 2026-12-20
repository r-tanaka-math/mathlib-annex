/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.UnitaryTwo

/-!
# A continuous PU(2) section gives a continuous odd unit phase on S³

The phase is evaluated from one fixed unit column, hence is an explicit
continuous function. The actual ray-action-kernel quotient identifies it as
the phase between the section and the quaternion unitary. Antipodal points
have equal projective class and opposite actual quaternion matrices, giving
oddness. No section, phase-existence axiom, or circle-angle lift is supplied as
a structure field; the only section assumption is the hypothesis being tested.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace Quaternion

def unitaryTwoBaseVector : Projectivization.ComplexPlane2 :=
  EuclideanSpace.basisFun (Fin 2) ℂ 0

theorem inner_unitaryTwoBaseVector :
    inner ℂ unitaryTwoBaseVector unitaryTwoBaseVector = 1 := by
  simpa only [unitaryTwoBaseVector, eq_self, if_true] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal 0 0)

/-- The phase is a fixed matrix coefficient, rather than a discontinuous
choice among pointwise existential phases. -/
def unitarySectionPhase
    (s : Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 →
      Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2)
    (q : UnitSphere) : ℂ :=
  inner ℂ (unitaryTwo q unitaryTwoBaseVector)
    (s (projectiveUnitaryTwo q) unitaryTwoBaseVector)

theorem continuous_unitarySectionPhase
    (s : Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 →
      Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2)
    (hs : Continuous s) : Continuous (unitarySectionPhase s) := by
  have hU := (LinearIsometryEquiv.continuous_apply_const unitaryTwoBaseVector).comp continuous_unitaryTwo
  have hV := (LinearIsometryEquiv.continuous_apply_const unitaryTwoBaseVector).comp
    (hs.comp continuous_projectiveUnitaryTwo)
  exact hU.inner hV

/-- An actual section gives the same explicitly evaluated phase on every
vector, and that phase has norm one. -/
theorem unitarySectionPhase_norm_and_apply
    (s : Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 →
      Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2)
    (hs : ∀ g, Projectivization.unitaryClass Projectivization.ComplexPlane2 (s g) = g)
    (q : UnitSphere) :
    ‖unitarySectionPhase s q‖ = 1 ∧
      ∀ v : Projectivization.ComplexPlane2,
        s (projectiveUnitaryTwo q) v = unitarySectionPhase s q • unitaryTwo q v := by
  have hdim : 1 < Module.rank ℂ Projectivization.ComplexPlane2 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Projectivization.ComplexPlane2]
  have hclass :
      Projectivization.unitaryClass Projectivization.ComplexPlane2 (s (projectiveUnitaryTwo q)) =
        Projectivization.unitaryClass Projectivization.ComplexPlane2 (unitaryTwo q) := hs _
  obtain ⟨c, hc, hcv⟩ :=
    (Projectivization.unitaryClass_eq_iff_exists_norm_one_smul _ _ hdim).mp hclass
  have hphase : unitarySectionPhase s q = c := by
    rw [unitarySectionPhase, hcv unitaryTwoBaseVector, inner_smul_right,
      LinearIsometryEquiv.inner_map_map, inner_unitaryTwoBaseVector, mul_one]
  exact ⟨by rw [hphase]; exact hc, fun v => by rw [hphase]; exact hcv v⟩

/-- The sign comes from the same quaternion matrix and the same quotient
point, independently of a choice of phase representative. -/
theorem unitarySectionPhase_neg
    (s : Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 →
      Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2)
    (q : UnitSphere) : unitarySectionPhase s (-q) = -unitarySectionPhase s q := by
  simp only [unitarySectionPhase, projectiveUnitaryTwo_neg, unitaryTwo_neg_apply, inner_neg_left]

/-- The genuine continuous-section hypothesis supplies a continuous odd map
into the circle on the actual quaternion sphere. -/
theorem exists_continuous_odd_phase_of_projectiveUnitary_section
    (s : Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 →
      Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2)
    (hsc : Continuous s)
    (hs : ∀ g, Projectivization.unitaryClass Projectivization.ComplexPlane2 (s g) = g) :
    ∃ f : UnitSphere → ℂ,
      Continuous f ∧ (∀ q, ‖f q‖ = 1) ∧ (∀ q, f (-q) = -f q) :=
  ⟨unitarySectionPhase s, continuous_unitarySectionPhase s hsc,
    fun q => (unitarySectionPhase_norm_and_apply s hs q).1, unitarySectionPhase_neg s⟩

/-- The same odd phase on the native Euclidean S³, with the exact native
antipodal map and no replacement topology. -/
theorem exists_continuous_odd_phase_sphere_three_of_projectiveUnitary_section
    (s : Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 →
      Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2)
    (hsc : Continuous s)
    (hs : ∀ g, Projectivization.unitaryClass Projectivization.ComplexPlane2 (s g) = g) :
    ∃ f : EuclideanThreeSphere → ℂ,
      Continuous f ∧ (∀ q, ‖f q‖ = 1) ∧ (∀ q, f (-q) = -f q) := by
  obtain ⟨f, hfc, hfn, hfo⟩ :=
    exists_continuous_odd_phase_of_projectiveUnitary_section s hsc hs
  refine ⟨f ∘ unitSphereHomeomorph.symm, hfc.comp unitSphereHomeomorph.continuous_invFun,
    fun q => hfn _, ?_⟩
  intro q
  simp only [Function.comp_def, unitSphereHomeomorph_symm_neg, hfo]

end Quaternion
