/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.ProjectiveUnitarySection
import MathlibAnnex.Topology.Sphere.ContinuousAngle
import MathlibAnnex.Topology.OddPhase

/-!
# No continuous section of the actual U(2) to PU(2) quotient

An assumed section produces the already proved continuous odd phase on the
native Euclidean three-sphere. The stereographic two-chart lifting theorem
supplies a continuous real angle there. The existing odd-phase obstruction
then contradicts connectedness. Neither an angle nor simple connectedness
of S³ is an unproved premise of this theorem.
-/

set_option autoImplicit false
noncomputable section

namespace Projectivization

/-- The actual quotient map from the unitary operators of C² has no
continuous right inverse. Both the quotient and operator topologies are
the existing native ones used by the phase-extraction supplier. -/
theorem not_exists_continuous_section_unitaryClass_complexPlane2 :
    ¬ ∃ s : ProjectiveUnitaryGroup ComplexPlane2 → ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2,
      Continuous s ∧ ∀ g, unitaryClass ComplexPlane2 (s g) = g := by
  rintro ⟨s, hsc, hs⟩
  obtain ⟨f, hfc, hfn, hfo⟩ :=
    Quaternion.exists_continuous_odd_phase_sphere_three_of_projectiveUnitary_section s hsc hs
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hpath := isPathConnected_sphere hdim
    (0 : EuclideanSpace ℝ (Fin 4)) (r := 1) (by norm_num)
  letI : PreconnectedSpace Quaternion.EuclideanThreeSphere :=
    Subtype.preconnectedSpace hpath.isConnected.isPreconnected
  obtain ⟨q, hq⟩ := hpath.nonempty
  have hneg : Continuous (fun x : Quaternion.EuclideanThreeSphere => -x) :=
    continuous_subtype_val.neg.subtype_mk _
  have hf0 : ∀ x : Quaternion.EuclideanThreeSphere, f x ≠ 0 := fun x =>
    norm_ne_zero_iff.mp (by rw [hfn x]; exact one_ne_zero)
  exact Complex.not_exists_continuous_angle_of_odd (fun x => -x) hneg
    (fun x => neg_neg x) ⟨q, hq⟩ f hf0 hfo
    (Complex.exists_continuous_angle_sphere_three f hfc hfn)

theorem not_continuous_section_unitaryClass_complexPlane2
    (s : ProjectiveUnitaryGroup ComplexPlane2 → ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2)
    (hs : ∀ g, unitaryClass ComplexPlane2 (s g) = g) : ¬ Continuous s := by
  intro hsc
  exact not_exists_continuous_section_unitaryClass_complexPlane2 ⟨s, hsc, hs⟩

end Projectivization
