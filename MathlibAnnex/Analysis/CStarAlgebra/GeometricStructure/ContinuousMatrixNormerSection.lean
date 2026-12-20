/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixKernelSection

/-!
# Global common normers and continuous unitary sections

The diagonal is the literal set of maximal filters containing `1`, and its
image is taken under the already specified whole-carrier field equivalence.
Cauchy--Schwarz equality and coefficient-zero rigidity extract a section
from any nonzero common normer. No selected unitary representative field is
assumed continuous. The normalization uses the one original algebra element.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace NormedSpace.MaximalBirkhoffJamesFilter

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The intersection statement and the existence of a nonzero common member
agree for the actual maximal-filter family, including an empty family. -/
theorem iInter_ne_singleton_zero_iff_exists_common_ne_zero
    (S : Set (MaximalBirkhoffJamesFilter ℂ E)) :
    (⋂ U ∈ S, (U : Set E)) ≠ {0} ↔
      ∃ b : E, b ≠ 0 ∧ ∀ U ∈ S, b ∈ (U : Set E) := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    ext b
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hb
      by_contra hb0
      exact hnone ⟨b, hb0, hb⟩
    · rintro rfl
      exact fun U _ => U.zero_mem
  · rintro ⟨b, hb0, hb⟩ heq
    have hmem : b ∈ (⋂ U ∈ S, (U : Set E)) := by
      simpa only [mem_iInter] using hb
    rw [heq, mem_singleton_iff] at hmem
    exact hb0 hmem

end NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

open NonUnitalCStarRepresentation

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable (n : ℕ) [NeZero n]

def identityNormingSet : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n)) :=
  {F | (1 : Algebra X n) ∈ (F : Set (Algebra X n))}

def projectiveFieldGraph
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra X n)) :=
  projectiveFieldFilterEquiv n g '' identityNormingSet (X := X) n

theorem mem_identityNormingSet_coefficientFilter (x : X) (p q : ℙ ℂ (FiniteOperator.Hilbert n)) :
    coefficientFilter n (x, p, q) ∈ identityNormingSet (X := X) n ↔ p = q := by
  change ‖inner ℂ q.unitRepresentative p.unitRepresentative‖ =
    ‖(1 : Algebra X n)‖ ↔ p = q
  rw [norm_one]
  constructor
  · intro h
    have ht : Projectivization.transitionProbability q p = 1 := by
      rw [Projectivization.transitionProbability_unitRepresentative, h]
      norm_num
    exact ((Projectivization.transitionProbability_eq_one_iff q p).1 ht).symm
  · rintro rfl
    simp [inner_self_eq_norm_sq_to_K]

theorem isClosed_identityNormingSet :
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)).IsClosed
      (identityNormingSet (X := X) n) := by
  apply (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ
    (Algebra X n)).isClosed_iff.mpr
  apply le_antisymm
  · intro F hF
    apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure ℂ
      (Algebra X n)).mp hF
    simp only [mem_iInter]
    exact fun G hG => hG
  · exact (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)).le_closure _

theorem projectiveFieldGraph_eq_range
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    projectiveFieldGraph n g = Set.range (fun p : X × ℙ ℂ (FiniteOperator.Hilbert n) =>
      coefficientFilter n (p.1, p.2,
        Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g p.1) p.2)) := by
  ext F
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨⟨x, p, q⟩, rfl⟩ := coefficientFilter_surjective (X := X) n G
    have hpq := (mem_identityNormingSet_coefficientFilter n x p q).1 hG
    subst q
    exact ⟨(x, p), (projectiveFieldFilterEquiv_coefficientFilter n g (x, p, p)).symm⟩
  · rintro ⟨⟨x, p⟩, rfl⟩
    exact ⟨coefficientFilter n (x, p, p),
      (mem_identityNormingSet_coefficientFilter n x p p).2 rfl,
      projectiveFieldFilterEquiv_coefficientFilter n g (x, p, p)⟩

theorem mem_projectiveFieldGraph_coefficientFilter
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (x : X) (p q : ℙ ℂ (FiniteOperator.Hilbert n)) :
    coefficientFilter n (x, p, q) ∈ projectiveFieldGraph n g ↔
      Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g x) p = q := by
  rw [projectiveFieldGraph_eq_range]
  constructor
  · rintro ⟨⟨y, r⟩, h⟩
    have hc := coefficientFilter_injective n h
    have hy : y = x := congrArg Prod.fst hc
    subst y
    have hr : r = p := congrArg (fun z : Coordinate X n => z.2.1) hc
    subst r
    exact congrArg (fun z : Coordinate X n => z.2.2) hc
  · intro h
    refine ⟨(x, p), ?_⟩
    simp only [h]

/-- For every unit vector the original common normer attains its one global
norm at the prescribed unitary output. -/
theorem norm_inner_eq_norm_of_common_projectiveFieldGraph
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (b : Algebra X n)
    (hb : ∀ F ∈ projectiveFieldGraph n g, b ∈ (F : Set (Algebra X n)))
    (x : X) (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)
    (hU : Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x)
    (ξ : FiniteOperator.Hilbert n) (hξ : ‖ξ‖ = 1) :
    ‖inner ℂ (U ξ) (b x ξ)‖ = ‖b‖ := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hUξ0 : U ξ ≠ 0 := by simpa only [map_zero] using U.injective.ne hξ0
  have hm : coefficientFilter n
      (x, Projectivization.mk ℂ ξ hξ0, Projectivization.mk ℂ (U ξ) hUξ0) ∈
        projectiveFieldGraph n g := by
    rw [mem_projectiveFieldGraph_coefficientFilter, ← hU,
      Projectivization.projectiveUnitaryAction_unitaryClass] <;> rfl
  have h := hb _ hm
  rw [coefficientFilter_mk_of_norm_eq_one n x ξ (U ξ) hξ
    (by rw [U.norm_map, hξ])] at h
  exact h

/-- Equality in Cauchy--Schwarz produces a nonzero scalar at each vector;
the complete coefficient-zero profile then produces a single scalar at `x`.
This step is valid also for `n = 1`. -/
theorem exists_ne_zero_smul_unitary_of_common_projectiveFieldGraph
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (b : Algebra X n) (hb0 : b ≠ 0)
    (hb : ∀ F ∈ projectiveFieldGraph n g, b ∈ (F : Set (Algebra X n)))
    (x : X) (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)
    (hU : Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x) :
    ∃ c : ℂ, c ≠ 0 ∧ b x = c • (U : FiniteOperator.Algebra n) := by
  have hcolUnit (ξ : FiniteOperator.Hilbert n) (hξ : ‖ξ‖ = 1) :
      ∃ c : ℂ, c ≠ 0 ∧ b x ξ = c • U ξ := by
    have hcoeff := norm_inner_eq_norm_of_common_projectiveFieldGraph n g b hb x U hU ξ hξ
    have hupper : ‖b x ξ‖ ≤ ‖b‖ := by
      calc
        ‖b x ξ‖ ≤ ‖b x‖ := by simpa only [hξ, mul_one] using (b x).le_opNorm ξ
        _ ≤ ‖b‖ := b.norm_coe_le_norm x
    have hlower : ‖b‖ ≤ ‖b x ξ‖ := by
      simpa only [hcoeff, U.norm_map, hξ, one_mul] using
        norm_inner_le_norm (𝕜 := ℂ) (U ξ) (b x ξ)
    have hnorm : ‖b x ξ‖ = ‖b‖ := le_antisymm hupper hlower
    have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
    have hUξ0 : U ξ ≠ 0 := by simpa only [map_zero] using U.injective.ne hξ0
    have hbξ0 : b x ξ ≠ 0 := norm_ne_zero_iff.mp
      (by rw [hnorm]; exact (@norm_ne_zero_iff (Algebra X n) _ b).mpr hb0)
    apply (norm_inner_eq_norm_iff (𝕜 := ℂ) hUξ0 hbξ0).mp
    simpa only [U.norm_map, hξ, one_mul, hnorm] using hcoeff
  have hcol (ξ : FiniteOperator.Hilbert n) (hξ : ξ ≠ 0) :
      ∃ c : ℂ, c ≠ 0 ∧ b x ξ = c • U ξ := by
    obtain ⟨c, hc0, hc⟩ := hcolUnit ((‖ξ‖⁻¹ : ℂ) • ξ)
      (norm_smul_inv_norm (𝕜 := ℂ) hξ)
    refine ⟨c, hc0, ?_⟩
    have hz : (‖ξ‖⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hξ)
    apply (smul_right_injective _ hz)
    simpa only [map_smul, smul_comm c (‖ξ‖⁻¹ : ℂ)] using hc
  have hprofile (ξ η : FiniteOperator.Hilbert n) :
      inner ℂ η (U ξ) = 0 ↔ inner ℂ η (b x ξ) = 0 := by
    by_cases hξ : ξ = 0
    · simp [hξ]
    obtain ⟨c, hc0, hc⟩ := hcol ξ hξ
    rw [hc, inner_smul_right, mul_eq_zero]
    simp only [hc0, false_or]
  have hUne : (U : FiniteOperator.Algebra n) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [U.norm_toContinuousLinearMap]; exact one_ne_zero)
  exact ContinuousLinearMap.exists_ne_zero_eq_smul_of_forall_inner_eq_zero_iff
    (U : FiniteOperator.Algebra n) (b x) hUne hprofile

theorem norm_apply_eq_norm_of_common_projectiveFieldGraph
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (b : Algebra X n)
    (hb : ∀ F ∈ projectiveFieldGraph n g, b ∈ (F : Set (Algebra X n))) (x : X) :
    ‖b x‖ = ‖b‖ := by
  obtain ⟨U, hU⟩ := Projectivization.unitaryClass_surjective (FiniteOperator.Hilbert n) (g x)
  let ξ : FiniteOperator.Hilbert n := EuclideanSpace.basisFun (Fin n) ℂ 0
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have hc := norm_inner_eq_norm_of_common_projectiveFieldGraph n g b hb x U hU ξ hξ
  apply le_antisymm (b.norm_coe_le_norm x)
  calc
    ‖b‖ = ‖inner ℂ (U ξ) (b x ξ)‖ := hc.symm
    _ ≤ ‖U ξ‖ * ‖b x ξ‖ := norm_inner_le_norm _ _
    _ = ‖b x ξ‖ := by rw [U.norm_map, hξ, one_mul]
    _ ≤ ‖b x‖ := by simpa only [hξ, mul_one] using (b x).le_opNorm ξ

/-- A common normer produces a section by the constant normalization
`b / ‖b‖`, at every point and for the same field `g`. -/
theorem exists_continuous_unitary_lift_of_common_projectiveFieldGraph
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (b : Algebra X n) (hb0 : b ≠ 0)
    (hb : ∀ F ∈ projectiveFieldGraph n g, b ∈ (F : Set (Algebra X n))) :
    ∃ s : UnitaryField (X := X) n,
      (∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ∧
      ∀ x, (s x : FiniteOperator.Algebra n) = (‖b‖⁻¹ : ℂ) • b x := by
  have hbU : ∀ x, ∃ U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n,
      Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x ∧
      ∃ c : ℂ, c ≠ 0 ∧ b x = c • (U : FiniteOperator.Algebra n) := by
    intro x
    obtain ⟨U, hU⟩ := Projectivization.unitaryClass_surjective (FiniteOperator.Hilbert n) (g x)
    exact ⟨U, hU, exists_ne_zero_smul_unitary_of_common_projectiveFieldGraph
      n g b hb0 hb x U hU⟩
  obtain ⟨s, hs, hvalue⟩ := exists_continuous_unitary_lift_of_pointwise_smul n g b hbU
  refine ⟨s, hs, fun x => ?_⟩
  simpa only [norm_apply_eq_norm_of_common_projectiveFieldGraph n g b hb x] using hvalue x

theorem exists_norm_one_common_of_continuous_unitary_lift
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (s : UnitaryField (X := X) n)
    (hs : ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) :
    ∃ b : Algebra X n, ‖b‖ = 1 ∧ ∀ F ∈ projectiveFieldGraph n g, b ∈ (F : Set (Algebra X n)) := by
  obtain ⟨S, hF, -, -⟩ := exists_linearIsometryEquiv_of_continuous_unitary_lift n g s hs
  refine ⟨S 1, by rw [S.norm_map, norm_one], ?_⟩
  rintro F ⟨G, hG, rfl⟩
  rw [← hF G]
  exact ⟨1, hG, rfl⟩

/-- Original global-normer/section equivalence. No local section or
continuity of a selected representative is an input hypothesis. -/
theorem iInter_projectiveFieldGraph_ne_singleton_zero_iff
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (⋂ F ∈ projectiveFieldGraph n g, (F : Set (Algebra X n))) ≠ {0} ↔
      ∃ s : UnitaryField (X := X) n,
        ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x := by
  refine (NormedSpace.MaximalBirkhoffJamesFilter.iInter_ne_singleton_zero_iff_exists_common_ne_zero
    (E := Algebra X n) (projectiveFieldGraph n g)).trans ?_
  constructor
  · rintro ⟨b, hb0, hb⟩
    obtain ⟨s, hs, -⟩ := exists_continuous_unitary_lift_of_common_projectiveFieldGraph n g b hb0 hb
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    obtain ⟨b, hbn, hb⟩ := exists_norm_one_common_of_continuous_unitary_lift n g s hs
    exact ⟨b, (@norm_ne_zero_iff (Algebra X n) _ b).mp (by rw [hbn]; exact one_ne_zero), hb⟩

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
