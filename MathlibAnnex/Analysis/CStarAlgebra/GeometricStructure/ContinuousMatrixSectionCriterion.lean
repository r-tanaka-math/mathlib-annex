/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixNormerSection

/-!
# The six-condition criterion for a prescribed projective unitary field

The theorem concerns the same `projectiveFieldFilterEquiv n g` throughout.
The only dimension restriction in the closed-diagonal argument is the
original `2 ≤ n`: it makes that diagonal proper. Kernel and common-normer
extraction themselves include dimension one. No topology is imposed on a
set-theoretic lifting. The raw meet condition quantifies over every subset.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable (n : ℕ) [NeZero n]

private theorem exists_distinct_rays_of_two_le (hn : 2 ≤ n) :
    ∃ p q : ℙ ℂ (FiniteOperator.Hilbert n), p ≠ q := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let ξ : FiniteOperator.Hilbert n := EuclideanSpace.basisFun (Fin n) ℂ i
  let η : FiniteOperator.Hilbert n := EuclideanSpace.basisFun (Fin n) ℂ j
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have hη : ‖η‖ = 1 := by simp [η]
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  refine ⟨Projectivization.mk ℂ ξ hξ0, Projectivization.mk ℂ η hη0, ?_⟩
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ ξ η hξ0 hη0).1 heq
  have hi := congrArg (fun v : FiniteOperator.Hilbert n => v i) hc
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  simpa [ξ, η, hij, hij.symm] using hi

/-- The two-ray instance is derived internally from the original size bound. -/
theorem nontrivial_projectivization_hilbert_of_two_le (hn : 2 ≤ n) :
    Nontrivial (ℙ ℂ (FiniteOperator.Hilbert n)) :=
  ⟨exists_distinct_rays_of_two_le n hn⟩

theorem projectiveFieldGraph_ne_univ
    (hn : 2 ≤ n)
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    projectiveFieldGraph n g ≠ Set.univ := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_distinct_rays_of_two_le n hn
  let x : X := Classical.choice inferInstance
  let v := Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n) (g x)
  intro htop
  have hm : coefficientFilter n (x, p, v q) ∈ projectiveFieldGraph n g := by
    rw [htop]
    trivial
  exact hpq (v.injective ((mem_projectiveFieldGraph_coefficientFilter n g x p (v q)).1 hm))

theorem exists_continuous_unitary_lift_of_isClosed_projectiveFieldGraph
    (hn : 2 ≤ n)
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (hclosed : (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)).IsClosed
      (projectiveFieldGraph n g)) :
    ∃ s : UnitaryField (X := X) n,
      ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x := by
  apply (iInter_projectiveFieldGraph_ne_singleton_zero_iff n g).1
  intro hzero
  have htop : NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)
      (projectiveFieldGraph n g) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro F
    rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure, hzero]
    exact Set.singleton_subset_iff.mpr F.zero_mem
  exact projectiveFieldGraph_ne_univ n hn g (hclosed.closure_eq.symm.trans htop)

theorem exists_continuous_unitary_lift_iff_isClosed_projectiveFieldGraph
    (hn : 2 ≤ n)
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (∃ s : UnitaryField (X := X) n,
      ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ↔
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)).IsClosed
      (projectiveFieldGraph n g) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ((preservesClosures_of_continuous_unitary_lift n g s hs).2.isClosed_image_iff
      (identityNormingSet (X := X) n)).2 (isClosed_identityNormingSet n)
  · exact exists_continuous_unitary_lift_of_isClosed_projectiveFieldGraph n hn g

/-- The meet condition is the actual raw all-subsets closure equivalence,
not merely its two-point degeneracy predicate. -/
theorem exists_continuous_unitary_lift_iff_isMeetClosureEquiv
    (hn : 2 ≤ n)
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (∃ s : UnitaryField (X := X) n,
      ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ↔
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n))
      (projectiveFieldFilterEquiv n g) := by
  constructor
  · rintro ⟨s, hs⟩
    exact (preservesClosures_of_continuous_unitary_lift n g s hs).2
  · intro hmeet
    apply exists_continuous_unitary_lift_of_isClosed_projectiveFieldGraph n hn g
    exact (hmeet.isClosed_image_iff (identityNormingSet (X := X) n)).2
      (isClosed_identityNormingSet n)

theorem exists_continuous_unitary_lift_iff_exists_linearIsometryEquiv_lifting
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (∃ s : UnitaryField (X := X) n,
      ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ↔
    ∃ S : Algebra X n ≃ₗᵢ[ℂ] Algebra X n,
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
        (projectiveFieldFilterEquiv n g) S.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting
        (projectiveFieldFilterEquiv n g) S.toEquiv := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨S, hF, hBJ, -⟩ := exists_linearIsometryEquiv_of_continuous_unitary_lift n g s hs
    exact ⟨S, hF, hBJ.1⟩
  · rintro ⟨S, -, hK⟩
    exact (exists_continuous_unitary_lift_iff_exists_isKernelLifting n g).2 ⟨S.toEquiv, hK⟩

/-- The six original conditions for the one prescribed field map. The field
itself need not be assumed continuous for this equivalence; any one of the
conditions supplies its continuity by supplying an actual continuous lift. -/
theorem projective_unitary_field_section_tfae
    (hn : 2 ≤ n)
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    List.TFAE [
      ∃ s : UnitaryField (X := X) n,
        ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x,
      ∃ S : Algebra X n ≃ₗᵢ[ℂ] Algebra X n,
        NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
          (projectiveFieldFilterEquiv n g) S.toEquiv ∧
        NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting
          (projectiveFieldFilterEquiv n g) S.toEquiv,
      ∃ T : Algebra X n ≃ Algebra X n,
        NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
          (projectiveFieldFilterEquiv n g) T,
      ∃ T : Algebra X n ≃ Algebra X n,
        NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting (projectiveFieldFilterEquiv n g) T,
      ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n))
        (projectiveFieldFilterEquiv n g),
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra X n)).IsClosed
        (projectiveFieldGraph n g)] := by
  tfae_have 1 ↔ 2 := exists_continuous_unitary_lift_iff_exists_linearIsometryEquiv_lifting n g
  tfae_have 1 ↔ 3 := exists_continuous_unitary_lift_iff_exists_isBirkhoffJamesLifting n g
  tfae_have 1 ↔ 4 := exists_continuous_unitary_lift_iff_exists_isKernelLifting n g
  tfae_have 1 ↔ 5 := exists_continuous_unitary_lift_iff_isMeetClosureEquiv n hn g
  tfae_have 1 ↔ 6 := exists_continuous_unitary_lift_iff_isClosed_projectiveFieldGraph n hn g
  tfae_finish

/-- The section returned by any kernel lifting controls both raw closures,
the same filter map, and its actual inverse. -/
theorem exists_linearIsometryEquiv_and_inverse_of_isKernelLifting
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (T : Algebra X n ≃ Algebra X n)
    (hT : NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting (projectiveFieldFilterEquiv n g) T) :
    ∃ S : Algebra X n ≃ₗᵢ[ℂ] Algebra X n,
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
        (projectiveFieldFilterEquiv n g) S.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
        (projectiveFieldFilterEquiv n g) S.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting
        (projectiveFieldFilterEquiv n g).symm S.symm.toEquiv ∧
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
        (projectiveFieldFilterEquiv n g).symm S.symm.toEquiv := by
  obtain ⟨s, hs, -⟩ := exists_continuous_unitary_lift_of_isKernelLifting n g T hT
  exact exists_linearIsometryEquiv_of_continuous_unitary_lift n g s hs

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
