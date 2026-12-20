/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NormingProfiles
import MathlibAnnex.Analysis.Normed.GeometricStructure.NormingIncidence
import Mathlib.Topology.Compactness.Compact

/-!
# All maximal filters of a finite full operator algebra

The proof takes place on the compact product of two ordinary unit spheres.
It uses the actual BJ-filter directedness and maximality predicates. In
particular, no classification of irreducible representations and no assertion
that a coefficient family is exhaustive is used as a premise.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

/-- Unit-vector representatives of a literal coefficient norming profile. -/
def unitNormingSet (n : ℕ) (a : Algebra n) : Set (Hilbert n × Hilbert n) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖inner ℂ p.2 (a p.1)‖ = ‖a‖}

theorem isClosed_unitNormingSet (n : ℕ) (a : Algebra n) :
    IsClosed (unitNormingSet n a) := by
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))

theorem isCompact_unitNormingSet (n : ℕ) (a : Algebra n) :
    IsCompact (unitNormingSet n a) := by
  have hcompact := (isCompact_sphere (0 : Hilbert n) 1).prod
    (isCompact_sphere (0 : Hilbert n) 1)
  apply hcompact.of_isClosed_subset (isClosed_unitNormingSet n a)
  intro p hp
  simpa only [Set.mem_prod, Metric.mem_sphere, dist_zero_right] using
    And.intro hp.1 hp.2.1

theorem unitNormingSet_nonempty (n : ℕ) [NeZero n]
    (a : Algebra n) (ha : a ≠ 0) : (unitNormingSet n a).Nonempty := by
  obtain ⟨p, hp⟩ := normingProfile_nonempty_of_ne_zero n a ha
  exact ⟨(p.1.unitRepresentative, p.2.unitRepresentative),
    p.1.norm_unitRepresentative, p.2.norm_unitRepresentative, hp⟩

/-- The order-filter upper-set law transports actual norming pairs. -/
theorem unitNormingSet_subset_of_orthogonalSet_subset (n : ℕ) [NeZero n]
    {a b : Algebra n}
    (hab : NormedSpace.birkhoffJamesOrthogonalSet ℂ a ⊆
      NormedSpace.birkhoffJamesOrthogonalSet ℂ b) :
    unitNormingSet n a ⊆ unitNormingSet n b := by
  intro p hp
  refine ⟨hp.1, hp.2.1, ?_⟩
  let V := coefficientMaximalBirkhoffJamesFilter (identityRepresentation n)
    (identity_isIrreducible n) p.1 p.2 hp.1 hp.2.1
  have haV : a ∈ (V : Set (Algebra n)) := hp.2.2
  have hbV := V.isFilter.mem_of_subset ℂ hab haV
  exact hbV

/-- Exhaustion of the actual maximal-filter carrier by projective pairs. -/
theorem coefficientFilter_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (coefficientFilter n) := by
  classical
  letI : NormedSpace ℝ (Algebra n) := NormedSpace.restrictScalars ℝ ℂ (Algebra n)
  intro U
  let I := {a : Algebra n // a ∈ U ∧ a ≠ 0}
  obtain ⟨a₀, ha₀U, ha₀⟩ := U.isMaximal.exists_ne_zero ℂ
  let i₀ : I := ⟨a₀, ha₀U, ha₀⟩
  letI : Nonempty I := ⟨i₀⟩
  let N : I → Set (Hilbert n × Hilbert n) := fun a => unitNormingSet n a.val
  have hdir : Directed (· ⊇ ·) N := by
    intro a b
    obtain ⟨c, hcU, hca, hcb⟩ := U.isFilter.directed ℂ a.property.1 b.property.1
    have hc : c ≠ 0 := by
      intro hc0
      have hself : NormedSpace.BirkhoffJamesOrthogonal ℂ a.val a.val := by
        apply hca
        rw [hc0, NormedSpace.birkhoffJamesOrthogonalSet_zero]
        trivial
      exact a.property.2 ((NormedSpace.birkhoffJamesOrthogonal_self_iff (𝕜 := ℂ) a.val).1 hself)
    exact ⟨⟨c, hcU, hc⟩,
      unitNormingSet_subset_of_orthogonalSet_subset n hca,
      unitNormingSet_subset_of_orthogonalSet_subset n hcb⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    N hdir (fun a => unitNormingSet_nonempty n a.val a.property.2)
    (fun a => isCompact_unitNormingSet n a.val)
    (fun a => isClosed_unitNormingSet n a.val)
  have hp₀ : p ∈ unitNormingSet n a₀ := Set.mem_iInter.mp hp i₀
  let V := coefficientMaximalBirkhoffJamesFilter (identityRepresentation n)
    (identity_isIrreducible n) p.1 p.2 hp₀.1 hp₀.2.1
  have hUsub : (U : Set (Algebra n)) ⊆ V := by
    intro a haU
    by_cases ha : a = 0
    · change ‖inner ℂ p.2 (a p.1)‖ = ‖a‖
      simp [ha]
    · have hpa := Set.mem_iInter.mp hp (⟨a, haU, ha⟩ : I)
      exact hpa.2.2
  have hUV : U = V :=
    (NormedSpace.MaximalBirkhoffJamesFilter.subset_iff_eq).1 hUsub
  let hx : p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp₀.1]; exact one_ne_zero)
  let hy : p.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp₀.2.1]; exact one_ne_zero)
  refine ⟨(Projectivization.mk ℂ p.1 hx, Projectivization.mk ℂ p.2 hy), ?_⟩
  rw [coefficientFilter_mk_of_norm_eq_one n p.1 p.2 hp₀.1 hp₀.2.1]
  exact hUV.symm

/-- The whole actual MF space, with the same inverse supplied by bijectivity. -/
def coordinateEquiv (n : ℕ) [NeZero n] :
    RayPair n ≃ NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n) :=
  Equiv.ofBijective (coefficientFilter n)
    ⟨coefficientFilter_injective n, coefficientFilter_surjective n⟩

@[simp]
theorem coordinateEquiv_apply (n : ℕ) [NeZero n] (p : RayPair n) :
    coordinateEquiv n p = coefficientFilter n p := rfl

@[simp]
theorem coordinateEquiv_symm_apply_apply (n : ℕ) [NeZero n] (p : RayPair n) :
    (coordinateEquiv n).symm (coefficientFilter n p) = p :=
  (coordinateEquiv n).symm_apply_apply p

theorem identity_coefficientFamily_eq_univ (n : ℕ) [NeZero n] :
    coefficientMaximalBirkhoffJamesFilterFamily (identityRepresentation n)
      (identity_isIrreducible n) = Set.univ := by
  rw [← range_coefficientFilter]
  exact Set.range_eq_univ.mpr (coefficientFilter_surjective n)

/-- Norming profiles are now identified with the whole literal MF norming set. -/
theorem image_normingProfile (n : ℕ) [NeZero n] (a : Algebra n) :
    coordinateEquiv n '' normingProfile n a =
      NormedSpace.MaximalBirkhoffJamesFilter.elementNormingSet a := by
  ext U
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hU
    refine ⟨(coordinateEquiv n).symm U, ?_, (coordinateEquiv n).apply_symm_apply U⟩
    change a ∈ (coordinateEquiv n ((coordinateEquiv n).symm U) : Set (Algebra n))
    simpa only [Equiv.apply_symm_apply] using! hU

/-- The rank-one private witness is valid for every actual maximal filter. -/
def privateWitness (n : ℕ) [NeZero n]
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n)) : Algebra n :=
  rankOneWitness n ((coordinateEquiv n).symm U)

theorem mem_privateWitness_iff (n : ℕ) [NeZero n]
    (U V : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n)) :
    privateWitness n U ∈ (V : Set (Algebra n)) ↔ V = U := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv n).surjective U
  obtain ⟨q, rfl⟩ := (coordinateEquiv n).surjective V
  simp only [privateWitness, Equiv.symm_apply_apply]
  change q ∈ normingProfile n (rankOneWitness n p) ↔
    coordinateEquiv n q = coordinateEquiv n p
  rw [normingProfile_rankOneWitness, Set.mem_singleton_iff]
  exact (coordinateEquiv n).injective.eq_iff.symm

/-- Literal union closure is the identity for every, including empty, family. -/
theorem subset_iUnion_iff_mem (n : ℕ) [NeZero n]
    (E : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n)))
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n)) :
    (U : Set (Algebra n)) ⊆ ⋃ V ∈ E, (V : Set (Algebra n)) ↔ U ∈ E := by
  apply NormedSpace.MaximalBirkhoffJamesFilter.subset_iUnion_iff_mem_of_private_witness
  intro V
  refine ⟨privateWitness n V, Set.ext fun W => ?_⟩
  exact mem_privateWitness_iff n V W

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
