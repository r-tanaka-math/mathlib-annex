/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2FilterClosures

/-!
# Every raw meet automorphism preserves ordinary mixed incidence on M₂

Unitary graphs are recovered as the maximal proper raw-meet closed sets.
Consequently an arbitrary prescribed closure automorphism permutes every
realized norming set, and therefore preserves all intersection--union
incidences. No regularity, linearity, or finite-family restriction is imposed.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

theorem unitaryGraph_nonempty (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    (unitaryGraph U).Nonempty := by
  rw [← normingProfile_unitary 2 U]
  apply normingProfile_nonempty_of_ne_zero
  apply norm_ne_zero_iff.mp
  exact ne_of_eq_of_ne U.norm_toContinuousLinearMap one_ne_zero

theorem unitaryGraph_ne_univ (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    unitaryGraph U ≠ Set.univ := by
  intro hU
  obtain ⟨p, hp⟩ := unitaryGraph_nonempty U
  have hq : (p.1, orthogonalRay p.2) ∈ unitaryGraph U := by rw [hU]; trivial
  exact orthogonalRay_ne_self p.2 (hq.symm.trans hp)

theorem unitaryGraph_not_subset_orthogonalPair
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (p : RayPair 2) :
    ¬ unitaryGraph U ⊆ {p, simultaneousOrthogonal p} := by
  obtain ⟨q, hq⟩ := exists_ray_not_fixed_by_rayReflection p.1
  have hqp : q ≠ p.1 := by
    rintro rfl
    exact hq (rayReflection_fixes_ray p.1)
  have hqorth : q ≠ orthogonalRay p.1 := by
    rintro rfl
    apply hq
    simpa only [rayReflection_fixes_ray] using
      (orthogonalRay_unitary (rayReflection p.1) p.1).symm
  intro hsub
  have hmem := hsub (show (q, Projectivization.ofLinearIsometryEquiv U q) ∈
      unitaryGraph U from rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with he | he
  · exact hqp (congrArg Prod.fst he)
  · exact hqorth (congrArg Prod.fst he)

theorem unitaryGraph_subset_iff (U V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    unitaryGraph U ⊆ unitaryGraph V ↔ unitaryGraph U = unitaryGraph V := by
  constructor
  · intro hsub
    by_contra hne
    obtain ⟨p, hp⟩ := unitaryGraph_nonempty U
    have hpair := unitaryGraph_inter_eq_pair U V p hp (hsub hp) hne
    apply unitaryGraph_not_subset_orthogonalPair U p
    intro q hq
    rw [← hpair]
    exact ⟨hq, hsub hq⟩
  · intro he
    rw [he]

def IsMaximalProperMeetClosed (C : Set (RayPair 2)) : Prop :=
  coordinateMeetClosure 2 C = C ∧ C ≠ Set.univ ∧
    ∀ D : Set (RayPair 2), coordinateMeetClosure 2 D = D →
      C ⊆ D → D ≠ Set.univ → D = C

theorem isMaximalProperMeetClosed_unitaryGraph (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    IsMaximalProperMeetClosed (unitaryGraph U) := by
  refine ⟨coordinateMeetClosure_unitaryGraph U, unitaryGraph_ne_univ U, ?_⟩
  intro D hD hUD hDuniv
  rcases (coordinateMeetClosure_eq_self_iff D).mp hD with
    rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨V, rfl⟩ | htop
  · obtain ⟨p, hp⟩ := unitaryGraph_nonempty U
    exact False.elim (hUD hp)
  · exact False.elim (unitaryGraph_not_subset_orthogonalPair U p
      (hUD.trans (Set.singleton_subset_iff.mpr (Set.mem_insert p _))))
  · exact False.elim (unitaryGraph_not_subset_orthogonalPair U p hUD)
  · exact ((unitaryGraph_subset_iff U V).mp hUD).symm
  · exact False.elim (hDuniv htop)

theorem isMaximalProperMeetClosed_iff (C : Set (RayPair 2)) :
    IsMaximalProperMeetClosed C ↔
      ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2, C = unitaryGraph U := by
  constructor
  · rintro ⟨hC, hCuniv, hmax⟩
    rcases (coordinateMeetClosure_eq_self_iff C).mp hC with
      rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | hU | htop
    · let U := LinearIsometryEquiv.refl ℂ (Hilbert 2)
      have he := hmax (unitaryGraph U) (coordinateMeetClosure_unitaryGraph U)
        (Set.empty_subset _) (unitaryGraph_ne_univ U)
      obtain ⟨p, hp⟩ := unitaryGraph_nonempty U
      have hp' : p ∈ (∅ : Set (RayPair 2)) := by simpa only [he] using hp
      exact False.elim hp'
    · obtain ⟨U, hpU⟩ := exists_unitaryGraph_mem p
      have he := hmax (unitaryGraph U) (coordinateMeetClosure_unitaryGraph U)
        (Set.singleton_subset_iff.mpr hpU) (unitaryGraph_ne_univ U)
      refine False.elim (unitaryGraph_not_subset_orthogonalPair U p ?_)
      rw [he]
      exact Set.singleton_subset_iff.mpr (Set.mem_insert p _)
    · obtain ⟨U, hpU⟩ := exists_unitaryGraph_mem p
      have hsub : {p, simultaneousOrthogonal p} ⊆ unitaryGraph U := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact hpU
        · exact (mem_unitaryGraph_simultaneousOrthogonal U p).mpr hpU
      have he := hmax (unitaryGraph U) (coordinateMeetClosure_unitaryGraph U)
        hsub (unitaryGraph_ne_univ U)
      exact False.elim (unitaryGraph_not_subset_orthogonalPair U p he.subset)
    · exact hU
    · exact False.elim (hCuniv htop)
  · rintro ⟨U, rfl⟩
    exact isMaximalProperMeetClosed_unitaryGraph U

theorem isMaximalProperMeetClosed_image
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (C : Set (RayPair 2)) (hC : IsMaximalProperMeetClosed C) :
    IsMaximalProperMeetClosed (h '' C) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hh C, hC.1]
  · intro htop
    apply hC.2.1
    have he := congrArg (Set.image h.symm) htop
    simpa only [Equiv.symm_image_image, Set.image_univ_of_surjective h.symm.surjective] using he
  · intro D hD hCD hDuniv
    have hD' : coordinateMeetClosure 2 (h.symm '' D) = h.symm '' D := by
      rw [← hh.symm D, hD]
    have hCD' : C ⊆ h.symm '' D := by
      intro p hp
      exact ⟨h p, hCD (Set.mem_image_of_mem h hp), h.symm_apply_apply p⟩
    have hDuniv' : h.symm '' D ≠ Set.univ := by
      intro ht
      apply hDuniv
      have he := congrArg (Set.image h) ht
      simpa only [Equiv.image_symm_image, Set.image_univ_of_surjective h.surjective] using he
    have he := hC.2.2 (h.symm '' D) hD' hCD' hDuniv'
    have himage := congrArg (Set.image h) he
    simpa only [Equiv.image_symm_image] using himage

theorem exists_image_unitaryGraph
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    ∃ V : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2, h '' unitaryGraph U = unitaryGraph V :=
  (isMaximalProperMeetClosed_iff _).mp
    (isMaximalProperMeetClosed_image h hh _ (isMaximalProperMeetClosed_unitaryGraph U))

theorem meetEquiv_realized_profiles
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (a : Algebra 2) : ∃ b : Algebra 2, normingProfile 2 b = h '' normingProfile 2 a := by
  rcases normingProfile_trichotomy a with htop | ⟨p, hp⟩ | ⟨U, hU⟩
  · exact ⟨0, by rw [normingProfile_zero, htop, Set.image_univ_of_surjective h.surjective]⟩
  · exact ⟨rankOneWitness 2 (h p), by
      rw [normingProfile_rankOneWitness, hp, Set.image_singleton]⟩
  · obtain ⟨V, hV⟩ := exists_image_unitaryGraph h hh U
    exact ⟨V.toContinuousLinearMap, by rw [normingProfile_unitary, hU, hV]⟩

theorem meetEquiv_realized_profiles_reverse
    (h : RayPair 2 ≃ RayPair 2)
    (hh : ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2) h)
    (b : Algebra 2) : ∃ a : Algebra 2, normingProfile 2 b = h '' normingProfile 2 a := by
  obtain ⟨a, ha⟩ := meetEquiv_realized_profiles h.symm hh.symm b
  exact ⟨a, by rw [ha, Equiv.image_symm_image]⟩

theorem realized_elementNormingSets_coordinateFilterMap (n : ℕ) [NeZero n]
    (h : RayPair n ≃ RayPair n)
    (hf : ∀ a : Algebra n, ∃ b : Algebra n,
      normingProfile n b = h '' normingProfile n a) (a : Algebra n) :
    ∃ b : Algebra n,
      NormedSpace.MaximalBirkhoffJamesFilter.elementNormingSet b =
        coordinateFilterMap n h '' NormedSpace.MaximalBirkhoffJamesFilter.elementNormingSet a := by
  obtain ⟨b, hb⟩ := hf a
  refine ⟨b, ?_⟩
  rw [← image_normingProfile n a, ← image_normingProfile n b, hb,
    Set.image_image, Set.image_image]
  apply congrArg (fun f : RayPair n →
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n) => f '' normingProfile n a)
  funext p
  exact (coordinateFilterMap_apply n h p).symm

def filterCoordinateMap (n : ℕ) [NeZero n]
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n)) : RayPair n ≃ RayPair n :=
  ((coordinateEquiv n).trans h).trans (coordinateEquiv n).symm

@[simp]
theorem coordinateFilterMap_filterCoordinateMap (n : ℕ) [NeZero n]
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n)) :
    coordinateFilterMap n (filterCoordinateMap n h) = h := by
  ext U
  simp [coordinateFilterMap, filterCoordinateMap]

theorem isClosureEquiv_coordinateMeetClosure_filterCoordinateMap
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) :
    ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2)
      (filterCoordinateMap 2 h) := by
  apply hh.induced
  intro p
  change coordinateEquiv 2 ((coordinateEquiv 2).symm (h (coordinateEquiv 2 p))) =
    h (coordinateEquiv 2 p)
  exact (coordinateEquiv 2).apply_symm_apply _

/-- The same prescribed actual MF equivalence preserves every ordinary mixed
incidence, including an empty intersection or an empty union. -/
theorem intersectionUnionIncidence_image_iff_of_meetEquiv
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h)
    (E F : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) :
    NormedSpace.MaximalBirkhoffJamesFilter.IntersectionUnionIncidence (h '' E) (h '' F) ↔
      NormedSpace.MaximalBirkhoffJamesFilter.IntersectionUnionIncidence E F := by
  let e := filterCoordinateMap 2 h
  have he := isClosureEquiv_coordinateMeetClosure_filterCoordinateMap h hh
  apply NormedSpace.MaximalBirkhoffJamesFilter.intersectionUnionIncidence_image_iff_of_norming_sets
  · intro a
    simpa only [e, coordinateFilterMap_filterCoordinateMap] using
      realized_elementNormingSets_coordinateFilterMap 2 e (meetEquiv_realized_profiles e he) a
  · intro b
    obtain ⟨a, ha⟩ := meetEquiv_realized_profiles_reverse e he b
    refine ⟨a, ?_⟩
    rw [← image_normingProfile 2 a, ← image_normingProfile 2 b, ha,
      Set.image_image, Set.image_image]
    apply congrArg (fun f : RayPair 2 →
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) => f '' normingProfile 2 a)
    funext p
    simp [e, filterCoordinateMap]

theorem meetEquiv_iff_intersectionUnionIncidence
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h ↔
      ∀ E F, NormedSpace.MaximalBirkhoffJamesFilter.IntersectionUnionIncidence
        (h '' E) (h '' F) ↔
        NormedSpace.MaximalBirkhoffJamesFilter.IntersectionUnionIncidence E F := by
  constructor
  · exact intersectionUnionIncidence_image_iff_of_meetEquiv h
  · exact NormedSpace.MaximalBirkhoffJamesFilter.isClosureEquiv_meetClosure_of_incidence h

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
