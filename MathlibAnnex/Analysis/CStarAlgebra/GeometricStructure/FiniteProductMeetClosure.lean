/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2FilterClosures
import MathlibAnnex.Analysis.Normed.GeometricStructure.NormingIncidence

/-!
# Raw second closure of finite full-operator products

The raw closure is pulled back from the whole actual maximal-filter carrier.
Supported operators relate it to each block's actual closure. A pair in two
different blocks is exposed by an explicit supported rank-one operator.
No first-closure adjacency is used for the second-closure graph.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Classical LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

universe u
variable {ι : Type u} [Fintype ι] [Nonempty ι]
variable (n : ι → ℕ) [∀ i, NeZero (n i)]

def productNormingProfile (x : ProductAlgebra n) : Set (ProductCoordinate n) :=
  {p | x ∈ (productCoefficientFilter n p : Set (ProductAlgebra n))}

@[simp] theorem mem_productNormingProfile (x : ProductAlgebra n) (p : ProductCoordinate n) :
    p ∈ productNormingProfile n x ↔
      ‖inner ℂ p.2.2.unitRepresentative (x p.1 p.2.1.unitRepresentative)‖ = ‖x‖ := Iff.rfl

def productCoordinateMeetClosure : ClosureOperator (Set (ProductCoordinate n)) :=
  (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (ProductAlgebra n)).induced
    (productCoefficientFilter n)

theorem mem_productCoordinateMeetClosure (E : Set (ProductCoordinate n))
    (p : ProductCoordinate n) :
    p ∈ productCoordinateMeetClosure n E ↔
      ∀ x : ProductAlgebra n, E ⊆ productNormingProfile n x → p ∈ productNormingProfile n x := by
  change productCoefficientFilter n p ∈
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (ProductAlgebra n)
      (productCoefficientFilter n '' E) ↔ _
  rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure]
  constructor
  · intro h x hx
    apply h
    simp only [Set.mem_iInter]
    rintro U ⟨q, hq, rfl⟩
    exact hx hq
  · intro h x hx
    apply h x
    intro q hq
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hx (productCoefficientFilter n q))
      ⟨q, hq, rfl⟩

theorem image_productCoordinateMeetClosure (E : Set (ProductCoordinate n)) :
    productCoordinateEquiv n '' productCoordinateMeetClosure n E =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (ProductAlgebra n)
        (productCoordinateEquiv n '' E) :=
  ClosureOperator.image_induced _ _ (productCoefficientFilter_surjective n) E

@[simp] theorem productCoordinateMeetClosure_normingProfile (x : ProductAlgebra n) :
    productCoordinateMeetClosure n (productNormingProfile n x) = productNormingProfile n x := by
  apply Set.Subset.antisymm
  · intro p hp
    exact (mem_productCoordinateMeetClosure n _ p).mp hp x (Set.Subset.refl _)
  · exact (productCoordinateMeetClosure n).le_closure _

theorem norm_block_eq_of_mem_productNormingProfile
    (x : ProductAlgebra n) (p : ProductCoordinate n) (hp : p ∈ productNormingProfile n x) :
    ‖x p.1‖ = ‖x‖ := by
  apply le_antisymm (norm_le_pi_norm x p.1)
  rw [← hp]
  calc
    ‖inner ℂ p.2.2.unitRepresentative (x p.1 p.2.1.unitRepresentative)‖ ≤
        ‖p.2.2.unitRepresentative‖ * ‖x p.1 p.2.1.unitRepresentative‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖x p.1‖ := by
      simpa only [p.2.2.norm_unitRepresentative, one_mul,
        p.2.1.norm_unitRepresentative, mul_one] using (x p.1).le_opNorm p.2.1.unitRepresentative

theorem mem_normingProfile_block_of_mem_productNormingProfile
    (x : ProductAlgebra n) (p : ProductCoordinate n) (hp : p ∈ productNormingProfile n x) :
    p.2 ∈ normingProfile (n p.1) (x p.1) := by
  rw [mem_normingProfile, norm_block_eq_of_mem_productNormingProfile n x p hp]
  exact hp

theorem productNormingProfile_single (i : ι) (a : Algebra (n i)) (ha : a ≠ 0) :
    productNormingProfile n (Pi.single i a) = Sigma.mk i '' normingProfile (n i) a := by
  classical
  ext p
  rcases p with ⟨j, p⟩
  by_cases hji : j = i
  · subst j
    simp only [mem_productNormingProfile, Pi.single_eq_same, Pi.norm_single,
      mem_normingProfile, Set.mem_image]
    constructor
    · intro hp
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, heq⟩
      have hpq : q = p := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using heq
      simpa only [hpq] using hq
  · have hzero : (Pi.single i a : ProductAlgebra n) j = 0 := Pi.single_eq_of_ne hji _
    simp only [mem_productNormingProfile, hzero, ContinuousLinearMap.zero_apply,
      inner_zero_right, norm_zero, Pi.norm_single]
    constructor
    · intro hz
      exact False.elim (ha (norm_eq_zero.mp hz.symm))
    · rintro ⟨q, _, heq⟩
      exact False.elim (hji (congrArg Sigma.fst heq).symm)

/-- Along one block, the actual product closure restricts to the actual block
closure. Nonempty input is essential to compare the global and block norms. -/
theorem mem_productCoordinateMeetClosure_block_iff (i : ι)
    (E : Set (RayPair (n i))) (hE : E.Nonempty) (p : RayPair (n i)) :
    Sigma.mk i p ∈ productCoordinateMeetClosure n (Sigma.mk i '' E) ↔
      p ∈ coordinateMeetClosure (n i) E := by
  classical
  rw [mem_productCoordinateMeetClosure, mem_coordinateMeetClosure]
  constructor
  · intro hp a ha
    by_cases ha0 : a = 0
    · simp only [ha0, normingProfile_zero, Set.mem_univ]
    · have hs : Sigma.mk i '' E ⊆ productNormingProfile n (Pi.single i a) := by
        rw [productNormingProfile_single n i a ha0]
        exact Set.image_mono ha
      have h := hp (Pi.single i a) hs
      simpa only [mem_productNormingProfile, Pi.single_eq_same, Pi.norm_single,
        mem_normingProfile] using h
  · intro hp x hx
    obtain ⟨q, hq⟩ := hE
    have hq' := hx (Set.mem_image_of_mem (Sigma.mk i) hq)
    have hnorm : ‖x i‖ = ‖x‖ := norm_block_eq_of_mem_productNormingProfile n x ⟨i,q⟩ hq'
    have hloc : E ⊆ normingProfile (n i) (x i) := by
      intro r hr
      exact mem_normingProfile_block_of_mem_productNormingProfile n x ⟨i,r⟩
        (hx (Set.mem_image_of_mem (Sigma.mk i) hr))
    have h := hp (x i) hloc
    simpa only [mem_productNormingProfile, mem_normingProfile, hnorm] using h

/-- A nonzero common block normer excludes every other block from the closure. -/
theorem productCoordinateMeetClosure_block_eq_image (i : ι)
    (E : Set (RayPair (n i))) (hE : E.Nonempty)
    (a : Algebra (n i)) (ha : a ≠ 0) (hEa : E ⊆ normingProfile (n i) a) :
    productCoordinateMeetClosure n (Sigma.mk i '' E) =
      Sigma.mk i '' coordinateMeetClosure (n i) E := by
  ext p
  constructor
  · intro hp
    have hsup : Sigma.mk i '' E ⊆ productNormingProfile n (Pi.single i a) := by
      rw [productNormingProfile_single n i a ha]
      exact Set.image_mono hEa
    have hprof := (mem_productCoordinateMeetClosure n _ p).mp hp (Pi.single i a) hsup
    rw [productNormingProfile_single n i a ha] at hprof
    obtain ⟨q, _, rfl⟩ := hprof
    exact ⟨q, (mem_productCoordinateMeetClosure_block_iff n i E hE q).mp hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (mem_productCoordinateMeetClosure_block_iff n i E hE q).mpr hq

/-- The two supported rank-one entries expose exactly a cross-block pair. -/
theorem productNormingProfile_two_private (i j : ι) (hij : i ≠ j)
    (p : RayPair (n i)) (q : RayPair (n j)) :
    productNormingProfile n
      (Pi.single i (rankOneWitness (n i) p) + Pi.single j (rankOneWitness (n j) q)) =
        {Sigma.mk i p, Sigma.mk j q} := by
  classical
  let x : ProductAlgebra n :=
    Pi.single i (rankOneWitness (n i) p) + Pi.single j (rankOneWitness (n j) q)
  have hnorm : ‖x‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro k
      by_cases hki : k = i
      · subst k
        simp [x, hij]
      · by_cases hkj : k = j
        · subst k
          simp [x, hij, Ne.symm hij]
        · simp [x, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    · calc
        1 = ‖x i‖ := by simp [x, hij]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
  ext r
  rcases r with ⟨k,r⟩
  by_cases hki : k = i
  · subst k
    have hx : x i = rankOneWitness (n i) p := by simp [x, hij]
    change ‖inner ℂ r.2.unitRepresentative (x i r.1.unitRepresentative)‖ = ‖x‖ ↔ _
    rw [hx, hnorm]
    have hmem := Set.ext_iff.mp (normingProfile_rankOneWitness (n i) p) r
    simpa [mem_normingProfile, hij, Sigma.mk.inj_iff] using hmem
  · by_cases hkj : k = j
    · subst k
      have hx : x j = rankOneWitness (n j) q := by simp [x, hij, Ne.symm hij]
      change ‖inner ℂ r.2.unitRepresentative (x j r.1.unitRepresentative)‖ = ‖x‖ ↔ _
      rw [hx, hnorm]
      have hmem := Set.ext_iff.mp (normingProfile_rankOneWitness (n j) q) r
      simpa [mem_normingProfile, hij, Ne.symm hij, Sigma.mk.inj_iff] using hmem
    · have hx : x k = 0 := by simp [x, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      change ‖inner ℂ r.2.unitRepresentative (x k r.1.unitRepresentative)‖ = ‖x‖ ↔ _
      rw [hx, hnorm]
      simp [hki, hkj, Sigma.mk.inj_iff]

theorem productCoordinateMeetClosure_pair_of_ne (i j : ι) (hij : i ≠ j)
    (p : RayPair (n i)) (q : RayPair (n j)) :
    productCoordinateMeetClosure n {Sigma.mk i p, Sigma.mk j q} =
      {Sigma.mk i p, Sigma.mk j q} := by
  rw [← productNormingProfile_two_private n i j hij p q,
    productCoordinateMeetClosure_normingProfile]

theorem meetClosure_pair_productCoefficientFilter_of_ne (i j : ι) (hij : i ≠ j)
    (p : RayPair (n i)) (q : RayPair (n j)) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (ProductAlgebra n)
      {productCoefficientFilter n ⟨i,p⟩, productCoefficientFilter n ⟨j,q⟩} =
        {productCoefficientFilter n ⟨i,p⟩, productCoefficientFilter n ⟨j,q⟩} := by
  have h := image_productCoordinateMeetClosure n {Sigma.mk i p, Sigma.mk j q}
  rw [productCoordinateMeetClosure_pair_of_ne n i j hij p q] at h
  simpa only [Set.image_pair, productCoordinateEquiv_apply] using h.symm

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
