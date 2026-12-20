/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorExhaustion
import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterLifting
import Mathlib.Topology.Constructions

/-!
# All maximal filters of finite products of full operator algebras

The indices are arbitrary finite types and the positive matrix sizes may be
different. A compact disjoint union of unit-sphere pairs supplies a common
norming coefficient for every actual maximal BJ filter. Supported rank-one
operators prove injectivity across both block indices and projective pairs.
No maximal-filter exhaustion assumption is used.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization
open scoped NNReal
universe i

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

variable {ι : Type i} [Fintype ι] (n : ι → ℕ) [∀ a, NeZero (n a)]

abbrev ProductAlgebra := ∀ a, Algebra (n a)
abbrev ProductCoordinate := Σ a, RayPair (n a)

/-- Coordinate evaluation is an actual representation of the whole product. -/
def evaluationRepresentation (a : ι) :
    NonUnitalCStarRepresentation (ProductAlgebra n) (Hilbert (n a)) :=
  Pi.evalNonUnitalStarAlgHom ℂ (fun a => Algebra (n a)) a

@[simp] theorem evaluationRepresentation_apply (a : ι) (x : ProductAlgebra n) :
    evaluationRepresentation n a x = x a := rfl

/-- Every operator in the selected block has a supported preimage, so the
full-operator irreducibility proof applies literally to coordinate evaluation. -/
theorem evaluation_isIrreducible (a : ι) :
    (evaluationRepresentation n a).IsIrreducible := by
  classical
  refine ⟨⟨Pi.single a 1, by simp [evaluationRepresentation]⟩, ?_⟩
  intro L hL
  apply (identity_isIrreducible (n a)).2 L
  refine ⟨hL.1, ?_⟩
  intro X x hx
  simpa only [evaluationRepresentation_apply, Pi.single_eq_same,
    identityRepresentation_apply] using hL.2 (Pi.single a X) x hx

/-- Each block/ray pair is a point of the actual product maximal-filter space. -/
def productCoefficientFilter (p : ProductCoordinate n) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) :=
  (coefficientFilterProjectivizationEquiv (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1) p.2).val

@[simp] theorem mem_productCoefficientFilter (p : ProductCoordinate n) (x : ProductAlgebra n) :
    x ∈ (productCoefficientFilter n p : Set (ProductAlgebra n)) ↔
      ‖inner ℂ p.2.2.unitRepresentative (x p.1 p.2.1.unitRepresentative)‖ = ‖x‖ := Iff.rfl

/-- The right BJ kernel of this actual maximal filter is exactly its
coefficient-zero hyperplane in the whole product algebra. -/
theorem kernel_productCoefficientFilter (p : ProductCoordinate n) :
    NormedSpace.birkhoffJamesKernel ℂ
      (productCoefficientFilter n p : Set (ProductAlgebra n)) =
      {x | inner ℂ p.2.2.unitRepresentative (x p.1 p.2.1.unitRepresentative) = 0} := by
  change NormedSpace.birkhoffJamesKernel ℂ
    (coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n p.1)
      (evaluation_isIrreducible n p.1) p.2.1.unitRepresentative p.2.2.unitRepresentative
      p.2.1.norm_unitRepresentative p.2.2.norm_unitRepresentative : Set (ProductAlgebra n)) = _
  rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  rfl

/-- Arbitrary nonzero vector representatives give the literal coefficient
kernel; the real normalization factors cancel from the zero equation. -/
theorem mem_kernel_productCoefficientFilter_mk (a : ι)
    (x y : Hilbert (n a)) (hx : x ≠ 0) (hy : y ≠ 0) (z : ProductAlgebra n) :
    z ∈ NormedSpace.birkhoffJamesKernel ℂ
      (productCoefficientFilter n ⟨a,
        (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy)⟩ : Set _) ↔
      inner ℂ y (z a x) = 0 := by
  change z ∈ NormedSpace.birkhoffJamesKernel ℂ
    ((coefficientFilterProjectivizationEquiv (evaluationRepresentation n a)
      (evaluation_isIrreducible n a)
      (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy)).val : Set _) ↔ _
  rw [coefficientFilterProjectivizationEquiv_mk]
  change z ∈ NormedSpace.birkhoffJamesKernel ℂ
    (coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n a)
      (evaluation_isIrreducible n a) ((‖x‖⁻¹ : ℂ) • x) ((‖y‖⁻¹ : ℂ) • y)
      (norm_smul_inv_norm (𝕜 := ℂ) hx) (norm_smul_inv_norm (𝕜 := ℂ) hy) : Set _) ↔ _
  rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  change inner ℂ ((‖y‖⁻¹ : ℂ) • y) (z a ((‖x‖⁻¹ : ℂ) • x)) = 0 ↔ _
  simp [map_smul, inner_smul_left, inner_smul_right,
    norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]

/-- A supported rank-one operator has global norm one. -/
def productPrivateWitness (p : ProductCoordinate n) : ProductAlgebra n := by
  classical
  exact Pi.single p.1 (rankOneWitness (n p.1) p.2)

@[simp] theorem norm_productPrivateWitness (p : ProductCoordinate n) :
    ‖productPrivateWitness n p‖ = 1 := by
  classical
  simp [productPrivateWitness, Pi.norm_single]

/-- Private witnesses distinguish every actual coordinate, including points
in different-sized blocks. -/
theorem mem_productPrivateWitness_iff (p q : ProductCoordinate n) :
    productPrivateWitness n p ∈ (productCoefficientFilter n q : Set (ProductAlgebra n)) ↔
      q = p := by
  classical
  rcases p with ⟨a, p⟩
  rcases q with ⟨b, q⟩
  by_cases hab : b = a
  · subst b
    rw [mem_productCoefficientFilter, norm_productPrivateWitness]
    change ‖inner ℂ q.2.unitRepresentative
      ((Pi.single a (rankOneWitness (n a) p) : ProductAlgebra n) a q.1.unitRepresentative)‖ = 1 ↔ _
    rw [Pi.single_eq_same]
    have hmem : q ∈ normingProfile (n a) (rankOneWitness (n a) p) ↔ q = p := by
      rw [normingProfile_rankOneWitness, Set.mem_singleton_iff]
    simpa only [mem_normingProfile, norm_rankOneWitness, Sigma.mk.inj_iff,
      heq_eq_eq, true_and] using hmem
  · rw [mem_productCoefficientFilter, norm_productPrivateWitness]
    have hzero : productPrivateWitness n ⟨a, p⟩ b = 0 := by
      simp [productPrivateWitness, Pi.single_eq_of_ne hab]
    rw [hzero]
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, norm_zero, zero_ne_one, false_iff]
    intro heq
    exact hab (congrArg Sigma.fst heq)

theorem productCoefficientFilter_injective : Function.Injective (productCoefficientFilter n) := by
  intro p q hpq
  have hp := (mem_productPrivateWitness_iff n p p).2 rfl
  rw [hpq] at hp
  exact ((mem_productPrivateWitness_iff n p q).1 hp).symm

/-- A compact space of all unit pairs over the finite block index. -/
abbrev ProductUnitCoordinate :=
  Σ a, (Metric.sphere (0 : Hilbert (n a)) 1) × (Metric.sphere (0 : Hilbert (n a)) 1)

private instance unitSphere_compact (a : ι) :
    CompactSpace (Metric.sphere (0 : Hilbert (n a)) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Hilbert (n a)) 1)

private instance productUnitCoordinate_compact : CompactSpace (ProductUnitCoordinate n) :=
  inferInstance

/-- Norming at the global maximum norm, not only at a block norm. -/
def productUnitNormingSet (x : ProductAlgebra n) : Set (ProductUnitCoordinate n) :=
  {p | ‖inner ℂ p.2.2.val (x p.1 p.2.1.val)‖ = ‖x‖}

theorem isClosed_productUnitNormingSet (x : ProductAlgebra n) :
    IsClosed (productUnitNormingSet n x) := by
  apply isClosed_eq _ continuous_const
  apply continuous_sigma
  intro a
  change Continuous (fun p : Metric.sphere (0 : Hilbert (n a)) 1 ×
    Metric.sphere (0 : Hilbert (n a)) 1 => ‖inner ℂ p.2.val (x a p.1.val)‖)
  fun_prop

theorem isCompact_productUnitNormingSet (x : ProductAlgebra n) :
    IsCompact (productUnitNormingSet n x) :=
  (isClosed_productUnitNormingSet n x).isCompact

theorem productUnitNormingSet_nonempty (x : ProductAlgebra n) (hx : x ≠ 0) :
    (productUnitNormingSet n x).Nonempty := by
  classical
  have hindex : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    exact hx (Subsingleton.elim x 0)
  letI : Nonempty ι := hindex
  obtain ⟨a, _, haSup⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset ι) Finset.univ_nonempty (fun b => ‖x b‖₊)
  have ha : ‖x a‖ = ‖x‖ := by
    calc
      ‖x a‖ = ((Finset.univ.sup (fun b => ‖x b‖₊) : ℝ≥0) : ℝ) :=
        congrArg (fun r : ℝ≥0 => (r : ℝ)) haSup.symm
      _ = ‖x‖ := (Pi.norm_def x).symm
  have hxa : x a ≠ 0 := by
    intro hzero
    have hnx : ‖x‖ = 0 := by simpa [hzero] using ha.symm
    exact hx (norm_eq_zero.mp hnx)
  obtain ⟨p, hp⟩ := unitNormingSet_nonempty (n a) (x a) hxa
  refine ⟨⟨a, ⟨p.1, by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1⟩,
    ⟨p.2, by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2.1⟩⟩, ?_⟩
  exact hp.2.2.trans ha

theorem productUnitNormingSet_subset_of_orthogonalSet_subset
    {x y : ProductAlgebra n}
    (hxy : NormedSpace.birkhoffJamesOrthogonalSet ℂ x ⊆
      NormedSpace.birkhoffJamesOrthogonalSet ℂ y) :
    productUnitNormingSet n x ⊆ productUnitNormingSet n y := by
  intro p hp
  have hx : ‖p.2.1.val‖ = 1 := by simpa using p.2.1.property
  have hy : ‖p.2.2.val‖ = 1 := by simpa using p.2.2.property
  let U := coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1) p.2.1.val p.2.2.val hx hy
  exact U.isFilter.mem_of_subset ℂ hxy hp

variable [Nonempty ι]

/-- Exhaustion for a nonzero finite product, with arbitrary unequal positive
block sizes. Nonempty index is essential: the zero algebra has an actual
maximal filter although it has no block/ray coordinates. -/
theorem productCoefficientFilter_surjective : Function.Surjective (productCoefficientFilter n) := by
  classical
  let a₀ : ι := Classical.choice (inferInstance : Nonempty ι)
  letI : Nontrivial (ProductAlgebra n) := by
    refine ⟨⟨0, Pi.single a₀ (1 : Algebra (n a₀)), ?_⟩⟩
    intro hzero
    have h := congrFun hzero a₀
    exact zero_ne_one (by simpa only [Pi.zero_apply, Pi.single_eq_same] using h)
  intro U
  let I := {x : ProductAlgebra n // x ∈ U ∧ x ≠ 0}
  obtain ⟨x₀, hx₀U, hx₀⟩ := U.isMaximal.exists_ne_zero ℂ
  let i₀ : I := ⟨x₀, hx₀U, hx₀⟩
  letI : Nonempty I := ⟨i₀⟩
  let N : I → Set (ProductUnitCoordinate n) := fun x => productUnitNormingSet n x.val
  have hdir : Directed (· ⊇ ·) N := by
    intro x y
    obtain ⟨z, hzU, hzx, hzy⟩ := U.isFilter.directed ℂ x.property.1 y.property.1
    have hz : z ≠ 0 := by
      intro hz0
      have hself : NormedSpace.BirkhoffJamesOrthogonal ℂ x.val x.val := by
        apply hzx
        rw [hz0, NormedSpace.birkhoffJamesOrthogonalSet_zero]
        trivial
      exact x.property.2 ((NormedSpace.birkhoffJamesOrthogonal_self_iff (𝕜 := ℂ) x.val).1 hself)
    exact ⟨⟨z, hzU, hz⟩,
      productUnitNormingSet_subset_of_orthogonalSet_subset n hzx,
      productUnitNormingSet_subset_of_orthogonalSet_subset n hzy⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    N hdir (fun x => productUnitNormingSet_nonempty n x.val x.property.2)
    (fun x => isCompact_productUnitNormingSet n x.val)
    (fun x => isClosed_productUnitNormingSet n x.val)
  have hx : ‖p.2.1.val‖ = 1 := by simpa using p.2.1.property
  have hy : ‖p.2.2.val‖ = 1 := by simpa using p.2.2.property
  let V := coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1) p.2.1.val p.2.2.val hx hy
  have hUsub : (U : Set (ProductAlgebra n)) ⊆ V := by
    intro x hxU
    by_cases hx0 : x = 0
    · change ‖inner ℂ p.2.2.val (x p.1 p.2.1.val)‖ = ‖x‖
      simp [hx0]
    · exact Set.mem_iInter.mp hp (⟨x, hxU, hx0⟩ : I)
  have hUV : U = V := (NormedSpace.MaximalBirkhoffJamesFilter.subset_iff_eq).1 hUsub
  let q := coefficientFilterUnitPoint (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1) p.2.1.val p.2.2.val hx hy
  refine ⟨⟨p.1, (coefficientFilterProjectivizationEquiv (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1)).symm q⟩, ?_⟩
  change (coefficientFilterProjectivizationEquiv (evaluationRepresentation n p.1)
    (evaluation_isIrreducible n p.1)
    ((coefficientFilterProjectivizationEquiv (evaluationRepresentation n p.1)
      (evaluation_isIrreducible n p.1)).symm q)).val = U
  rw [Equiv.apply_symm_apply]
  exact hUV.symm

/-- Exact coordinates for every actual maximal filter of the product. -/
def productCoordinateEquiv : ProductCoordinate n ≃
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) :=
  Equiv.ofBijective (productCoefficientFilter n)
    ⟨productCoefficientFilter_injective n, productCoefficientFilter_surjective n⟩

@[simp] theorem productCoordinateEquiv_apply (p : ProductCoordinate n) :
    productCoordinateEquiv n p = productCoefficientFilter n p := rfl

/-- Private rank-one witnesses now distinguish every actual maximal filter,
not merely the initially displayed coefficient family. -/
theorem product_private_witness
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :
    ∃ x : ProductAlgebra n,
      ∀ V : NormedSpace.MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n),
        x ∈ (V : Set (ProductAlgebra n)) ↔ V = U := by
  obtain ⟨p, rfl⟩ := (productCoordinateEquiv n).surjective U
  refine ⟨productPrivateWitness n p, ?_⟩
  intro V
  obtain ⟨q, rfl⟩ := (productCoordinateEquiv n).surjective V
  change productPrivateWitness n p ∈
      (productCoefficientFilter n q : Set (ProductAlgebra n)) ↔
    productCoordinateEquiv n q = productCoordinateEquiv n p
  constructor
  · intro hx
    exact congrArg (productCoordinateEquiv n) ((mem_productPrivateWitness_iff n p q).1 hx)
  · intro hqp
    exact (mem_productPrivateWitness_iff n p q).2 ((productCoordinateEquiv n).injective hqp)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
