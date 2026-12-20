/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import MathlibAnnex.Analysis.CStarAlgebra.Commutative.NormingClosure
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterCoordinates
import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterSpaceEquiv

/-!
# All maximal Birkhoff--James filters of `C₀(X, ℂ)` are evaluations

Surjectivity is proved directly from the actual order-filter predicate.
Nonzero members of a maximal filter yield a reverse-directed family of
nonempty compact norming sets. Cantor's intersection theorem gives a common
point, and maximality identifies the filter with its evaluation filter.
No representation-classification or Riesz-representation premise is used.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical ZeroAtInfty
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.CZero

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

theorem exists_norm_one_at (x : X) :
    ∃ f : C₀(X, ℂ), ‖f‖ = 1 ∧ f x = 1 := by
  obtain ⟨f, -, hfn, hfx, -, -⟩ := exists_norm_one_bump
    (K := {x}) (V := univ) isCompact_singleton (singleton_nonempty x)
    isOpen_univ (subset_univ _)
  exact ⟨f, hfn, hfx rfl⟩

/-- Evaluation, represented by actual scalar multiplication on the Hilbert
space `ℂ`. The original algebra is not assumed unital. -/
def evaluationRepresentation (x : X) : NonUnitalCStarRepresentation C₀(X, ℂ) ℂ where
  toFun f := f x • (1 : ℂ →L[ℂ] ℂ)
  map_zero' := by simp
  map_add' f g := by exact _root_.add_smul (f x) (g x) (1 : ℂ →L[ℂ] ℂ)
  map_smul' c f := by
    simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, smul_smul, MonoidHom.id_apply]
  map_mul' f g := by
    simp only [ZeroAtInftyContinuousMap.mul_apply, smul_mul_assoc, mul_smul_comm,
      one_mul, smul_smul, mul_comm]
  map_star' f := by
    simp only [ZeroAtInftyContinuousMap.star_apply, star_smul, star_one]

@[simp] theorem evaluationRepresentation_apply (x : X) (f : C₀(X, ℂ)) (z : ℂ) :
    evaluationRepresentation x f z = f x * z := rfl

theorem evaluationRepresentation_isIrreducible (x : X) :
    (evaluationRepresentation x).IsIrreducible := by
  constructor
  · obtain ⟨f, -, hfx⟩ := exists_norm_one_at x
    refine ⟨f, ?_⟩
    intro hzero
    have h := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) hzero
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    simpa only [evaluationRepresentation_apply, hfx, one_mul,
      ContinuousLinearMap.zero_apply] using h
  · intro L _
    by_cases hL : L = ⊥
    · exact Or.inl hL
    · right
      obtain ⟨z, hzL, hz⟩ := L.ne_bot_iff.mp hL
      apply top_unique
      intro w _
      have hmem := L.smul_mem (w / z) hzL
      simpa only [smul_eq_mul, div_mul_cancel₀ _ hz] using hmem

/-- The actual existing maximal-filter subtype, associated to a point. -/
def evaluationFilter (x : X) : NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) :=
  NonUnitalCStarRepresentation.coefficientMaximalBirkhoffJamesFilter
    (evaluationRepresentation x) (evaluationRepresentation_isIrreducible x)
    1 1 (norm_one : ‖(1 : ℂ)‖ = 1) (norm_one : ‖(1 : ℂ)‖ = 1)

@[simp] theorem evaluation_matrixCoefficient_apply (x : X) (f : C₀(X, ℂ)) :
    NonUnitalCStarRepresentation.matrixCoefficient (evaluationRepresentation x) 1 1 f = f x := by
  simp only [NonUnitalCStarRepresentation.matrixCoefficient_apply,
    evaluationRepresentation_apply, mul_one, RCLike.inner_apply, map_one]

@[simp] theorem mem_evaluationFilter (x : X) (f : C₀(X, ℂ)) :
    f ∈ evaluationFilter x ↔ x ∈ normingSet f := by
  change ‖NonUnitalCStarRepresentation.matrixCoefficient
    (evaluationRepresentation x) 1 1 f‖ = ‖f‖ ↔ ‖f x‖ = ‖f‖
  rw [evaluation_matrixCoefficient_apply]

theorem coe_evaluationFilter (x : X) :
    (evaluationFilter x : Set C₀(X, ℂ)) = {f | ‖f x‖ = ‖f‖} := by
  ext f
  exact mem_evaluationFilter x f

theorem birkhoffJamesKernel_evaluationFilter (x : X) :
    NormedSpace.birkhoffJamesKernel ℂ (evaluationFilter x : Set C₀(X, ℂ)) =
      {f | f x = 0} := by
  rw [evaluationFilter,
    NonUnitalCStarRepresentation.birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  ext f
  change NonUnitalCStarRepresentation.matrixCoefficient
    (evaluationRepresentation x) 1 1 f = 0 ↔ f x = 0
  rw [evaluation_matrixCoefficient_apply]

theorem evaluationFilter_injective : Function.Injective (evaluationFilter (X := X)) := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, -, hfn, hfx, hfy, -⟩ := exists_norm_one_separator
    (K := {x}) isCompact_singleton (singleton_nonempty x)
    (by simpa only [mem_singleton_iff] using Ne.symm hne : y ∉ ({x} : Set X))
  have hmem : f ∈ evaluationFilter x := by
    apply (mem_evaluationFilter x f).2
    change ‖f x‖ = ‖f‖
    rw [hfx rfl, Pi.one_apply, norm_one, hfn]
  have hmem' : f ∈ evaluationFilter y := hxy ▸ hmem
  have hbad := (mem_evaluationFilter y f).1 hmem'
  apply (zero_ne_one : (0 : ℝ) ≠ 1)
  simpa only [normingSet, mem_setOf_eq, hfy, norm_zero, hfn] using hbad

/-- The orthogonality order transports norm attainment through an actual
evaluation filter; this is the key bridge for the compact-intersection proof. -/
theorem normingSet_subset_of_orthogonalSet_subset {f g : C₀(X, ℂ)}
    (hfg : NormedSpace.birkhoffJamesOrthogonalSet ℂ f ⊆
      NormedSpace.birkhoffJamesOrthogonalSet ℂ g) : normingSet f ⊆ normingSet g := by
  intro x hxf
  apply (mem_evaluationFilter x g).1
  exact (evaluationFilter x).isFilter.mem_of_subset ℂ hfg
    ((mem_evaluationFilter x f).2 hxf)

theorem nontrivial_czero_of_nonempty [Nonempty X] : Nontrivial C₀(X, ℂ) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f, hfn, -⟩ := exists_norm_one_at x
  exact ⟨⟨f, 0, fun h => by simpa [h] using hfn⟩⟩

/-- Every maximal filter is an evaluation filter. The index type consists of
actual nonzero members of the given maximal filter. -/
theorem evaluationFilter_surjective [Nonempty X] :
    Function.Surjective (evaluationFilter (X := X)) := by
  classical
  letI : Nontrivial C₀(X, ℂ) := nontrivial_czero_of_nonempty
  letI : NormedSpace ℝ C₀(X, ℂ) := NormedSpace.restrictScalars ℝ ℂ C₀(X, ℂ)
  intro U
  let I := {f : C₀(X, ℂ) // f ∈ U ∧ f ≠ 0}
  obtain ⟨f₀, hf₀U, hf₀⟩ := U.isMaximal.exists_ne_zero ℂ
  letI : Nonempty I := ⟨⟨f₀, hf₀U, hf₀⟩⟩
  let N : I → Set X := fun f => normingSet f.val
  have hdir : Directed (· ⊇ ·) N := by
    intro f g
    obtain ⟨z, hzU, hzf, hzg⟩ := U.isFilter.directed ℂ f.property.1 g.property.1
    have hz : z ≠ 0 := by
      intro hz0
      have hself : NormedSpace.BirkhoffJamesOrthogonal ℂ f.val f.val := by
        apply hzf
        rw [hz0, NormedSpace.birkhoffJamesOrthogonalSet_zero]
        trivial
      exact f.property.2 ((NormedSpace.birkhoffJamesOrthogonal_self_iff
        (𝕜 := ℂ) f.val).1 hself)
    exact ⟨⟨z, hzU, hz⟩, normingSet_subset_of_orthogonalSet_subset hzf,
      normingSet_subset_of_orthogonalSet_subset hzg⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    N hdir (fun f => normingSet_nonempty f.val f.property.2)
    (fun f => isCompact_normingSet f.val f.property.2)
    (fun f => isClosed_normingSet f.val)
  have hUsub : (U : Set C₀(X, ℂ)) ⊆ evaluationFilter x := by
    intro f hfU
    apply (mem_evaluationFilter x f).2
    by_cases hf : f = 0
    · simp [hf]
    · exact Set.mem_iInter.mp hx (⟨f, hfU, hf⟩ : I)
  have hUeq : U = evaluationFilter x :=
    (NormedSpace.MaximalBirkhoffJamesFilter.subset_iff_eq).1 hUsub
  exact ⟨x, hUeq.symm⟩

/-- The point/MF bridge is an actual equivalence, not just a coefficient-family
parametrization. -/
def pointMaximalFilterEquiv [Nonempty X] :
    X ≃ NormedSpace.MaximalBirkhoffJamesFilter ℂ C₀(X, ℂ) :=
  Equiv.ofBijective evaluationFilter ⟨evaluationFilter_injective, evaluationFilter_surjective⟩

@[simp] theorem pointMaximalFilterEquiv_apply [Nonempty X] (x : X) :
    pointMaximalFilterEquiv x = evaluationFilter x := rfl

@[simp] theorem pointMaximalFilterEquiv_symm_apply_apply [Nonempty X] (x : X) :
    (pointMaximalFilterEquiv (X := X)).symm (evaluationFilter x) = x :=
  (pointMaximalFilterEquiv (X := X)).symm_apply_apply x

/-- Exact membership transport, valid even before surjectivity is invoked. -/
theorem preimage_meetClosure_evaluationFilter (E : Set X) :
    evaluationFilter ⁻¹'
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ)
        (evaluationFilter '' E) = meetClosure E := by
  ext x
  constructor
  · intro hx f hf
    apply (mem_evaluationFilter x f).1
    apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure ℂ C₀(X, ℂ)).1 hx
    apply mem_iInter.2
    intro V
    apply mem_iInter.2
    rintro ⟨y, hy, rfl⟩
    exact (mem_evaluationFilter y f).2 (hf hy)
  · intro hx
    apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_meetClosure ℂ C₀(X, ℂ)).2
    intro f hf
    apply (mem_evaluationFilter x f).2
    apply hx f
    intro y hy
    exact (mem_evaluationFilter y f).1
      (mem_iInter.mp (mem_iInter.mp hf (evaluationFilter y)) ⟨y, hy, rfl⟩)

/-- The actual raw MF closure agrees with the point closure on every subset,
including the empty subset. -/
theorem image_meetClosure_pointMaximalFilterEquiv [Nonempty X] (E : Set X) :
    pointMaximalFilterEquiv '' meetClosure E =
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ)
        (pointMaximalFilterEquiv '' E) := by
  rw [← preimage_meetClosure_evaluationFilter E]
  exact (pointMaximalFilterEquiv (X := X)).image_preimage _

/-- Compactly supported functions separate a point from an arbitrary closed
set. This gives the ordinary topological closure from the evaluation kernels. -/
theorem zero_test_iff_mem_closure (E : Set X) (x : X) :
    (∀ f : C₀(X, ℂ), (∀ y ∈ E, f y = 0) → f x = 0) ↔ x ∈ closure E := by
  constructor
  · intro hx
    by_contra hxE
    obtain ⟨f, -, -, hfx, hfzero, -⟩ := exists_norm_one_bump
      (K := {x}) (V := (closure E)ᶜ) isCompact_singleton (singleton_nonempty x)
      isClosed_closure.isOpen_compl (by simpa using hxE)
    have hfE : ∀ y ∈ E, f y = 0 := by
      intro y hy
      exact hfzero y (by simpa only [mem_compl_iff, not_not] using subset_closure hy)
    have hbad := hx f hfE
    rw [hfx rfl, Pi.one_apply] at hbad
    exact one_ne_zero hbad
  · intro hx f hf
    have hclosed : IsClosed {y | f y = 0} :=
      isClosed_eq (map_continuous f) continuous_const
    exact closure_minimal (fun y hy => hf y hy) hclosed hx

@[simp] theorem mem_birkhoffJamesKernel_evaluationFilter (x : X) (f : C₀(X, ℂ)) :
    f ∈ NormedSpace.birkhoffJamesKernel ℂ (evaluationFilter x : Set C₀(X, ℂ)) ↔
      f x = 0 := by
  rw [birkhoffJamesKernel_evaluationFilter] <;> rfl

/-- Exact first-closure membership in the actual maximal-filter carrier. -/
theorem preimage_joinClosure_evaluationFilter (E : Set X) :
    evaluationFilter ⁻¹'
      NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ C₀(X, ℂ)
        (evaluationFilter '' E) = closure E := by
  ext x
  letI : Nonempty X := ⟨x⟩
  letI : Nontrivial C₀(X, ℂ) := nontrivial_czero_of_nonempty
  rw [← zero_test_iff_mem_closure]
  change evaluationFilter x ∈
      NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ C₀(X, ℂ)
        (evaluationFilter '' E) ↔ _
  rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset]
  constructor
  · intro hx f hf
    apply (mem_birkhoffJamesKernel_evaluationFilter x f).1
    apply hx
    apply mem_iInter.2
    intro V
    apply mem_iInter.2
    rintro ⟨y, hy, rfl⟩
    exact (mem_birkhoffJamesKernel_evaluationFilter y f).2 (hf y hy)
  · intro hx f hf
    apply (mem_birkhoffJamesKernel_evaluationFilter x f).2
    apply hx f
    intro y hy
    exact (mem_birkhoffJamesKernel_evaluationFilter y f).1
      (mem_iInter.mp (mem_iInter.mp hf (evaluationFilter y)) ⟨y, hy, rfl⟩)

/-- The first raw closure is the ordinary topological closure under the actual
point/MF equivalence. -/
theorem image_closure_pointMaximalFilterEquiv [Nonempty X] (E : Set X) :
    pointMaximalFilterEquiv '' closure E =
      NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ C₀(X, ℂ)
        (pointMaximalFilterEquiv '' E) := by
  rw [← preimage_joinClosure_evaluationFilter E]
  exact (pointMaximalFilterEquiv (X := X)).image_preimage _

/-- The formula for raw second closure is now stated on the whole, actual MF
carrier; the equivalence was proved surjective above. -/
theorem maximalFilter_meetClosure_eq [Nonempty X] [Nontrivial X] (E : Set X) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ)
        (pointMaximalFilterEquiv '' E) =
      pointMaximalFilterEquiv ''
        (if IsCompact (closure E) then closure E else univ) := by
  rw [← image_meetClosure_pointMaximalFilterEquiv, meetClosure_eq]

/-- The raw empty-family exception is retained on the actual MF carrier. -/
theorem maximalFilter_meetClosure_empty_of_subsingleton [Nonempty X] [Subsingleton X] :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ C₀(X, ℂ) ∅ = univ := by
  have h := image_meetClosure_pointMaximalFilterEquiv (∅ : Set X)
  rw [meetClosure_eq_univ_of_subsingleton, image_empty] at h
  simpa only [image_univ, (pointMaximalFilterEquiv (X := X)).surjective.range_eq] using h.symm

end MathlibAnnex.Analysis.CStarAlgebra.CZero
