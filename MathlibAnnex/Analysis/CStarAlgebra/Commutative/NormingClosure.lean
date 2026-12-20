/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Norming incidence for actual complex functions vanishing at infinity

The carrier here is the actual `C₀(X, ℂ)`, with its supremum norm.  The point
closure is defined by the literal intersection of the evaluation norming sets.
The theorem identifying all maximal Birkhoff--James filters with evaluation
points is a separate bridge; it is not a premise hidden in these definitions.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

open Set Filter
open scoped Topology ZeroAtInfty

namespace MathlibAnnex.Analysis.CStarAlgebra.CZero

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Points at which an actual function attains its supremum norm. -/
def normingSet (f : C₀(X, ℂ)) : Set X := {x | ‖f x‖ = ‖f‖}

/-- The actual functions which attain their norm at every point of `E`. -/
def commonNormers (E : Set X) : Set C₀(X, ℂ) := {f | E ⊆ normingSet f}

/-- The raw second closure of the evaluation norming family. -/
def meetClosure (E : Set X) : Set X :=
  {x | ∀ f : C₀(X, ℂ), E ⊆ normingSet f → x ∈ normingSet f}

theorem norm_apply_le (f : C₀(X, ℂ)) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

theorem norm_le_iff (f : C₀(X, ℂ)) {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ x, ‖f x‖ ≤ r :=
  BoundedContinuousFunction.norm_le hr

@[simp] theorem normingSet_zero : normingSet (0 : C₀(X, ℂ)) = univ := by
  ext x
  simp [normingSet]

theorem isClosed_normingSet (f : C₀(X, ℂ)) : IsClosed (normingSet f) :=
  isClosed_eq (map_continuous f).norm continuous_const

theorem subset_meetClosure (E : Set X) : E ⊆ meetClosure E := by
  intro x hx f hf
  exact hf hx

theorem meetClosure_mono : Monotone (meetClosure (X := X)) := by
  intro E F hEF x hx f hf
  exact hx f (hEF.trans hf)

theorem closure_subset_meetClosure (E : Set X) : closure E ⊆ meetClosure E := by
  intro x hx f hf
  exact closure_minimal hf (isClosed_normingSet f) hx

theorem meetClosure_idem (E : Set X) : meetClosure (meetClosure E) = meetClosure E := by
  apply Subset.antisymm
  · intro x hx f hf
    exact hx f (fun y hy => hy f hf)
  · exact subset_meetClosure _

@[simp] theorem meetClosure_univ : meetClosure (univ : Set X) = univ :=
  Set.eq_univ_of_univ_subset (subset_meetClosure _)

/-- A positive norm level lies in a compact set supplied by vanishing at infinity. -/
theorem isCompact_normingSet (f : C₀(X, ℂ)) (hf : f ≠ 0) :
    IsCompact (normingSet f) := by
  have hpos : 0 < ‖f‖ / 2 := half_pos (norm_pos_iff.mpr hf)
  obtain ⟨K, hK, houtside⟩ := mem_cocompact.mp
    ((zero_at_infty f).eventually (Metric.ball_mem_nhds (0 : ℂ) hpos))
  apply hK.of_isClosed_subset (isClosed_normingSet f)
  intro x hx
  by_contra hxK
  have hsmall := houtside hxK
  have heq : ‖f x‖ = ‖f‖ := hx
  have : ‖f x‖ < ‖f‖ / 2 := by
    simpa only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right] using! hsmall
  rw [heq] at this
  linarith [norm_nonneg f]

/-- Every nonzero function vanishing at infinity attains its norm. No
compactness, metrizability, or countability of the domain is used. -/
theorem normingSet_nonempty (f : C₀(X, ℂ)) (hf : f ≠ 0) :
    (normingSet f).Nonempty := by
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hex : ∃ x, ‖f‖ / 2 < ‖f x‖ := by
    by_contra! h
    have hle := (norm_le_iff f (div_nonneg (norm_nonneg f) (by norm_num))).2 h
    linarith
  obtain ⟨x, hx⟩ := hex
  obtain ⟨K, hK, houtside⟩ := mem_cocompact.mp
    ((zero_at_infty f).eventually (Metric.ball_mem_nhds (0 : ℂ) (half_pos hpos)))
  have hxK : x ∈ K := by
    by_contra hxK
    have hsmall : ‖f x‖ < ‖f‖ / 2 := by
      simpa only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right] using! houtside hxK
    exact (lt_asymm hx hsmall)
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩
    (map_continuous f).norm.continuousOn
  refine ⟨y, le_antisymm (norm_apply_le f y) ?_⟩
  apply (norm_le_iff f (norm_nonneg _)).2
  intro z
  by_cases hzK : z ∈ K
  · exact hmax hzK
  · have hsmall : ‖f z‖ < ‖f‖ / 2 := by
      simpa only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right] using! houtside hzK
    exact hsmall.le.trans (hx.le.trans (hmax hxK))

theorem commonNormers_eq_singleton_zero_of_not_isCompact_closure
    (E : Set X) (hE : ¬ IsCompact (closure E)) :
    commonNormers E = {0} := by
  ext f
  constructor
  · intro hf
    change f = 0
    by_contra hf0
    exact hE ((isCompact_normingSet f hf0).of_isClosed_subset isClosed_closure
      (closure_minimal hf (isClosed_normingSet f)))
  · rintro rfl
    simp [commonNormers]

theorem meetClosure_eq_univ_of_not_isCompact_closure
    (E : Set X) (hE : ¬ IsCompact (closure E)) : meetClosure E = univ := by
  apply Set.eq_univ_of_forall
  intro x f hf
  have hf0 : f = 0 := by
    have : f ∈ commonNormers E := hf
    simpa only [commonNormers_eq_singleton_zero_of_not_isCompact_closure E hE,
      mem_singleton_iff] using this
  simp [hf0, normingSet]

variable [T2Space X] [LocallyCompactSpace X]

/-- A complex compactly supported bump in an arbitrary prescribed open set. -/
theorem exists_norm_one_bump {K V : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ f : C₀(X, ℂ), HasCompactSupport (f : X → ℂ) ∧ ‖f‖ = 1 ∧
      EqOn f 1 K ∧ (∀ x, x ∉ V → f x = 0) ∧ ∀ x, ‖f x‖ ≤ 1 := by
  obtain ⟨g, hgK, hgc, hgs, hg01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let f : C₀(X, ℂ) :=
    { toContinuousMap :=
        ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
      zero_at_infty' := by
        have hg0 := HasCompactSupport.is_zero_at_infty hgc
        simpa only [Function.comp_def, Complex.ofReal_zero] using!
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hg0 }
  have hfc : HasCompactSupport (f : X → ℂ) := by
    apply HasCompactSupport.of_support_subset_isCompact hgc
    intro x hx
    apply subset_tsupport g
    change (g x : ℂ) ≠ 0 at hx
    simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using hx
  have hfK : EqOn f 1 K := by
    intro x hx
    change (g x : ℂ) = 1
    rw [hgK hx] <;> rfl
  have hfzero : ∀ t, t ∉ V → f t = 0 := by
    intro t ht
    have htgs : t ∉ tsupport g := by
      intro h
      exact ht (hgs h)
    change (g t : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport htgs, Complex.ofReal_zero]
  have hbound : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    change ‖(g x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
    exact (hg01 x).2
  have hfn : ‖f‖ = 1 := by
    apply le_antisymm ((norm_le_iff f zero_le_one).2 hbound)
    obtain ⟨x, hx⟩ := hne
    have := norm_apply_le f x
    simpa only [hfK hx, Pi.one_apply, norm_one] using this
  exact ⟨f, hfc, hfn, hfK, hfzero, hbound⟩

/-- Compactly supported Urysohn separator, as an actual complex `C₀` element.
The nonempty compact set supplies a point where the norm is exactly one. -/
theorem exists_norm_one_separator {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) {t : X} (ht : t ∉ K) :
    ∃ f : C₀(X, ℂ), HasCompactSupport (f : X → ℂ) ∧ ‖f‖ = 1 ∧
      EqOn f 1 K ∧ f t = 0 ∧ ∀ x, ‖f x‖ ≤ 1 := by
  obtain ⟨f, hfc, hfn, hfK, hfzero, hbound⟩ := exists_norm_one_bump hK hne
    (isClosed_singleton (x := t)).isOpen_compl
    (by intro x hx hxt; exact ht (hxt ▸ hx))
  exact ⟨f, hfc, hfn, hfK, hfzero t (by simp), hbound⟩

/-- Empty compact sets are separated using a second point. -/
theorem exists_norm_one_separator_of_nontrivial [Nontrivial X]
    {K : Set X} (hK : IsCompact K) {t : X} (ht : t ∉ K) :
    ∃ f : C₀(X, ℂ), ‖f‖ = 1 ∧ EqOn f 1 K ∧ f t = 0 := by
  obtain ⟨s, hst⟩ := exists_ne t
  obtain ⟨f, -, hfn, hfK, hft, -⟩ := exists_norm_one_separator
    (hK.union isCompact_singleton) (by exact ⟨s, Or.inr rfl⟩)
    (by simpa [Set.mem_union, ht, hst.symm] : t ∉ K ∪ {s})
  exact ⟨f, hfn, hfK.mono (subset_union_left), hft⟩

theorem meetClosure_eq_closure_of_isCompact [Nontrivial X]
    (E : Set X) (hE : IsCompact (closure E)) : meetClosure E = closure E := by
  apply Subset.antisymm _ (closure_subset_meetClosure E)
  intro t ht
  by_contra htE
  obtain ⟨f, hfn, hfE, hft⟩ := exists_norm_one_separator_of_nontrivial hE htE
  have hfnE : E ⊆ normingSet f := by
    intro x hx
    change ‖f x‖ = ‖f‖
    rw [hfE (subset_closure hx), Pi.one_apply, norm_one, hfn]
  have hbad := ht f hfnE
  apply (zero_ne_one : (0 : ℝ) ≠ 1)
  simpa only [normingSet, mem_setOf_eq, hft, norm_zero, hfn] using hbad

/-- The exact compact/noncompact formula; no compactness of `X` is assumed. -/
theorem meetClosure_eq [Nontrivial X] (E : Set X) :
    meetClosure E = if IsCompact (closure E) then closure E else univ := by
  split_ifs with h
  · exact meetClosure_eq_closure_of_isCompact E h
  · exact meetClosure_eq_univ_of_not_isCompact_closure E h

theorem meetClosure_eq_self_iff [Nontrivial X] (E : Set X) :
    meetClosure E = E ↔ IsCompact E ∨ E = univ := by
  constructor
  · intro h
    by_cases hE : IsCompact (closure E)
    · left
      rw [meetClosure_eq_closure_of_isCompact E hE] at h
      exact h ▸ hE
    · right
      exact h.symm.trans (meetClosure_eq_univ_of_not_isCompact_closure E hE)
  · rintro (hE | rfl)
    · rw [meetClosure_eq_closure_of_isCompact E (by rw [hE.isClosed.closure_eq]; exact hE),
        hE.isClosed.closure_eq]
    · exact meetClosure_univ

theorem meetClosure_eq_closure_of_compactSpace [Nontrivial X] [CompactSpace X]
    (E : Set X) : meetClosure E = closure E :=
  meetClosure_eq_closure_of_isCompact E isClosed_closure.isCompact

/-- In the one-point case every function has the same value everywhere, so the
raw closure sends even the empty set to the whole space. -/
theorem meetClosure_eq_univ_of_subsingleton [Subsingleton X] (E : Set X) :
    meetClosure E = univ := by
  apply Set.eq_univ_of_forall
  intro x f _
  change ‖f x‖ = ‖f‖
  apply le_antisymm (norm_apply_le f x)
  apply (norm_le_iff f (norm_nonneg _)).2
  intro y
  rw [Subsingleton.elim y x]

@[simp] theorem meetClosure_empty [Nontrivial X] :
    meetClosure (∅ : Set X) = ∅ := by
  rw [meetClosure_eq_closure_of_isCompact ∅ (by simpa using isCompact_empty),
    closure_empty]

end MathlibAnnex.Analysis.CStarAlgebra.CZero
