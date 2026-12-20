/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.LinearAlgebra.Projectivization.Collinear
import MathlibAnnex.LinearAlgebra.Projectivization.FiniteSpanDimension

/-!
# Actual pair spans generate all projective spans

The pair-span hypothesis is applied only to the actual two-generator span.
The inductive definition of projective span then gives every set, including
the empty set. The inverse is the inverse of the same point equivalence.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v w

namespace Projectivization.Subspace

variable {K : Type u} [DivisionRing K]
variable {V : Type v} [AddCommGroup V] [Module K V]

theorem span_eq_projectivization_span_rep (s : Set (ℙ K V)) :
    span s = (Submodule.span K (Projectivization.rep '' s)).projectivization := by
  apply le_antisymm
  · apply span_le_subspace_iff.mpr
    intro p hp
    rw [← p.mk_rep]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · apply submodule.le_iff_le.mp
    rw [submodule.apply_symm_apply]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    change p.rep ∈ submodule (span s)
    rw [mem_submodule_iff _ p.rep_nonzero, Projectivization.mk_rep]
    exact subset_span s hp

theorem mem_span_singleton_iff (p r : ℙ K V) : r ∈ span ({p} : Set (ℙ K V)) ↔ r = p := by
  rw [span_eq_projectivization_span_rep, Set.image_singleton]
  have hm := Submodule.mk_mem_projectivization_iff
    (Submodule.span K ({p.rep} : Set V)) r.rep_nonzero
  rw [Projectivization.mk_rep] at hm
  rw [hm, Submodule.mem_span_singleton]
  simpa only [Projectivization.mk_rep] using
    (Projectivization.mk_eq_mk_iff' K r.rep p.rep r.rep_nonzero p.rep_nonzero).symm

/-- Two distinct projective points span an actual two-dimensional submodule,
without a finite-dimensional assumption on the ambient vector space. -/
theorem finrank_submodule_span_pair (p q : ℙ K V) (hpq : p ≠ q) :
    Module.finrank K (submodule (span ({p, q} : Set (ℙ K V)))) = 2 := by
  have hli : LinearIndependent K ![p.rep, q.rep] :=
    (Projectivization.independent_mk_iff_LinearIndependent p.rep_nonzero q.rep_nonzero).mp
      (by simpa only [Projectivization.mk_rep, Projectivization.independent_pair_iff_ne] using hpq)
  rw [span_eq_projectivization_span_rep, submodule.apply_symm_apply,
    Set.image_insert_eq, Set.image_singleton, ← Matrix.range_cons_cons_empty p.rep q.rep ![]]
  simpa only [Fintype.card_fin] using finrank_span_eq_card hli

variable {W : Type w} [AddCommGroup W] [Module K W]

theorem span_image_of_pair_span
    (e : (ℙ K V) ≃ (ℙ K W))
    (he : ∀ p q r : ℙ K V,
      e r ∈ span ({e p, e q} : Set (ℙ K W)) ↔ r ∈ span ({p, q} : Set (ℙ K V)))
    (s : Set (ℙ K V)) (r : ℙ K V) (hr : r ∈ span s) :
    e r ∈ span (e '' s) := by
  induction hr using span_induction with
  | of_mem p hp => exact subset_span _ ⟨p, hp, rfl⟩
  | add v w hv hw hvw hvs hws ihv ihw =>
    have hsum : Projectivization.mk K (v + w) hvw ∈
        span ({Projectivization.mk K v hv, Projectivization.mk K w hw} : Set (ℙ K V)) :=
      (span _).mem_add v w hv hw hvw
        (subset_span _ (by simp)) (subset_span _ (by simp))
    have heSum := (he _ _ _).mpr hsum
    apply (span_le_subspace_iff.mpr (show
      ({e (Projectivization.mk K v hv), e (Projectivization.mk K w hw)} : Set (ℙ K W)) ⊆
        span (e '' s) from ?_)) heSum
    rintro p (rfl | hp)
    · exact ihv
    · have hp' : p = e (Projectivization.mk K w hw) := Set.mem_singleton_iff.mp hp
      simpa only [hp'] using! ihw

/-- Pair-span preservation gives whole-span preservation for every set.
There is no nonempty, independent, finite, or generic-position restriction. -/
theorem span_image_iff_of_pair_span
    (e : (ℙ K V) ≃ (ℙ K W))
    (he : ∀ p q r : ℙ K V,
      e r ∈ span ({e p, e q} : Set (ℙ K W)) ↔ r ∈ span ({p, q} : Set (ℙ K V)))
    (s : Set (ℙ K V)) (r : ℙ K V) :
    e r ∈ span (e '' s) ↔ r ∈ span s := by
  have hei : ∀ p q r : ℙ K W,
      e.symm r ∈ span ({e.symm p, e.symm q} : Set (ℙ K V)) ↔
        r ∈ span ({p, q} : Set (ℙ K W)) := by
    intro p q r
    simpa only [Equiv.apply_symm_apply] using (he (e.symm p) (e.symm q) (e.symm r)).symm
  constructor
  · intro hr
    have h := span_image_of_pair_span e.symm hei (e '' s) (e r) hr
    simpa only [Equiv.symm_apply_apply, Equiv.symm_image_image] using h
  · exact span_image_of_pair_span e he s r

end Projectivization.Subspace
