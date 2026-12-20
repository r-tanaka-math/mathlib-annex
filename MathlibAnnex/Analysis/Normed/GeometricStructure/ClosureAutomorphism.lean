/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterLifting
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The actual group of simultaneous maximal-filter closure automorphisms

These subgroups are formed inside the permutation group of the existing
maximal-filter carrier.  Multiplication is composition and inversion is the
actual inverse. The subgroup of BJ-liftable automorphisms quantifies over all
bijective liftings, without any regularity assumptions on them.
-/

set_option autoImplicit false
noncomputable section

universe u v

namespace NormedSpace.MaximalBirkhoffJamesFilter

variable (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- The two raw closure operators are preserved on all subsets. -/
def closureAutomorphismSubgroup :
    Subgroup (Equiv.Perm (MaximalBirkhoffJamesFilter ℂ A)) where
  carrier := {e | PreservesClosures e}
  one_mem' := PreservesClosures.refl
  mul_mem' := fun {_ _} he hf => PreservesClosures.trans hf he
  inv_mem' := fun {_} he => PreservesClosures.symm he

/-- An actual simultaneous closure automorphism, with its inherited group law. -/
abbrev ClosureAutomorphism := closureAutomorphismSubgroup A

@[simp] theorem mem_closureAutomorphismSubgroup
    (e : Equiv.Perm (MaximalBirkhoffJamesFilter ℂ A)) :
    e ∈ closureAutomorphismSubgroup A ↔ PreservesClosures e := Iff.rfl

/-- The actual subgroup admitting arbitrary complex BJ liftings. -/
def birkhoffJamesLiftableSubgroup : Subgroup (ClosureAutomorphism A) where
  carrier := {e | ∃ T : A ≃ A, IsBirkhoffJamesLifting e.val T}
  one_mem' := ⟨Equiv.refl A, IsBirkhoffJamesLifting.refl⟩
  mul_mem' := by
    intro e f he hf
    obtain ⟨S, hS⟩ := he
    obtain ⟨T, hT⟩ := hf
    exact ⟨T.trans S, hT.trans hS⟩
  inv_mem' := by
    rintro e ⟨T, hT⟩
    exact ⟨T.symm, hT.symm⟩

@[simp] theorem mem_birkhoffJamesLiftableSubgroup (e : ClosureAutomorphism A) :
    e ∈ birkhoffJamesLiftableSubgroup A ↔
      ∃ T : A ≃ A, IsBirkhoffJamesLifting e.val T := Iff.rfl

variable {A} {B : Type v} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Conjugation by a simultaneous closure equivalence is a group isomorphism
of the actual automorphism groups. -/
def closureAutomorphismCongr
    (e : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (he : PreservesClosures e) : ClosureAutomorphism A ≃* ClosureAutomorphism B where
  toFun f := ⟨e.symm.trans (f.val.trans e), he.symm.trans (PreservesClosures.trans f.property he)⟩
  invFun g := ⟨e.trans (g.val.trans e.symm), he.trans (PreservesClosures.trans g.property he.symm)⟩
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro U
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro U
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro U
    change e (f.val (g.val (e.symm U))) =
      e (f.val (e.symm (e (g.val (e.symm U)))))
    rw [e.symm_apply_apply]

@[simp] theorem closureAutomorphismCongr_apply
    (e : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (he : PreservesClosures e) (f : ClosureAutomorphism A)
    (U : MaximalBirkhoffJamesFilter ℂ B) :
    (closureAutomorphismCongr e he f).val U = e (f.val (e.symm U)) := rfl

@[simp] theorem closureAutomorphismCongr_symm_apply
    (e : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (he : PreservesClosures e) (g : ClosureAutomorphism B)
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    ((closureAutomorphismCongr e he).symm g).val U = e.symm (g.val (e U)) := rfl

/-- A specified BJ lifting carries the liftable subgroup onto the liftable
subgroup. This uses the same lifting and its inverse in both implications. -/
theorem mem_birkhoffJamesLiftableSubgroup_congr_iff
    (e : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (he : PreservesClosures e) (T : A ≃ B) (hT : IsBirkhoffJamesLifting e T)
    (f : ClosureAutomorphism A) :
    closureAutomorphismCongr e he f ∈ birkhoffJamesLiftableSubgroup B ↔
      f ∈ birkhoffJamesLiftableSubgroup A := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨T.trans (S.trans T.symm), ?_⟩
    have ht := hT.trans (hS.trans hT.symm)
    have hc : e.trans ((closureAutomorphismCongr e he f).val.trans e.symm) = f.val := by
      apply Equiv.ext
      intro U
      simp only [Equiv.trans_apply, closureAutomorphismCongr_apply,
        Equiv.symm_apply_apply]
    rwa [hc] at ht
  · rintro ⟨S, hS⟩
    exact ⟨T.symm.trans (S.trans T), hT.symm.trans (hS.trans hT)⟩

end NormedSpace.MaximalBirkhoffJamesFilter
