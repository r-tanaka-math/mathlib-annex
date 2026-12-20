/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorRealization
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Composition of actual local coefficient actions

Composition is defined using the same unitary or antiunitary pairs. Their ray
actions form an actual permutation subgroup, rather than a structure with an
unproved closure field. The xor parity descends to this group once a literal
orthonormal pair is present. Scalar components are kept outside that parity API.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v w

namespace MathlibAnnex.Analysis.CStarAlgebra.LocalOperatorImplementation

variable {H : Type u} {K : Type v} {L : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

def refl (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    LocalOperatorImplementation H H :=
  .linear (LinearIsometryEquiv.refl ℂ H) (LinearIsometryEquiv.refl ℂ H) false

/-- First apply `d`, then `e`. A swap in e exchanges which of d's two
isometries enters each composition. -/
def trans (d : LocalOperatorImplementation H K) (e : LocalOperatorImplementation K L) :
    LocalOperatorImplementation H L :=
  match d, e with
  | .linear U V s, .linear W Z t =>
      if t then .linear (V.trans W) (U.trans Z) (!s)
      else .linear (U.trans W) (V.trans Z) s
  | .linear U V s, .conjugate W Z t =>
      if t then .conjugate (V.trans W) (U.trans Z) (!s)
      else .conjugate (U.trans W) (V.trans Z) s
  | .conjugate U V s, .linear W Z t =>
      if t then .conjugate (V.trans W) (U.trans Z) (!s)
      else .conjugate (U.trans W) (V.trans Z) s
  | .conjugate U V s, .conjugate W Z t =>
      if t then .linear (V.trans W) (U.trans Z) (!s)
      else .linear (U.trans W) (V.trans Z) s

@[simp] theorem rayAction_refl : (refl H).rayAction = Equiv.refl (ℙ ℂ H × ℙ ℂ H) := by
  apply Equiv.ext
  rintro ⟨p, q⟩
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy => rfl

@[simp] theorem parity_refl : (refl H).parity = false := rfl

/-- Composition acts literally on the whole projective product. -/
theorem rayAction_trans (d : LocalOperatorImplementation H K)
    (e : LocalOperatorImplementation K L) :
    (d.trans e).rayAction = d.rayAction.trans e.rayAction := by
  cases d with
  | linear U V s =>
    cases e with
    | linear W Z t =>
      cases s <;> cases t <;> apply Equiv.ext <;> rintro ⟨p, q⟩ <;>
        induction p using Projectivization.ind <;> induction q using Projectivization.ind <;> rfl
    | conjugate W Z t =>
      cases s <;> cases t <;> apply Equiv.ext <;> rintro ⟨p, q⟩ <;>
        induction p using Projectivization.ind <;> induction q using Projectivization.ind <;> rfl
  | conjugate U V s =>
    cases e with
    | linear W Z t =>
      cases s <;> cases t <;> apply Equiv.ext <;> rintro ⟨p, q⟩ <;>
        induction p using Projectivization.ind <;> induction q using Projectivization.ind <;> rfl
    | conjugate W Z t =>
      cases s <;> cases t <;> apply Equiv.ext <;> rintro ⟨p, q⟩ <;>
        induction p using Projectivization.ind <;> induction q using Projectivization.ind <;> rfl

theorem parity_trans (d : LocalOperatorImplementation H K)
    (e : LocalOperatorImplementation K L) :
    (d.trans e).parity = Bool.xor d.parity e.parity := by
  cases d with
  | linear U V s =>
    cases e with
    | linear W Z t => cases s <;> cases t <;> rfl
    | conjugate W Z t => cases s <;> cases t <;> rfl
  | conjugate U V s =>
    cases e with
    | linear W Z t => cases s <;> cases t <;> rfl
    | conjugate W Z t => cases s <;> cases t <;> rfl

end MathlibAnnex.Analysis.CStarAlgebra.LocalOperatorImplementation

namespace MathlibAnnex.Analysis.CStarAlgebra

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The subgroup consisting of actual same-type local operator ray actions. -/
def localOperatorActionSubgroup : Subgroup (Equiv.Perm (ℙ ℂ H × ℙ ℂ H)) where
  carrier := {e | ∃ d : LocalOperatorImplementation H H, d.rayAction = e}
  one_mem' := ⟨LocalOperatorImplementation.refl H, LocalOperatorImplementation.rayAction_refl⟩
  mul_mem' := by
    rintro e f ⟨d, hd⟩ ⟨c, hc⟩
    refine ⟨c.trans d, ?_⟩
    rw [LocalOperatorImplementation.rayAction_trans, hc, hd]
    rfl
  inv_mem' := by
    rintro e ⟨d, hd⟩
    refine ⟨d.symm, ?_⟩
    rw [LocalOperatorImplementation.rayAction_symm, hd]
    rfl

abbrev LocalOperatorActionGroup := localOperatorActionSubgroup H

def LocalOperatorImplementation.actionElement (d : LocalOperatorImplementation H H) :
    LocalOperatorActionGroup H := ⟨d.rayAction, d, rfl⟩

variable {H}

def localOperatorActionParity (frame : Fin 2 → H) (_hframe : Orthonormal ℂ frame)
    (g : LocalOperatorActionGroup H) : Bool :=
  (Classical.choose g.property).parity

/-- An actual orthonormal pair removes realization ambiguity. -/
theorem localOperatorActionParity_eq (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (g : LocalOperatorActionGroup H) (d : LocalOperatorImplementation H H)
    (hd : d.rayAction = g.val) : localOperatorActionParity frame hframe g = d.parity :=
  LocalOperatorImplementation.parity_eq_of_rayAction_eq frame hframe
    (Classical.choose g.property) d ((Classical.choose_spec g.property).trans hd.symm)

theorem localOperatorActionParity_one (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame) :
    localOperatorActionParity frame hframe (1 : LocalOperatorActionGroup H) = false :=
  localOperatorActionParity_eq frame hframe 1 (LocalOperatorImplementation.refl H)
    LocalOperatorImplementation.rayAction_refl

theorem localOperatorActionParity_mul (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (g k : LocalOperatorActionGroup H) :
    localOperatorActionParity frame hframe (g * k) =
      Bool.xor (localOperatorActionParity frame hframe g)
        (localOperatorActionParity frame hframe k) := by
  let d := Classical.choose g.property
  let e := Classical.choose k.property
  have hd : d.rayAction = g.val := Classical.choose_spec g.property
  have he : e.rayAction = k.val := Classical.choose_spec k.property
  have hcomp : (e.trans d).rayAction = (g * k).val := by
    rw [LocalOperatorImplementation.rayAction_trans, he, hd]
    rfl
  rw [localOperatorActionParity_eq frame hframe (g * k) (e.trans d) hcomp,
    LocalOperatorImplementation.parity_trans,
    localOperatorActionParity_eq frame hframe g d hd,
    localOperatorActionParity_eq frame hframe k e he,
    Bool.xor_comm]

/-- The intrinsic local parity as an actual group homomorphism to C₂. -/
def localOperatorActionParityHom (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame) :
    LocalOperatorActionGroup H →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (if localOperatorActionParity frame hframe g then 1 else 0)
  map_one' := by simp [localOperatorActionParity_one frame hframe]
  map_mul' g k := by
    change Multiplicative.ofAdd
      (if localOperatorActionParity frame hframe (g * k) then (1 : ZMod 2) else 0) =
      Multiplicative.ofAdd
        ((if localOperatorActionParity frame hframe g then (1 : ZMod 2) else 0) +
          (if localOperatorActionParity frame hframe k then (1 : ZMod 2) else 0))
    rw [localOperatorActionParity_mul frame hframe]
    cases localOperatorActionParity frame hframe g <;>
      cases localOperatorActionParity frame hframe k <;> decide

theorem localOperatorActionParityHom_surjective
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame) :
    Function.Surjective (localOperatorActionParityHom frame hframe) := by
  intro b
  let z : ZMod 2 := Multiplicative.toAdd b
  have hz : z = 0 ∨ z = 1 := by
    suffices ∀ t : ZMod 2, t = 0 ∨ t = 1 from this z
    intro t
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hz with hz | hz
  · refine ⟨1, ?_⟩
    rw [map_one]
    change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd z
    rw [hz]
  · let d : LocalOperatorImplementation H H :=
      .linear (LinearIsometryEquiv.refl ℂ H) (LinearIsometryEquiv.refl ℂ H) true
    have hd : localOperatorActionParity frame hframe
        (LocalOperatorImplementation.actionElement H d) = true :=
      localOperatorActionParity_eq frame hframe
        (LocalOperatorImplementation.actionElement H d) d rfl
    refine ⟨LocalOperatorImplementation.actionElement H d, ?_⟩
    change Multiplicative.ofAdd
      (if localOperatorActionParity frame hframe
          (LocalOperatorImplementation.actionElement H d) then (1 : ZMod 2) else 0) =
      Multiplicative.ofAdd z
    rw [hd, hz]
    rfl

/-- The even local actions are an actual index-two kernel. This local result
does not yet identify the finite global constant-parity subgroup index. -/
theorem index_ker_localOperatorActionParityHom
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame) :
    (localOperatorActionParityHom frame hframe).ker.index = 2 := by
  rw [Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective (localOperatorActionParityHom frame hframe)
      (localOperatorActionParityHom_surjective frame hframe), Subgroup.card_top]
  simp [Nat.card_eq_fintype_card]

end MathlibAnnex.Analysis.CStarAlgebra
