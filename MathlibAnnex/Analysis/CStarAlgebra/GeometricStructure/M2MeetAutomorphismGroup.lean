/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2PlaneClosure
import MathlibAnnex.GroupTheory.PermutationFiberSemidirect
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The full actual M₂ raw-meet automorphism group

The group acts on the existing maximal-filter carrier. Its base is the actual
real two-plane Grassmannian. Its projective factor is the faithful image of
GL(ℍ,ℝ), with kernel proved to be precisely the nonzero real scalars. All sign
functions occur; no continuity, measurability or finite-support condition is
imposed.

The algebraic section below retains the Bool coordinate of a classical
two-point-fiber trivialization. It proves the abstract semidirect group
classification with the specified inverse-base action. It is not claimed to
be the paper's natural oriented-frame section, nor to be continuous. The
natural geometric section and the analytic classification require separate
proofs.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def meetAutomorphismSubgroup :
    Subgroup (Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))) where
  carrier := {h | ClosureOperator.IsClosureEquiv
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
    (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h}
  one_mem' := ClosureOperator.IsClosureEquiv.refl _
  mul_mem' := fun {_ _} hh hk => ClosureOperator.IsClosureEquiv.trans hk hh
  inv_mem' := fun {_} hh => ClosureOperator.IsClosureEquiv.symm hh

abbrev MeetAutomorphism := meetAutomorphismSubgroup

/-- Conjugation by the actual fiber coordinates identifies precisely the
permutations lying above the actual projective plane group. -/
def meetAutomorphismFiberEquiv : MeetAutomorphism ≃*
    Equiv.fiberBaseSubgroup (F := Bool) quaternionPlaneLinearActionHom.range where
  toFun h :=
    ⟨(filterPlaneBoolEquiv.symm.trans h.val).trans filterPlaneBoolEquiv, by
      obtain ⟨U, hU⟩ := (isClosureEquiv_meetClosure_iff_exists_plane_linearAction h.val).mp h.property
      refine ⟨⟨quaternionPlaneLinearAction U, U, rfl⟩, fun x => ?_⟩
      change filterUnderlyingPlane (h.val (filterPlaneBoolEquiv.symm x)) =
        quaternionPlaneLinearAction U x.1
      rw [hU, filterUnderlyingPlane_filterPlaneBoolEquiv_symm]⟩
  invFun k :=
    ⟨(filterPlaneBoolEquiv.trans k.val).trans filterPlaneBoolEquiv.symm, by
      obtain ⟨g, hg⟩ := k.property
      obtain ⟨U, hU⟩ := g.property
      refine (isClosureEquiv_meetClosure_iff_exists_plane_linearAction _).mpr ?_
      refine ⟨U, fun F => ?_⟩
      change filterUnderlyingPlane (filterPlaneBoolEquiv.symm (k.val (filterPlaneBoolEquiv F))) = _
      rw [filterUnderlyingPlane_filterPlaneBoolEquiv_symm, hg, filterPlaneBoolEquiv_fst]
      exact congrArg (fun e : Equiv.Perm QuaternionTwoPlane => e (filterUnderlyingPlane F)) hU.symm⟩
  left_inv h := by
    apply Subtype.ext
    apply Equiv.ext
    intro F
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv k := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  map_mul' h k := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change filterPlaneBoolEquiv (h.val (k.val (filterPlaneBoolEquiv.symm x))) =
      filterPlaneBoolEquiv (h.val (filterPlaneBoolEquiv.symm
        (filterPlaneBoolEquiv (k.val (filterPlaneBoolEquiv.symm x)))))
    rw [filterPlaneBoolEquiv.symm_apply_apply]

def meetAutomorphismPermutationSemidirectEquiv : MeetAutomorphism ≃*
    (QuaternionTwoPlane → Equiv.Perm Bool) ⋊[Equiv.fiberPrecomposition quaternionPlaneLinearActionHom.range]
      QuaternionPlaneProjectiveGroup :=
  meetAutomorphismFiberEquiv.trans (Equiv.fiberSemidirectEquiv quaternionPlaneLinearActionHom.range).symm

/-- The two permutations of the actual Bool fiber are exactly the integer
units {−1,1}, as groups. -/
def boolPermutationSignEquiv : Equiv.Perm Bool ≃* ℤˣ :=
  MulEquiv.ofBijective Equiv.Perm.sign
    ⟨Equiv.Perm.sign.ker_eq_bot_iff.mp
      (alternatingGroup.eq_bot_of_card_le_two (by simp : Nat.card Bool ≤ 2)),
      Equiv.Perm.sign_surjective Bool⟩

def quaternionPlaneSignFunctionEquiv :
    (QuaternionTwoPlane → Equiv.Perm Bool) ≃* (QuaternionTwoPlane → ℤˣ) :=
  MulEquiv.piCongrRight (fun _ => boolPermutationSignEquiv)

/-- The action is exactly ε(L) ↦ ε(g⁻¹L). -/
def quaternionPlaneSignAction :
    QuaternionPlaneProjectiveGroup →* MulAut (QuaternionTwoPlane → ℤˣ) where
  toFun g :=
    { toFun ε L := ε (g.val.symm L)
      invFun ε L := ε (g.val L)
      left_inv ε := by funext L; simp only [Equiv.symm_apply_apply]
      right_inv ε := by funext L; simp only [Equiv.apply_symm_apply]
      map_mul' ε η := rfl }
  map_one' := by ext ε L; rfl
  map_mul' g k := by ext ε L; rfl

@[simp] theorem quaternionPlaneSignAction_apply
    (g : QuaternionPlaneProjectiveGroup) (ε : QuaternionTwoPlane → ℤˣ) (L : QuaternionTwoPlane) :
    quaternionPlaneSignAction g ε L = ε (g.val.symm L) := rfl

/-- The full group of actual raw-meet automorphisms, with the full direct
product of sign groups and the actual faithful projective linear group. -/
def meetAutomorphismSignSemidirectEquiv : MeetAutomorphism ≃*
    (QuaternionTwoPlane → ℤˣ) ⋊[quaternionPlaneSignAction] QuaternionPlaneProjectiveGroup :=
  meetAutomorphismPermutationSemidirectEquiv.trans
    (SemidirectProduct.congr quaternionPlaneSignFunctionEquiv (MulEquiv.refl _) (by
      intro g
      ext ε L
      rfl))

def meetProjectiveHom : MeetAutomorphism →* QuaternionPlaneProjectiveGroup :=
  SemidirectProduct.rightHom.comp meetAutomorphismSignSemidirectEquiv.toMonoidHom

def meetSignHom : (QuaternionTwoPlane → ℤˣ) →* MeetAutomorphism :=
  meetAutomorphismSignSemidirectEquiv.symm.toMonoidHom.comp SemidirectProduct.inl

/-- A proved algebraic section, using the fixed classical orientation
coordinates. No topological regularity is asserted for this section. -/
def meetProjectiveSection : QuaternionPlaneProjectiveGroup →* MeetAutomorphism :=
  meetAutomorphismSignSemidirectEquiv.symm.toMonoidHom.comp SemidirectProduct.inr

@[simp] theorem meetProjectiveHom_section (g : QuaternionPlaneProjectiveGroup) :
    meetProjectiveHom (meetProjectiveSection g) = g := by
  change (meetAutomorphismSignSemidirectEquiv
    (meetAutomorphismSignSemidirectEquiv.symm (SemidirectProduct.inr g))).right = g
  rw [meetAutomorphismSignSemidirectEquiv.apply_symm_apply]
  rfl

theorem meetProjectiveHom_surjective : Function.Surjective meetProjectiveHom :=
  fun g => ⟨meetProjectiveSection g, meetProjectiveHom_section g⟩

theorem meetSignHom_injective : Function.Injective meetSignHom :=
  meetAutomorphismSignSemidirectEquiv.symm.injective.comp SemidirectProduct.inl_injective

theorem range_meetSignHom_eq_ker_meetProjectiveHom : meetSignHom.range = meetProjectiveHom.ker := by
  ext h
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨ε, rfl⟩
    change (meetAutomorphismSignSemidirectEquiv
      (meetAutomorphismSignSemidirectEquiv.symm (SemidirectProduct.inl ε))).right = 1
    rw [meetAutomorphismSignSemidirectEquiv.apply_symm_apply]
    rfl
  · intro hh
    refine ⟨(meetAutomorphismSignSemidirectEquiv h).left, ?_⟩
    apply meetAutomorphismSignSemidirectEquiv.injective
    change meetAutomorphismSignSemidirectEquiv
      (meetAutomorphismSignSemidirectEquiv.symm (SemidirectProduct.inl _)) = _
    rw [meetAutomorphismSignSemidirectEquiv.apply_symm_apply]
    apply SemidirectProduct.ext
    · rfl
    exact hh.symm

theorem meetProjectiveSection_conjugation
    (g : QuaternionPlaneProjectiveGroup) (ε : QuaternionTwoPlane → ℤˣ) :
    meetSignHom (quaternionPlaneSignAction g ε) =
      meetProjectiveSection g * meetSignHom ε * meetProjectiveSection g⁻¹ := by
  have h := SemidirectProduct.inl_aut (φ := quaternionPlaneSignAction) g ε
  exact congrArg meetAutomorphismSignSemidirectEquiv.symm h |>.trans (by simp only [map_mul]; rfl)

/-- Every actual automorphism is reconstructed, with the projective and
full sign coordinates of this same group equivalence. -/
theorem meetAutomorphism_decomposition (h : MeetAutomorphism) :
    h = meetSignHom (meetAutomorphismSignSemidirectEquiv h).left *
      meetProjectiveSection (meetProjectiveHom h) := by
  apply meetAutomorphismSignSemidirectEquiv.injective
  simp only [map_mul]
  change meetAutomorphismSignSemidirectEquiv h =
    meetAutomorphismSignSemidirectEquiv (meetAutomorphismSignSemidirectEquiv.symm
      (SemidirectProduct.inl (meetAutomorphismSignSemidirectEquiv h).left)) *
    meetAutomorphismSignSemidirectEquiv (meetAutomorphismSignSemidirectEquiv.symm
      (SemidirectProduct.inr (meetAutomorphismSignSemidirectEquiv h).right))
  rw [meetAutomorphismSignSemidirectEquiv.apply_symm_apply,
    meetAutomorphismSignSemidirectEquiv.apply_symm_apply,
    SemidirectProduct.inl_left_mul_inr_right]

theorem meetAutomorphism_decomposition_unique
    (ε η : QuaternionTwoPlane → ℤˣ) (g k : QuaternionPlaneProjectiveGroup) :
    meetSignHom ε * meetProjectiveSection g = meetSignHom η * meetProjectiveSection k ↔
      ε = η ∧ g = k := by
  have he (a : QuaternionTwoPlane → ℤˣ) :
      meetAutomorphismSignSemidirectEquiv (meetSignHom a) = SemidirectProduct.inl a :=
    meetAutomorphismSignSemidirectEquiv.apply_symm_apply _
  have hs (b : QuaternionPlaneProjectiveGroup) :
      meetAutomorphismSignSemidirectEquiv (meetProjectiveSection b) = SemidirectProduct.inr b :=
    meetAutomorphismSignSemidirectEquiv.apply_symm_apply _
  constructor
  · intro h
    have hm := congrArg meetAutomorphismSignSemidirectEquiv h
    rw [map_mul, map_mul, he, he, hs, hs] at hm
    constructor
    · simpa using congrArg SemidirectProduct.left hm
    · simpa using congrArg SemidirectProduct.right hm
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The projected group element acts on the underlying plane of the same
actual maximal filter moved by this automorphism. -/
theorem meetProjectiveHom_underlyingPlane (h : MeetAutomorphism)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterUnderlyingPlane (h.val F) = (meetProjectiveHom h).val (filterUnderlyingPlane F) := by
  let a := meetAutomorphismPermutationSemidirectEquiv h
  have hi := (Equiv.fiberSemidirectEquiv quaternionPlaneLinearActionHom.range).apply_symm_apply
    (meetAutomorphismFiberEquiv h)
  have hx := congrArg (fun k : Equiv.fiberBaseSubgroup (F := Bool) quaternionPlaneLinearActionHom.range =>
    (k.val (filterPlaneBoolEquiv F)).1) hi
  change a.right.val (filterUnderlyingPlane F) =
    filterUnderlyingPlane (h.val (filterPlaneBoolEquiv.symm (filterPlaneBoolEquiv F))) at hx
  rw [filterPlaneBoolEquiv.symm_apply_apply] at hx
  exact hx.symm

theorem mem_meetProjectiveHom_ker_iff_fixes_planes (h : MeetAutomorphism) :
    h ∈ meetProjectiveHom.ker ↔
      ∀ F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
        filterUnderlyingPlane (h.val F) = filterUnderlyingPlane F := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hh F
    rw [meetProjectiveHom_underlyingPlane, hh]
    rfl
  · intro hh
    apply Subtype.ext
    apply Equiv.ext
    intro L
    obtain ⟨F, rfl⟩ := filterUnderlyingPlane_surjective L
    exact (meetProjectiveHom_underlyingPlane h F).symm.trans (hh F)

theorem meetProjectiveHom_inv (h : MeetAutomorphism) :
    meetProjectiveHom h⁻¹ = (meetProjectiveHom h)⁻¹ := map_inv _ _

/-- The sign acts in the actual two-point fiber over the same underlying
plane. There is no finite-support restriction. -/
theorem meetSignHom_coordinate (ε : QuaternionTwoPlane → ℤˣ)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterPlaneBoolEquiv ((meetSignHom ε).val F) =
      (filterUnderlyingPlane F,
        (boolPermutationSignEquiv.symm (ε (filterUnderlyingPlane F))) (filterPlaneBoolEquiv F).2) := by
  change filterPlaneBoolEquiv (filterPlaneBoolEquiv.symm
    (filterUnderlyingPlane F,
      (boolPermutationSignEquiv.symm (ε (filterUnderlyingPlane F))) (filterPlaneBoolEquiv F).2)) = _
  exact filterPlaneBoolEquiv.apply_symm_apply _

/-- This is the precise choice-dependent section formula: keep the Bool
coordinate and use the specified actual projective base map. -/
theorem meetProjectiveSection_coordinate (g : QuaternionPlaneProjectiveGroup)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterPlaneBoolEquiv ((meetProjectiveSection g).val F) =
      (g.val (filterUnderlyingPlane F), (filterPlaneBoolEquiv F).2) := by
  change filterPlaneBoolEquiv (filterPlaneBoolEquiv.symm
    (g.val (filterUnderlyingPlane F),
      (boolPermutationSignEquiv.symm (1 : ℤˣ)) (filterPlaneBoolEquiv F).2)) = _
  rw [map_one]
  exact filterPlaneBoolEquiv.apply_symm_apply _

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
