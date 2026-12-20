/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorComposition
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitaryGroup
import Mathlib.Algebra.Group.Prod

/-!
# The actual projective-unitary product inside the local action group

The two existing projective-unitary quotients act faithfully on the two
actual ray coordinates. Their image is exactly the actions of unitary pairs
with no ruling swap, and this is a normal subgroup of the actual local
operator action group. Its unitary-pair kernel consists precisely of the two
independent scalar circles. Conjugation by the actual ruling swap exchanges
the two PU factors. No semidirect-product splitting is assumed or packaged
as unproved data.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra

open Projectivization

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem rayAction_linear_nonswap (U V : H ≃ₗᵢ[ℂ] H) :
    (LocalOperatorImplementation.linear U V false).rayAction =
      (ofLinearIsometryEquiv U).prodCongr (ofLinearIsometryEquiv V) := by
  apply Equiv.ext
  rintro ⟨p, q⟩
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy => rfl

/-- The two PU classes act on the two coordinates of the same actual local
operator action group. Membership is proved by quotient induction. -/
def projectiveUnitaryPairActionHom :
    (ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H) →* LocalOperatorActionGroup H where
  toFun g := ⟨(projectiveUnitaryAction H g.1).prodCongr (projectiveUnitaryAction H g.2), by
    rcases g with ⟨p, q⟩
    induction p using QuotientGroup.induction_on with
    | H U =>
      induction q using QuotientGroup.induction_on with
      | H V =>
        exact ⟨.linear U V false, rayAction_linear_nonswap H U V⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨p, q⟩
    change (projectiveUnitaryAction H 1 p, projectiveUnitaryAction H 1 q) = (p, q)
    simp only [map_one] <;> rfl
  map_mul' g k := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨p, q⟩
    change (projectiveUnitaryAction H (g.1 * k.1) p,
      projectiveUnitaryAction H (g.2 * k.2) q) =
        (projectiveUnitaryAction H g.1 (projectiveUnitaryAction H k.1 p),
          projectiveUnitaryAction H g.2 (projectiveUnitaryAction H k.2 q))
    rw [map_mul, map_mul] <;> rfl

@[simp] theorem projectiveUnitaryPairActionHom_apply
    (g : ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H)
    (p : ℙ ℂ H × ℙ ℂ H) :
    (projectiveUnitaryPairActionHom H g).val p =
      (projectiveUnitaryAction H g.1 p.1, projectiveUnitaryAction H g.2 p.2) := rfl

@[simp] theorem projectiveUnitaryPairActionHom_unitaryClass (U V : H ≃ₗᵢ[ℂ] H) :
    projectiveUnitaryPairActionHom H (unitaryClass H U, unitaryClass H V) =
      LocalOperatorImplementation.actionElement H (.linear U V false) := by
  apply Subtype.ext
  exact (rayAction_linear_nonswap H U V).symm

/-- Faithfulness uses a ray when H is nonzero; the zero-space case is
handled internally by subsingletonness, with no public Nontrivial premise. -/
theorem projectiveUnitaryPairActionHom_injective :
    Function.Injective (projectiveUnitaryPairActionHom H) := by
  classical
  rcases subsingleton_or_nontrivial H with hH | hH
  · letI : Subsingleton H := hH
    letI : Subsingleton (H ≃ₗᵢ[ℂ] H) :=
      ⟨fun U V => LinearIsometryEquiv.ext (fun x => Subsingleton.elim _ _)⟩
    letI : Subsingleton (ProjectiveUnitaryGroup H) :=
      (QuotientGroup.mk'_surjective (unitaryActionHom H).ker).subsingleton
    exact fun _ _ _ => Subsingleton.elim _ _
  · letI : Nontrivial H := hH
    let p₀ : ℙ ℂ H := Classical.choice inferInstance
    intro g k h
    apply Prod.ext
    · apply projectiveUnitaryAction_injective H
      apply Equiv.ext
      intro p
      exact congrArg Prod.fst
        (congrArg (fun f : LocalOperatorActionGroup H => f.val (p, p₀)) h)
    · apply projectiveUnitaryAction_injective H
      apply Equiv.ext
      intro p
      exact congrArg Prod.snd
        (congrArg (fun f : LocalOperatorActionGroup H => f.val (p₀, p)) h)

/-- The actual subgroup of unitary-pair actions with the two rulings fixed. -/
def unitaryNonswapActionSubgroup : Subgroup (LocalOperatorActionGroup H) :=
  (projectiveUnitaryPairActionHom H).range

theorem mem_unitaryNonswapActionSubgroup_iff (g : LocalOperatorActionGroup H) :
    g ∈ unitaryNonswapActionSubgroup H ↔
      ∃ U V : H ≃ₗᵢ[ℂ] H,
        g.val = (LocalOperatorImplementation.linear U V false).rayAction := by
  constructor
  · rintro ⟨⟨p, q⟩, hpq⟩
    obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (unitaryActionHom H).ker p
    obtain ⟨V, rfl⟩ := QuotientGroup.mk'_surjective (unitaryActionHom H).ker q
    refine ⟨U, V, ?_⟩
    change projectiveUnitaryPairActionHom H (unitaryClass H U, unitaryClass H V) = g at hpq
    rw [projectiveUnitaryPairActionHom_unitaryClass] at hpq
    exact congrArg Subtype.val hpq.symm
  · rintro ⟨U, V, h⟩
    refine ⟨(unitaryClass H U, unitaryClass H V), ?_⟩
    rw [projectiveUnitaryPairActionHom_unitaryClass]
    exact Subtype.ext h.symm

/-- A group isomorphism onto the actual unitary, nonswapped subgroup. -/
def projectiveUnitaryPairActionEquiv :
    (ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H) ≃*
      unitaryNonswapActionSubgroup H where
  toEquiv := Equiv.ofBijective (projectiveUnitaryPairActionHom H).rangeRestrict
    ⟨fun _ _ h => projectiveUnitaryPairActionHom_injective H (congrArg Subtype.val h),
      (projectiveUnitaryPairActionHom H).rangeRestrict_surjective⟩
  map_mul' := (projectiveUnitaryPairActionHom H).rangeRestrict.map_mul

@[simp] theorem projectiveUnitaryPairActionEquiv_apply
    (g : ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H) :
    (projectiveUnitaryPairActionEquiv H g).val = projectiveUnitaryPairActionHom H g := rfl

/-- The unitary-pair map before quotienting by its independent two phases. -/
def unitaryPairActionHom : (H ≃ₗᵢ[ℂ] H) × (H ≃ₗᵢ[ℂ] H) →* LocalOperatorActionGroup H :=
  (projectiveUnitaryPairActionHom H).comp ((unitaryClass H).prodMap (unitaryClass H))

theorem unitaryPairActionHom_eq_iff_exists_norm_one_smul
    (U₁ V₁ U₂ V₂ : H ≃ₗᵢ[ℂ] H) (hdim : 1 < Module.rank ℂ H) :
    unitaryPairActionHom H (U₁, V₁) = unitaryPairActionHom H (U₂, V₂) ↔
      (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, U₁ x = c • U₂ x) ∧
      (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, V₁ x = c • V₂ x) := by
  change projectiveUnitaryPairActionHom H (unitaryClass H U₁, unitaryClass H V₁) =
    projectiveUnitaryPairActionHom H (unitaryClass H U₂, unitaryClass H V₂) ↔ _
  rw [(projectiveUnitaryPairActionHom_injective H).eq_iff, Prod.mk.injEq,
    unitaryClass_eq_iff_exists_norm_one_smul U₁ U₂ hdim,
    unitaryClass_eq_iff_exists_norm_one_smul V₁ V₂ hdim]

/-- Exactly two independent scalar circles form the unitary-pair kernel. -/
theorem mem_unitaryPairActionHom_ker_iff
    (U V : H ≃ₗᵢ[ℂ] H) (hdim : 1 < Module.rank ℂ H) :
    (U, V) ∈ (unitaryPairActionHom H).ker ↔
      (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, U x = c • x) ∧
      (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, V x = c • x) := by
  rw [MonoidHom.mem_ker, ← map_one (unitaryPairActionHom H)]
  exact unitaryPairActionHom_eq_iff_exists_norm_one_smul H U V 1 1 hdim

private theorem exists_linear_nonswap_conjugate
    (d : LocalOperatorImplementation H H) (U V : H ≃ₗᵢ[ℂ] H) :
    ∃ W Z : H ≃ₗᵢ[ℂ] H,
      (d.symm.trans (.linear U V false)).trans d = .linear W Z false := by
  cases d with
  | linear W Z s =>
    cases s <;> exact ⟨_, _, rfl⟩
  | conjugate W Z s =>
    cases s <;> exact ⟨_, _, rfl⟩

/-- The actual PU×PU subgroup is normal in the local operator-action group.
This local normality is distinct from the global constant-parity subgroup,
whose cosets were counted without any normality assumption. -/
instance unitaryNonswapActionSubgroup_normal : (unitaryNonswapActionSubgroup H).Normal where
  conj_mem f hf g := by
    obtain ⟨U, V, hf⟩ := (mem_unitaryNonswapActionSubgroup_iff H f).1 hf
    obtain ⟨d, hd⟩ := g.property
    obtain ⟨W, Z, heq⟩ := exists_linear_nonswap_conjugate H d U V
    apply (mem_unitaryNonswapActionSubgroup_iff H (g * f * g⁻¹)).2
    refine ⟨W, Z, ?_⟩
    rw [← heq, LocalOperatorImplementation.rayAction_trans,
      LocalOperatorImplementation.rayAction_trans, LocalOperatorImplementation.rayAction_symm,
      hd, ← hf] <;> rfl

/-- The actual ruling swap, in the same local action group. -/
def localRulingSwap : LocalOperatorActionGroup H :=
  LocalOperatorImplementation.actionElement H
    (.linear (LinearIsometryEquiv.refl ℂ H) (LinearIsometryEquiv.refl ℂ H) true)

@[simp] theorem localRulingSwap_apply (p : ℙ ℂ H × ℙ ℂ H) :
    (localRulingSwap H).val p = (p.2, p.1) := by
  rcases p with ⟨p, q⟩
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy => rfl

@[simp] theorem localRulingSwap_inv : (localRulingSwap H)⁻¹ = localRulingSwap H := by
  have hsq : localRulingSwap H * localRulingSwap H = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨p, q⟩
    change (localRulingSwap H).val ((localRulingSwap H).val (p, q)) = (p, q)
    simp only [localRulingSwap_apply]
  calc
    (localRulingSwap H)⁻¹ = (localRulingSwap H)⁻¹ *
        (localRulingSwap H * localRulingSwap H) := by rw [hsq, mul_one]
    _ = localRulingSwap H := by rw [inv_mul_cancel_left]

/-- The ruling involution acts on the two actual PU factors by interchange. -/
theorem localRulingSwap_conjugate_projectiveUnitaryPairAction
    (p q : ProjectiveUnitaryGroup H) :
    localRulingSwap H * projectiveUnitaryPairActionHom H (p, q) * (localRulingSwap H)⁻¹ =
      projectiveUnitaryPairActionHom H (q, p) := by
  rw [localRulingSwap_inv]
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨r, s⟩
  change (localRulingSwap H).val ((projectiveUnitaryPairActionHom H (p, q)).val
    ((localRulingSwap H).val (r, s))) =
      (projectiveUnitaryPairActionHom H (q, p)).val (r, s)
  simp only [localRulingSwap_apply, projectiveUnitaryPairActionHom_apply]

end MathlibAnnex.Analysis.CStarAlgebra
