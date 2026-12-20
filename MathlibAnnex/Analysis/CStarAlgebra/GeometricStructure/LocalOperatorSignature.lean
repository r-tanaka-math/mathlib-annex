/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalProjectiveUnitaryProduct

/-!
# The two intrinsic local signature bits

The unitary/antiunitary bit and the ruling-swap bit descend separately to
the actual local action group. Their common kernel is the actual PU×PU
image, and the previously used BJ parity is their xor.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v w

namespace MathlibAnnex.Analysis.CStarAlgebra

/-- One two-element multiplicative group, with its literal Boolean coding. -/
def localSignatureBit : Bool ≃ Multiplicative (ZMod 2) where
  toFun b := Multiplicative.ofAdd (if b then 1 else 0)
  invFun z := decide (Multiplicative.toAdd z ≠ 0)
  left_inv b := by cases b <;> norm_num
  right_inv z := by
    let a : ZMod 2 := Multiplicative.toAdd z
    have hcases (x : ZMod 2) : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have ha := hcases a
    change Multiplicative.ofAdd (if decide (a ≠ 0) then (1 : ZMod 2) else 0) =
      Multiplicative.ofAdd a
    rcases ha with ha | ha <;> simp [ha]

@[simp] theorem localSignatureBit_false : localSignatureBit false = 1 := rfl

@[simp] theorem localSignatureBit_true :
    localSignatureBit true = Multiplicative.ofAdd (1 : ZMod 2) := rfl

theorem localSignatureBit_xor (b c : Bool) :
    localSignatureBit (Bool.xor b c) = localSignatureBit b * localSignatureBit c := by
  change Multiplicative.ofAdd (if Bool.xor b c then (1 : ZMod 2) else 0) =
    Multiplicative.ofAdd ((if b then (1 : ZMod 2) else 0) + (if c then 1 else 0))
  cases b <;> cases c <;> decide

@[simp] theorem localSignatureBit_eq_one (b : Bool) :
    localSignatureBit b = 1 ↔ b = false := by
  rw [← localSignatureBit_false, localSignatureBit.injective.eq_iff]

@[simp] theorem localSignatureBit_symm_one : localSignatureBit.symm 1 = false := by
  apply localSignatureBit.injective
  simp only [Equiv.apply_symm_apply, localSignatureBit_false]

theorem localSignatureBit_symm_mul (b c : Multiplicative (ZMod 2)) :
    localSignatureBit.symm (b * c) =
      Bool.xor (localSignatureBit.symm b) (localSignatureBit.symm c) := by
  apply localSignatureBit.injective
  simp only [Equiv.apply_symm_apply, localSignatureBit_xor]

abbrev LocalOperatorSignature := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

namespace LocalOperatorImplementation

variable {H : Type u} {K : Type v} {L : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

def signature (d : LocalOperatorImplementation H K) : LocalOperatorSignature :=
  (localSignatureBit d.typeBit, localSignatureBit d.swapBit)

theorem signature_eq_of_rayAction_eq (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (d e : LocalOperatorImplementation H K) (h : d.rayAction = e.rayAction) :
    d.signature = e.signature := by
  rw [signature, signature, typeBit_eq_of_rayAction_eq frame hframe d e h,
    swapBit_eq_of_rayAction_eq frame hframe d e h]

@[simp] theorem signature_refl : (refl H).signature = 1 := rfl

theorem typeBit_trans (d : LocalOperatorImplementation H K)
    (e : LocalOperatorImplementation K L) :
    (d.trans e).typeBit = Bool.xor d.typeBit e.typeBit := by
  cases d with
  | linear U V s =>
    cases e with
    | linear W Z t => cases s <;> cases t <;> rfl
    | conjugate W Z t => cases s <;> cases t <;> rfl
  | conjugate U V s =>
    cases e with
    | linear W Z t => cases s <;> cases t <;> rfl
    | conjugate W Z t => cases s <;> cases t <;> rfl

theorem swapBit_trans (d : LocalOperatorImplementation H K)
    (e : LocalOperatorImplementation K L) :
    (d.trans e).swapBit = Bool.xor d.swapBit e.swapBit := by
  cases d with
  | linear U V s =>
    cases e with
    | linear W Z t => cases s <;> cases t <;> rfl
    | conjugate W Z t => cases s <;> cases t <;> rfl
  | conjugate U V s =>
    cases e with
    | linear W Z t => cases s <;> cases t <;> rfl
    | conjugate W Z t => cases s <;> cases t <;> rfl

theorem signature_trans (d : LocalOperatorImplementation H K)
    (e : LocalOperatorImplementation K L) :
    (d.trans e).signature = d.signature * e.signature := by
  simp only [signature, typeBit_trans, swapBit_trans, localSignatureBit_xor] <;> rfl

@[simp] theorem signature_eq_one (d : LocalOperatorImplementation H K) :
    d.signature = 1 ↔ d.typeBit = false ∧ d.swapBit = false := by
  change (localSignatureBit d.typeBit, localSignatureBit d.swapBit) =
    ((1 : Multiplicative (ZMod 2)), 1) ↔ _
  rw [Prod.mk.injEq, localSignatureBit_eq_one, localSignatureBit_eq_one]

end LocalOperatorImplementation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The choice only selects an already proved actual realization. Intrinsic
type/ruling rigidity removes all ambiguity in its two signature bits. -/
def localOperatorActionSignature (g : LocalOperatorActionGroup H) : LocalOperatorSignature :=
  (Classical.choose g.property).signature

theorem localOperatorActionSignature_eq (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (g : LocalOperatorActionGroup H) (d : LocalOperatorImplementation H H)
    (hd : d.rayAction = g.val) : localOperatorActionSignature g = d.signature :=
  LocalOperatorImplementation.signature_eq_of_rayAction_eq frame hframe
    (Classical.choose g.property) d ((Classical.choose_spec g.property).trans hd.symm)

/-- The complete two-bit quotient of the same actual local action group. -/
def localOperatorActionSignatureHom (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame) :
    LocalOperatorActionGroup H →* LocalOperatorSignature where
  toFun := localOperatorActionSignature
  map_one' :=
    (localOperatorActionSignature_eq frame hframe 1 (LocalOperatorImplementation.refl H)
      LocalOperatorImplementation.rayAction_refl).trans
      LocalOperatorImplementation.signature_refl
  map_mul' g k := by
    obtain ⟨d, hd⟩ := g.property
    obtain ⟨e, he⟩ := k.property
    have hc : (e.trans d).rayAction = (g * k).val := by
      rw [LocalOperatorImplementation.rayAction_trans, he, hd] <;> rfl
    rw [localOperatorActionSignature_eq frame hframe (g * k) (e.trans d) hc,
      LocalOperatorImplementation.signature_trans,
      localOperatorActionSignature_eq frame hframe g d hd,
      localOperatorActionSignature_eq frame hframe k e he, mul_comm]

@[simp] theorem localOperatorActionSignatureHom_actionElement
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (d : LocalOperatorImplementation H H) :
    localOperatorActionSignatureHom frame hframe
      (LocalOperatorImplementation.actionElement H d) = d.signature :=
  localOperatorActionSignature_eq frame hframe _ d rfl

theorem mem_unitaryNonswapActionSubgroup_iff_signature_bits
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (g : LocalOperatorActionGroup H) (d : LocalOperatorImplementation H H)
    (hd : d.rayAction = g.val) :
    g ∈ unitaryNonswapActionSubgroup H ↔ d.typeBit = false ∧ d.swapBit = false := by
  constructor
  · intro hg
    obtain ⟨U, V, huv⟩ := (mem_unitaryNonswapActionSubgroup_iff H g).1 hg
    exact ⟨LocalOperatorImplementation.typeBit_eq_of_rayAction_eq frame hframe
      d (.linear U V false) (hd.trans huv),
      LocalOperatorImplementation.swapBit_eq_of_rayAction_eq frame hframe
        d (.linear U V false) (hd.trans huv)⟩
  · rintro ⟨ht, hs⟩
    cases d with
    | linear U V b =>
      cases b
      · exact (mem_unitaryNonswapActionSubgroup_iff H g).2 ⟨U, V, hd.symm⟩
      · cases hs
    | conjugate U V b => cases ht

/-- Exactly the actual PU×PU image is the common kernel of the two bits. -/
theorem ker_localOperatorActionSignatureHom
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame) :
    (localOperatorActionSignatureHom frame hframe).ker = unitaryNonswapActionSubgroup H := by
  ext g
  obtain ⟨d, hd⟩ := g.property
  rw [MonoidHom.mem_ker]
  change localOperatorActionSignature g = 1 ↔ _
  rw [localOperatorActionSignature_eq frame hframe g d hd,
    LocalOperatorImplementation.signature_eq_one,
    mem_unitaryNonswapActionSubgroup_iff_signature_bits frame hframe g d hd]

/-- The already intrinsic BJ parity is the product of the two signature
coordinates, equivalently the xor of type and ruling orientation. -/
theorem localOperatorActionParityHom_eq_signature_product
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (g : LocalOperatorActionGroup H) :
    localOperatorActionParityHom frame hframe g =
      (localOperatorActionSignatureHom frame hframe g).1 *
        (localOperatorActionSignatureHom frame hframe g).2 := by
  obtain ⟨d, hd⟩ := g.property
  change localSignatureBit (localOperatorActionParity frame hframe g) =
    (localOperatorActionSignature g).1 * (localOperatorActionSignature g).2
  rw [localOperatorActionParity_eq frame hframe g d hd,
    localOperatorActionSignature_eq frame hframe g d hd, LocalOperatorImplementation.parity]
  exact localSignatureBit_xor d.typeBit d.swapBit

end MathlibAnnex.Analysis.CStarAlgebra
