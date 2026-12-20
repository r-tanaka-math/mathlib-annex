/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteClosureAutomorphism
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# The finite index of the actual BJ-liftable subgroup

The subgroup is considered inside the actual group of simultaneous closure
automorphisms. Target-indexed parity, modulo the constant functions, labels
its left cosets. Block permutations act on the parity coordinates, so this
is a coset equivalence; no normality or quotient-group assertion is made.

Every parity function is realized by actual local ruling swaps. Normalizing
at one noncommutative block gives precisely `2^(k-1)` cosets. When there are
no noncommutative blocks the subgroup is the whole group and its index is one.
The final theorem transports this count through the same finite C*-model.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe i j u

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

section ParityUniqueness

variable {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
  (m : ι → ℕ) (n : κ → ℕ) [∀ a, NeZero (m a)] [∀ b, NeZero (n b)]

/-- The canonical parity agrees with any actual local realization of the
same map on the same source block. The target block is recovered from that
action, rather than supplied as an equality of chosen coordinate data. -/
theorem productComponentParity_eq_of_action
    (h : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m) ≃
      MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n))
    (hh : PreservesClosures h) (a : ι) (ha : 2 ≤ m a) (b : κ)
    (d : LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n b)))
    (hd : ∀ p : RayPair (m a),
      h (productCoefficientFilter m ⟨a, p⟩) =
        productCoefficientFilter n ⟨b, d.rayAction p⟩) :
    productComponentParity m n h hh ⟨a, ha⟩ = d.parity := by
  have hab : productBlockEquiv m n h hh.1 a = b := by
    have heq := (productLocalData_action m n h hh a (productBlockAnchor m a)).symm.trans
      (hd (productBlockAnchor m a))
    exact congrArg Sigma.fst (productCoefficientFilter_injective n heq)
  subst b
  have hact : (productLocalData m n h hh a).rayAction = d.rayAction := by
    apply Equiv.ext
    intro p
    have hi := productCoefficientFilter_injective n
      ((productLocalData_action m n h hh a p).symm.trans (hd p))
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hi
  let frame : Fin 2 → Hilbert (m a) :=
    (EuclideanSpace.basisFun (Fin (m a)) ℂ) ∘ Fin.castLE ha
  have hframe : Orthonormal ℂ frame :=
    (EuclideanSpace.basisFun (Fin (m a)) ℂ).orthonormal.comp
      (Fin.castLE ha) (Fin.castLE_injective ha)
  exact LocalOperatorImplementation.parity_eq_of_rayAction_eq frame hframe
    (productLocalData m n h hh a) d hact

end ParityUniqueness

variable {ι : Type i} [Fintype ι] [Nonempty ι]
  (n : ι → ℕ) [∀ a, NeZero (n a)]

/-- Exactly the noncommutative blocks; scalar components are omitted. -/
abbrev NoncommutativeBlock := {a : ι // 2 ≤ n a}

/-- The actual block permutation restricts to the noncommutative blocks. -/
def noncommutativeBlockEquiv (g : ClosureAutomorphism (ProductAlgebra n)) :
    NoncommutativeBlock n ≃ NoncommutativeBlock n where
  toFun a := ⟨productBlockEquiv n n g.val g.property.1 a.val, by
    rw [← productBlockEquiv_preserves_size n n g.val g.property a.val]
    exact a.property⟩
  invFun b := ⟨(productBlockEquiv n n g.val g.property.1).symm b.val, by
    rw [productBlockEquiv_preserves_size n n g.val g.property,
      Equiv.apply_symm_apply]
    exact b.property⟩
  left_inv a := Subtype.ext ((productBlockEquiv n n g.val g.property.1).symm_apply_apply a.val)
  right_inv b := Subtype.ext ((productBlockEquiv n n g.val g.property.1).apply_symm_apply b.val)

/-- Intrinsic parity indexed by the actual target component. -/
def productTargetParity (g : ClosureAutomorphism (ProductAlgebra n))
    (b : NoncommutativeBlock n) : Bool :=
  productComponentParity n n g.val g.property ((noncommutativeBlockEquiv n g).symm b)

@[simp] theorem productTargetParity_block (g : ClosureAutomorphism (ProductAlgebra n))
    (a : NoncommutativeBlock n) :
    productTargetParity n g (noncommutativeBlockEquiv n g a) =
      productComponentParity n n g.val g.property a := by
  simp only [productTargetParity, Equiv.symm_apply_apply]

/-- Extend a parity vector to scalar blocks by zero. Scalar parity is only
an implementation choice and is never part of the invariant. -/
def parityBlockValue (v : NoncommutativeBlock n → Bool) (a : ι) : Bool :=
  if ha : 2 ≤ n a then v ⟨a, ha⟩ else false

@[simp] theorem parityBlockValue_noncommutative (v : NoncommutativeBlock n → Bool)
    (a : NoncommutativeBlock n) : parityBlockValue n v a.val = v a := by
  simp only [parityBlockValue, dif_pos a.property]

/-- The identity unitary pair with the prescribed actual ruling swap. -/
def parityToggleData (v : NoncommutativeBlock n → Bool) (a : ι) :
    LocalOperatorImplementation (Hilbert (n a)) (Hilbert (n a)) :=
  .linear (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
    (parityBlockValue n v a)

@[simp] theorem parityToggleData_parity (v : NoncommutativeBlock n → Bool) (a : ι) :
    (parityToggleData n v a).parity = parityBlockValue n v a := by
  simp [parityToggleData, LocalOperatorImplementation.parity,
    LocalOperatorImplementation.typeBit, LocalOperatorImplementation.swapBit]

theorem parityToggleData_rayAction (v : NoncommutativeBlock n → Bool) (a : ι)
    (p : RayPair (n a)) :
    (parityToggleData n v a).rayAction p =
      if parityBlockValue n v a then (p.2, p.1) else p := by
  rcases p with ⟨p, q⟩
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy =>
      cases hv : parityBlockValue n v a <;> simp only [parityToggleData, hv] <;> rfl

/-- Every parity vector is realized on the whole actual maximal-filter
carrier by the proved product action supplier. -/
def parityToggle (v : NoncommutativeBlock n → Bool) :
    ClosureAutomorphism (ProductAlgebra n) :=
  ⟨productFilterAction n n (Equiv.refl ι) (parityToggleData n v),
    productFilterAction_preservesClosures n n (Equiv.refl ι) (parityToggleData n v)⟩

@[simp] theorem parityToggle_apply (v : NoncommutativeBlock n → Bool) (a : ι)
    (p : RayPair (n a)) :
    (parityToggle n v).val (productCoefficientFilter n ⟨a, p⟩) =
      productCoefficientFilter n ⟨a, (parityToggleData n v a).rayAction p⟩ :=
  productFilterAction_apply n n (Equiv.refl ι) (parityToggleData n v) a p

@[simp] theorem parityToggle_inv (v : NoncommutativeBlock n → Bool) :
    (parityToggle n v)⁻¹ = parityToggle n v := by
  have hsq : parityToggle n v * parityToggle n v = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro U
    obtain ⟨⟨a, p⟩, rfl⟩ := (productCoordinateEquiv n).surjective U
    change (parityToggle n v).val
      ((parityToggle n v).val (productCoefficientFilter n ⟨a, p⟩)) =
        productCoefficientFilter n ⟨a, p⟩
    rw [parityToggle_apply, parityToggle_apply]
    cases hv : parityBlockValue n v a <;> simp [parityToggleData_rayAction, hv]
  calc
    (parityToggle n v)⁻¹ = (parityToggle n v)⁻¹ *
        (parityToggle n v * parityToggle n v) := by rw [hsq, mul_one]
    _ = parityToggle n v := by rw [inv_mul_cancel_left]

/-- The source parity of an actual toggle is its prescribed vector. -/
@[simp] theorem productComponentParity_parityToggle (v : NoncommutativeBlock n → Bool)
    (a : NoncommutativeBlock n) :
    productComponentParity n n (parityToggle n v).val (parityToggle n v).property a = v a := by
  rw [productComponentParity_eq_of_action n n (parityToggle n v).val
    (parityToggle n v).property a.val a.property a.val (parityToggleData n v a.val)
    (parityToggle_apply n v a.val), parityToggleData_parity,
    parityBlockValue_noncommutative]

/-- Postcomposition with actual swaps adds the parity at the target block.
This is the relevant crossed-cocycle law; it does not assert that the global
parity function is a group homomorphism with trivial permutation action. -/
theorem productComponentParity_parityToggle_mul
    (v : NoncommutativeBlock n → Bool) (g : ClosureAutomorphism (ProductAlgebra n))
    (a : NoncommutativeBlock n) :
    productComponentParity n n (parityToggle n v * g).val
        (parityToggle n v * g).property a =
      Bool.xor (productComponentParity n n g.val g.property a)
        (v (noncommutativeBlockEquiv n g a)) := by
  let b := productBlockEquiv n n g.val g.property.1 a.val
  let d := (productLocalData n n g.val g.property a.val).trans (parityToggleData n v b)
  have hd : ∀ p : RayPair (n a.val),
      (parityToggle n v * g).val (productCoefficientFilter n ⟨a.val, p⟩) =
        productCoefficientFilter n ⟨b, d.rayAction p⟩ := by
    intro p
    change (parityToggle n v).val (g.val (productCoefficientFilter n ⟨a.val, p⟩)) = _
    rw [productLocalData_action, parityToggle_apply]
    rw [show d = (productLocalData n n g.val g.property a.val).trans
      (parityToggleData n v b) from rfl, LocalOperatorImplementation.rayAction_trans] <;> rfl
  rw [productComponentParity_eq_of_action n n (parityToggle n v * g).val
    (parityToggle n v * g).property a.val a.property b d hd]
  dsimp only [d]
  rw [LocalOperatorImplementation.parity_trans, parityToggleData_parity]
  have hb := parityBlockValue_noncommutative n v (noncommutativeBlockEquiv n g a)
  exact congrArg (Bool.xor (productLocalData n n g.val g.property a.val).parity) hb

/-- Comparing two explicit toggles requires no choices of block coordinates. -/
theorem productComponentParity_parityToggle_mul_parityToggle
    (v w : NoncommutativeBlock n → Bool) (a : NoncommutativeBlock n) :
    productComponentParity n n (parityToggle n v * parityToggle n w).val
        (parityToggle n v * parityToggle n w).property a = Bool.xor (w a) (v a) := by
  let d := (parityToggleData n w a.val).trans (parityToggleData n v a.val)
  have hd : ∀ p : RayPair (n a.val),
      (parityToggle n v * parityToggle n w).val (productCoefficientFilter n ⟨a.val, p⟩) =
        productCoefficientFilter n ⟨a.val, d.rayAction p⟩ := by
    intro p
    change (parityToggle n v).val
      ((parityToggle n w).val (productCoefficientFilter n ⟨a.val, p⟩)) = _
    rw [parityToggle_apply, parityToggle_apply]
    rw [show d = (parityToggleData n w a.val).trans (parityToggleData n v a.val) from rfl,
      LocalOperatorImplementation.rayAction_trans] <;> rfl
  rw [productComponentParity_eq_of_action n n
    (parityToggle n v * parityToggle n w).val (parityToggle n v * parityToggle n w).property
    a.val a.property a.val d hd]
  dsimp only [d]
  rw [LocalOperatorImplementation.parity_trans, parityToggleData_parity,
    parityToggleData_parity, parityBlockValue_noncommutative,
    parityBlockValue_noncommutative]

/-- A representative of parity modulo the constant vector: its value is
fixed to false at the selected noncommutative block. -/
def anchoredParity (a₀ : NoncommutativeBlock n)
    (v : {a : NoncommutativeBlock n // a ≠ a₀} → Bool) : NoncommutativeBlock n → Bool := by
  classical
  exact fun a => if ha : a = a₀ then false else v ⟨a, ha⟩

@[simp] theorem anchoredParity_anchor (a₀ : NoncommutativeBlock n)
    (v : {a : NoncommutativeBlock n // a ≠ a₀} → Bool) :
    anchoredParity n a₀ v a₀ = false := by simp [anchoredParity]

@[simp] theorem anchoredParity_other (a₀ : NoncommutativeBlock n)
    (v : {a : NoncommutativeBlock n // a ≠ a₀} → Bool)
    (a : {a : NoncommutativeBlock n // a ≠ a₀}) :
    anchoredParity n a₀ v a.val = v a := by simp [anchoredParity, a.property]

/-- Normalize the target parity of the same prescribed automorphism. -/
def normalizedTargetParity (a₀ : NoncommutativeBlock n)
    (g : ClosureAutomorphism (ProductAlgebra n))
    (a : {a : NoncommutativeBlock n // a ≠ a₀}) : Bool :=
  Bool.xor (productTargetParity n g a.val) (productTargetParity n g a₀)

theorem anchoredParity_normalizedTargetParity (a₀ : NoncommutativeBlock n)
    (g : ClosureAutomorphism (ProductAlgebra n)) (a : NoncommutativeBlock n) :
    anchoredParity n a₀ (normalizedTargetParity n a₀ g) a =
      Bool.xor (productTargetParity n g a) (productTargetParity n g a₀) := by
  classical
  by_cases ha : a = a₀
  · subst a
    simp
  · simp [anchoredParity, ha, normalizedTargetParity]

/-- Postcomposing with the normalized target swaps leaves a constant parity,
so the actual resulting map belongs to the BJ-liftable subgroup. -/
theorem normalizedParityToggle_mul_mem_birkhoffJamesLiftableSubgroup
    (a₀ : NoncommutativeBlock n) (g : ClosureAutomorphism (ProductAlgebra n)) :
    parityToggle n (anchoredParity n a₀ (normalizedTargetParity n a₀ g)) * g ∈
      birkhoffJamesLiftableSubgroup (ProductAlgebra n) := by
  apply (exists_birkhoffJamesLifting_iff_productComponentParity_constant n n
    (parityToggle n (anchoredParity n a₀ (normalizedTargetParity n a₀ g)) * g).val
    (parityToggle n (anchoredParity n a₀ (normalizedTargetParity n a₀ g)) * g).property).2
  have hc : ∀ a : NoncommutativeBlock n,
      productComponentParity n n
          (parityToggle n (anchoredParity n a₀ (normalizedTargetParity n a₀ g)) * g).val
          (parityToggle n (anchoredParity n a₀ (normalizedTargetParity n a₀ g)) * g).property a =
        productTargetParity n g a₀ := by
    intro a
    rw [productComponentParity_parityToggle_mul, anchoredParity_normalizedTargetParity,
      productTargetParity_block]
    cases productComponentParity n n g.val g.property a <;>
      cases productTargetParity n g a₀ <;> rfl
  exact fun a b => (hc a).trans (hc b).symm

/-- Two normalized swap representatives lie in the same left coset exactly
when their remaining parity coordinates agree. -/
theorem anchoredParityToggle_inv_mul_mem_iff (a₀ : NoncommutativeBlock n)
    (v w : {a : NoncommutativeBlock n // a ≠ a₀} → Bool) :
    (parityToggle n (anchoredParity n a₀ v))⁻¹ *
        parityToggle n (anchoredParity n a₀ w) ∈
        birkhoffJamesLiftableSubgroup (ProductAlgebra n) ↔ v = w := by
  rw [parityToggle_inv]
  constructor
  · intro hmem
    have hp := (exists_birkhoffJamesLifting_iff_productComponentParity_constant n n
      (parityToggle n (anchoredParity n a₀ v) *
        parityToggle n (anchoredParity n a₀ w)).val
      (parityToggle n (anchoredParity n a₀ v) *
        parityToggle n (anchoredParity n a₀ w)).property).1 hmem
    funext a
    have ha := hp a.val a₀
    rw [productComponentParity_parityToggle_mul_parityToggle,
      productComponentParity_parityToggle_mul_parityToggle,
      anchoredParity_other, anchoredParity_other, anchoredParity_anchor,
      anchoredParity_anchor] at ha
    cases hv : v a <;> cases hw : w a <;> simp_all
  · rintro rfl
    let t := parityToggle n (anchoredParity n a₀ v)
    have hsq : t * t = 1 := by
      calc
        t * t = t⁻¹ * t := congrArg (fun s => s * t)
          (parityToggle_inv n (anchoredParity n a₀ v)).symm
        _ = 1 := inv_mul_cancel t
    change t * t ∈ birkhoffJamesLiftableSubgroup (ProductAlgebra n)
    rw [hsq]
    exact (birkhoffJamesLiftableSubgroup (ProductAlgebra n)).one_mem

/-- The explicit left-coset map from normalized parity vectors. -/
def parityCosetMap (a₀ : NoncommutativeBlock n)
    (v : {a : NoncommutativeBlock n // a ≠ a₀} → Bool) :
    ClosureAutomorphism (ProductAlgebra n) ⧸ birkhoffJamesLiftableSubgroup (ProductAlgebra n) :=
  Quotient.mk'' (parityToggle n (anchoredParity n a₀ v))

theorem parityCosetMap_injective (a₀ : NoncommutativeBlock n) :
    Function.Injective (parityCosetMap n a₀) := by
  intro v w hvw
  exact (anchoredParityToggle_inv_mul_mem_iff n a₀ v w).1 (QuotientGroup.eq.1 hvw)

theorem parityCosetMap_surjective (a₀ : NoncommutativeBlock n) :
    Function.Surjective (parityCosetMap n a₀) := by
  refine Quotient.ind' ?_
  intro g
  refine ⟨normalizedTargetParity n a₀ g, ?_⟩
  apply QuotientGroup.eq.2
  rw [parityToggle_inv]
  exact normalizedParityToggle_mul_mem_birkhoffJamesLiftableSubgroup n a₀ g

/-- Actual left cosets, not a quotient group, have the normalized parity
coordinates. The representative realizes them by actual ruling swaps. -/
def parityCosetEquiv (a₀ : NoncommutativeBlock n) :
    (ClosureAutomorphism (ProductAlgebra n) ⧸
      birkhoffJamesLiftableSubgroup (ProductAlgebra n)) ≃
      ({a : NoncommutativeBlock n // a ≠ a₀} → Bool) :=
  (Equiv.ofBijective (parityCosetMap n a₀)
    ⟨parityCosetMap_injective n a₀, parityCosetMap_surjective n a₀⟩).symm

@[simp] theorem parityCosetEquiv_symm_apply (a₀ : NoncommutativeBlock n)
    (v : {a : NoncommutativeBlock n // a ≠ a₀} → Bool) :
    (parityCosetEquiv n a₀).symm v =
      Quotient.mk'' (parityToggle n (anchoredParity n a₀ v)) := rfl

/-- With at least one noncommutative block, the exact coset count is the
power of two in the manuscript. This includes a single block, where it is one. -/
theorem index_birkhoffJamesLiftableSubgroup_of_noncommutativeBlock
    (a₀ : NoncommutativeBlock n) :
    (birkhoffJamesLiftableSubgroup (ProductAlgebra n)).index =
      2 ^ (Fintype.card (NoncommutativeBlock n) - 1) := by
  classical
  rw [Subgroup.index_eq_card, Nat.card_congr (parityCosetEquiv n a₀),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- No noncommutative block means the entire actual automorphism group is
BJ-liftable; the raw scalar empty-set exception does not alter this count. -/
theorem index_birkhoffJamesLiftableSubgroup_of_isEmpty_noncommutativeBlock
    [IsEmpty (NoncommutativeBlock n)] :
    (birkhoffJamesLiftableSubgroup (ProductAlgebra n)).index = 1 := by
  apply Subgroup.index_eq_one.2
  apply top_unique
  intro g _
  apply (exists_birkhoffJamesLifting_iff_productComponentParity_constant n n g.val g.property).2
  intro a
  exact isEmptyElim a

/-- The uniform cardinal formula, with truncated subtraction giving one
also in the separately proved case of zero noncommutative blocks. -/
theorem index_birkhoffJamesLiftableSubgroup :
    (birkhoffJamesLiftableSubgroup (ProductAlgebra n)).index =
      2 ^ (Fintype.card (NoncommutativeBlock n) - 1) := by
  classical
  rcases isEmpty_or_nonempty (NoncommutativeBlock n) with h | h
  · letI : IsEmpty (NoncommutativeBlock n) := h
    simpa using index_birkhoffJamesLiftableSubgroup_of_isEmpty_noncommutativeBlock n
  · let a₀ : NoncommutativeBlock n := Classical.choice h
    exact index_birkhoffJamesLiftableSubgroup_of_noncommutativeBlock n a₀

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

namespace MathlibAnnex.Analysis.CStarAlgebra

open NonUnitalCStarRepresentation NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable (A : Type u)
  [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A]

/-- The actual BJ-liftable subgroup is pulled back by the same finite-model
group isomorphism, with no separately chosen inverse or classification data. -/
theorem birkhoffJamesLiftableSubgroup_comap_finiteModel :
    (birkhoffJamesLiftableSubgroup (FiniteOperator.ProductAlgebra (finiteCStarSize A))).comap
        (finiteCStarClosureAutomorphismEquiv A).toMonoidHom = birkhoffJamesLiftableSubgroup A := by
  ext g
  exact mem_birkhoffJamesLiftableSubgroup_finiteModel_iff A g

/-- The original nonzero finite-dimensional nonunital C*-algebra has exactly
`2^(k-1)` left cosets of BJ-liftable simultaneous maximal-filter maps.
The case k=0 is included with index one, using natural subtraction. -/
theorem index_birkhoffJamesLiftableSubgroup_of_finiteDimensional :
    (birkhoffJamesLiftableSubgroup A).index =
      2 ^ (Fintype.card (FiniteOperator.NoncommutativeBlock (finiteCStarSize A)) - 1) := by
  rw [← birkhoffJamesLiftableSubgroup_comap_finiteModel A,
    Subgroup.index_comap_of_surjective
      (H := birkhoffJamesLiftableSubgroup (FiniteOperator.ProductAlgebra (finiteCStarSize A)))
      (f := (finiteCStarClosureAutomorphismEquiv A).toMonoidHom)
      (finiteCStarClosureAutomorphismEquiv A).surjective]
  exact FiniteOperator.index_birkhoffJamesLiftableSubgroup (finiteCStarSize A)

end MathlibAnnex.Analysis.CStarAlgebra
