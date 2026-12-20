/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.OperatorCongr
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.AntiunitaryRigidity
import MathlibAnnex.Analysis.Normed.GeometricStructure.FiniteIsometryProduct
import MathlibAnnex.Analysis.Normed.GeometricStructure.SemilinearOrthogonality
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorCoordinates

/-!
# Local operator parity and finite product isometries

The four constructors are the actual operator formulas given by the local
coefficient form. Their parity is the xor of conjugate type and ruling swap.
An orthonormal pair proves uniqueness of both bits from the ray action. The
one-dimensional case is deliberately not assigned an intrinsic parity.

Every choice assembles to a surjective real-linear isometry. When all chosen
parities agree, it assembles to an actual complex-linear or conjugate-linear
isometry with the same block values. These constructions do not assume a
finite-dimensional C⋆-algebra decomposition or maximal-filter exhaustion;
those are separate suppliers needed to apply them to an abstract algebra.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v i j

namespace MathlibAnnex.Analysis.CStarAlgebra

private def realOfLinear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E ≃ₗᵢ[ℂ] F) : E ≃ₗᵢ[ℝ] F where
  toLinearEquiv :=
    { toEquiv := L.toEquiv
      map_add' := L.map_add
      map_smul' r x := by
        change L (r • x) = r • L x
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), L.map_smul] }
  norm_map' := L.norm_map

private def realOfConjugate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E ≃ₗᵢ⋆[ℂ] F) : E ≃ₗᵢ[ℝ] F where
  toLinearEquiv :=
    { toEquiv := L.toEquiv
      map_add' := L.map_add
      map_smul' r x := by
        change L (r • x) = r • L x
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), L.map_smulₛₗ,
          RCLike.conj_ofReal] }
  norm_map' := L.norm_map

/-- Actual unitary/antiunitary pairs, with the ruling-swap bit. -/
inductive LocalOperatorImplementation
    (H : Type u) (K : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  | linear (U V : H ≃ₗᵢ[ℂ] K) (swapped : Bool)
  | conjugate (U V : H ≃ₗᵢ⋆[ℂ] K) (swapped : Bool)

namespace LocalOperatorImplementation

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def typeBit : LocalOperatorImplementation H K → Bool
  | .linear _ _ _ => false
  | .conjugate _ _ _ => true

def swapBit : LocalOperatorImplementation H K → Bool
  | .linear _ _ s => s
  | .conjugate _ _ s => s

/-- Scalar type of the induced operator map. -/
def parity (d : LocalOperatorImplementation H K) : Bool :=
  Bool.xor d.typeBit d.swapBit

def inputVector : LocalOperatorImplementation H K → H → K
  | .linear U _ _ => U
  | .conjugate U _ _ => U

def outputVector : LocalOperatorImplementation H K → H → K
  | .linear _ V _ => V
  | .conjugate _ V _ => V

def inputRayEquiv : LocalOperatorImplementation H K → (ℙ ℂ H ≃ ℙ ℂ K)
  | .linear U _ _ => Projectivization.ofSemilinearIsometryEquiv U
  | .conjugate U _ _ => Projectivization.ofSemilinearIsometryEquiv U

def outputRayEquiv : LocalOperatorImplementation H K → (ℙ ℂ H ≃ ℙ ℂ K)
  | .linear _ V _ => Projectivization.ofSemilinearIsometryEquiv V
  | .conjugate _ V _ => Projectivization.ofSemilinearIsometryEquiv V

private def pairAction {P Q : Type*} (f g : P ≃ Q) (s : Bool) : P × P ≃ Q × Q :=
  if s then (Equiv.prodComm P P).trans (f.prodCongr g) else f.prodCongr g

/-- The same specified pair of projective actions and the same swap bit. -/
def rayAction (d : LocalOperatorImplementation H K) :
    (ℙ ℂ H × ℙ ℂ H) ≃ (ℙ ℂ K × ℙ ℂ K) :=
  pairAction d.inputRayEquiv d.outputRayEquiv d.swapBit

@[simp] theorem norm_inputVector (d : LocalOperatorImplementation H K) (x : H) :
    ‖d.inputVector x‖ = ‖x‖ := by
  cases d <;> simp [inputVector]

@[simp] theorem norm_outputVector (d : LocalOperatorImplementation H K) (x : H) :
    ‖d.outputVector x‖ = ‖x‖ := by
  cases d <;> simp [outputVector]

@[simp] theorem inputVector_zero (d : LocalOperatorImplementation H K) :
    d.inputVector 0 = 0 := by cases d <;> simp [inputVector]

@[simp] theorem outputVector_zero (d : LocalOperatorImplementation H K) :
    d.outputVector 0 = 0 := by cases d <;> simp [outputVector]

theorem inputVector_real_smul (d : LocalOperatorImplementation H K) (r : ℝ) (x : H) :
    d.inputVector ((r : ℂ) • x) = (r : ℂ) • d.inputVector x := by
  cases d <;> simp only [inputVector, map_smul, map_smulₛₗ, Complex.conj_ofReal, RingHom.id_apply]

theorem outputVector_real_smul (d : LocalOperatorImplementation H K) (r : ℝ) (x : H) :
    d.outputVector ((r : ℂ) • x) = (r : ℂ) • d.outputVector x := by
  cases d <;> simp only [outputVector, map_smul, map_smulₛₗ, Complex.conj_ofReal, RingHom.id_apply]

theorem inputVector_ne_zero (d : LocalOperatorImplementation H K) (x : H) (hx : x ≠ 0) :
    d.inputVector x ≠ 0 := by
  intro h
  have hn := d.norm_inputVector x
  rw [h, norm_zero] at hn
  exact hx (norm_eq_zero.mp hn.symm)

theorem outputVector_ne_zero (d : LocalOperatorImplementation H K) (x : H) (hx : x ≠ 0) :
    d.outputVector x ≠ 0 := by
  intro h
  have hn := d.norm_outputVector x
  rw [h, norm_zero] at hn
  exact hx (norm_eq_zero.mp hn.symm)

/-- The ray action on arbitrary nonzero representatives. -/
theorem rayAction_mk (d : LocalOperatorImplementation H K) (x y : H)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    d.rayAction (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy) =
      (Projectivization.mk ℂ (d.inputVector (if d.swapBit then y else x))
        (d.inputVector_ne_zero _ (by split_ifs <;> assumption)),
       Projectivization.mk ℂ (d.outputVector (if d.swapBit then x else y))
        (d.outputVector_ne_zero _ (by split_ifs <;> assumption))) := by
  cases d with
  | linear U V b =>
    cases b <;> simp only [rayAction, pairAction, inputRayEquiv, outputRayEquiv,
      swapBit, inputVector, outputVector, Bool.false_eq_true, if_false, if_true,
      Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.map, Prod.swap,
      Projectivization.ofSemilinearIsometryEquiv_apply, Projectivization.map_mk,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  | conjugate U V b =>
    cases b <;> simp only [rayAction, pairAction, inputRayEquiv, outputRayEquiv,
      swapBit, inputVector, outputVector, Bool.false_eq_true, if_false, if_true,
      Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.map, Prod.swap,
      Projectivization.ofSemilinearIsometryEquiv_apply, Projectivization.map_mk,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]

def inputUnit (d : LocalOperatorImplementation H K) (p : ℙ ℂ H × ℙ ℂ H) : K :=
  d.inputVector (if d.swapBit then p.2.unitRepresentative else p.1.unitRepresentative)

def outputUnit (d : LocalOperatorImplementation H K) (p : ℙ ℂ H × ℙ ℂ H) : K :=
  d.outputVector (if d.swapBit then p.1.unitRepresentative else p.2.unitRepresentative)

@[simp] theorem norm_inputUnit (d : LocalOperatorImplementation H K) (p : ℙ ℂ H × ℙ ℂ H) :
    ‖d.inputUnit p‖ = 1 := by
  simp only [inputUnit, norm_inputVector]
  split_ifs <;> simp

@[simp] theorem norm_outputUnit (d : LocalOperatorImplementation H K) (p : ℙ ℂ H × ℙ ℂ H) :
    ‖d.outputUnit p‖ = 1 := by
  simp only [outputUnit, norm_outputVector]
  split_ifs <;> simp

/-- Representatives of the actual ray action may be taken to be the mapped
source unit representatives. Their arbitrary target phases do not enter. -/
theorem rayAction_eq_mk_unit (d : LocalOperatorImplementation H K) (p : ℙ ℂ H × ℙ ℂ H) :
    d.rayAction p =
      (Projectivization.mk ℂ (d.inputUnit p)
        (norm_ne_zero_iff.mp (by rw [d.norm_inputUnit p]; exact one_ne_zero)),
       Projectivization.mk ℂ (d.outputUnit p)
        (norm_ne_zero_iff.mp (by rw [d.norm_outputUnit p]; exact one_ne_zero))) := by
  have hmk {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
      (U : H ≃ₛₗᵢ[σ] K) (q : ℙ ℂ H) :
      Projectivization.ofSemilinearIsometryEquiv U q =
        Projectivization.mk ℂ (U q.unitRepresentative)
          (by simpa only [map_zero] using U.injective.ne q.unitRepresentative_ne_zero) := by
    simpa only [Projectivization.ofSemilinearIsometryEquiv_apply,
      Projectivization.map_mk] using!
      (congrArg (Projectivization.map U.toLinearEquiv.toLinearMap U.injective)
        q.mk_unitRepresentative).symm
  cases d with
  | linear U V b =>
    cases b <;> simp only [rayAction, pairAction, inputRayEquiv, outputRayEquiv,
      swapBit, inputUnit, outputUnit, inputVector, outputVector,
      Bool.false_eq_true, if_false, if_true, Equiv.prodCongr_apply,
      Equiv.trans_apply, Equiv.prodComm_apply, Prod.map, Prod.swap, hmk]
  | conjugate U V b =>
    cases b <;> simp only [rayAction, pairAction, inputRayEquiv, outputRayEquiv,
      swapBit, inputUnit, outputUnit, inputVector, outputVector,
      Bool.false_eq_true, if_false, if_true, Equiv.prodCongr_apply,
      Equiv.trans_apply, Equiv.prodComm_apply, Prod.map, Prod.swap, hmk]

/-- Change only the ruling bit so that the induced operator has the
specified scalar parity. On a one-ray component this does not alter its action. -/
def withParity (d : LocalOperatorImplementation H K) (b : Bool) :
    LocalOperatorImplementation H K :=
  match d with
  | .linear U V _ => .linear U V b
  | .conjugate U V _ => .conjugate U V (!b)

@[simp] theorem parity_withParity (d : LocalOperatorImplementation H K) (b : Bool) :
    (d.withParity b).parity = b := by
  cases d <;> cases b <;> rfl

theorem rayAction_withParity_of_subsingleton [Subsingleton (ℙ ℂ H)]
    (d : LocalOperatorImplementation H K) (b : Bool) :
    (d.withParity b).rayAction = d.rayAction := by
  apply Equiv.ext
  intro p
  have hp : p.1 = p.2 := Subsingleton.elim _ _
  cases d with
  | linear U V s =>
    cases s <;> cases b <;> simp [withParity, rayAction, pairAction,
      inputRayEquiv, outputRayEquiv, swapBit, Prod.map, Prod.swap, hp]
  | conjugate U V s =>
    cases s <;> cases b <;> simp [withParity, rayAction, pairAction,
      inputRayEquiv, outputRayEquiv, swapBit, Prod.map, Prod.swap, hp]

private theorem pairAction_swap_eq {P Q : Type*} [Nontrivial P]
    (f g f' g' : P ≃ Q) (s t : Bool)
    (h : pairAction f g s = pairAction f' g' t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact False.elim (Equiv.direct_product_action_ne_swapped f g f' g'
      (by simpa only [pairAction, Bool.false_eq_true, if_false, if_true,
        Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodComm_apply]
        using! congrArg (fun e : P × P ≃ Q × Q => fun x => e x) h))
  · exact False.elim (Equiv.direct_product_action_ne_swapped f' g' f g
      (by simpa only [pairAction, Bool.false_eq_true, if_false, if_true,
        Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodComm_apply]
        using! congrArg (fun e : P × P ≃ Q × Q => fun x => e x) h.symm))
  · rfl

private theorem pairAction_input_eq {P Q : Type*} [Nonempty P]
    (f g f' g' : P ≃ Q) (s : Bool)
    (h : pairAction f g s = pairAction f' g' s) : f = f' := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  apply Equiv.ext
  intro p
  cases s
  · exact congrArg Prod.fst (congrArg (fun e : P × P ≃ Q × Q => e (p, p₀)) h)
  · exact congrArg Prod.fst (congrArg (fun e : P × P ≃ Q × Q => e (p₀, p)) h)

/-- Ruling orientation is intrinsic as soon as two orthogonal rays exist. -/
theorem swapBit_eq_of_rayAction_eq
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (d e : LocalOperatorImplementation H K) (h : d.rayAction = e.rayAction) :
    d.swapBit = e.swapBit := by
  letI := Projectivization.nontrivial_of_orthonormal_pair frame hframe
  exact pairAction_swap_eq _ _ _ _ _ _ h

/-- Unitary versus antiunitary type is intrinsic in the same range. -/
theorem typeBit_eq_of_rayAction_eq
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (d e : LocalOperatorImplementation H K) (h : d.rayAction = e.rayAction) :
    d.typeBit = e.typeBit := by
  letI := Projectivization.nontrivial_of_orthonormal_pair frame hframe
  have hs := swapBit_eq_of_rayAction_eq frame hframe d e h
  have hin : d.inputRayEquiv = e.inputRayEquiv := by
    apply pairAction_input_eq _ _ _ _ d.swapBit
    simpa only [rayAction, hs] using h
  cases d with
  | linear U V s =>
    cases e with
    | linear W Z t => rfl
    | conjugate W Z t =>
      exact False.elim (Projectivization.linear_conj_projective_actions_ne frame hframe U W
        (by simpa only [inputRayEquiv, Projectivization.ofSemilinearIsometryEquiv]
          using! congrArg (fun f : ℙ ℂ H ≃ ℙ ℂ K => fun p => f p) hin))
  | conjugate U V s =>
    cases e with
    | linear W Z t =>
      exact False.elim (Projectivization.linear_conj_projective_actions_ne frame hframe W U
        (by simpa only [inputRayEquiv, Projectivization.ofSemilinearIsometryEquiv]
          using! congrArg (fun f : ℙ ℂ H ≃ ℙ ℂ K => fun p => f p) hin.symm))
    | conjugate W Z t => rfl

/-- The xor parity does not depend on a chosen local realization in dimension
at least two. The statement deliberately has an orthonormal-pair hypothesis. -/
theorem parity_eq_of_rayAction_eq
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (d e : LocalOperatorImplementation H K) (h : d.rayAction = e.rayAction) :
    d.parity = e.parity := by
  rw [parity, parity, typeBit_eq_of_rayAction_eq frame hframe d e h,
    swapBit_eq_of_rayAction_eq frame hframe d e h]

variable [CompleteSpace H] [CompleteSpace K]

/-- All four local operator formulas are actual surjective real-linear
isometries on the complete bounded-operator spaces. -/
def realIsometry : LocalOperatorImplementation H K →
    ((H →L[ℂ] H) ≃ₗᵢ[ℝ] (K →L[ℂ] K))
  | .linear U V false => realOfLinear (U.operatorCongr V)
  | .linear U V true =>
      (realOfConjugate (ContinuousLinearMap.adjoint :
        (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H))).trans (realOfLinear (U.operatorCongr V))
  | .conjugate U V false => realOfConjugate (U.operatorCongrConj V)
  | .conjugate U V true =>
      (realOfConjugate (ContinuousLinearMap.adjoint :
        (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H))).trans
          (realOfConjugate (U.operatorCongrConj V))

@[simp] theorem realIsometry_linear_apply (U V : H ≃ₗᵢ[ℂ] K) (b : Bool)
    (X : H →L[ℂ] H) (y : K) :
    (LocalOperatorImplementation.linear U V b).realIsometry X y =
      V ((if b then X.adjoint else X) (U.symm y)) := by
  cases b <;> rfl

@[simp] theorem realIsometry_conjugate_apply (U V : H ≃ₗᵢ⋆[ℂ] K) (b : Bool)
    (X : H →L[ℂ] H) (y : K) :
    (LocalOperatorImplementation.conjugate U V b).realIsometry X y =
      V ((if b then X.adjoint else X) (U.symm y)) := by
  cases b <;> rfl

/-- The two conjugations in the antiunitary operator formula cancel on the
vector argument. Its scalar type as a map of operators is precisely parity. -/
theorem realIsometry_map_complex_smul (d : LocalOperatorImplementation H K)
    (c : ℂ) (X : H →L[ℂ] H) :
    d.realIsometry (c • X) =
      (if d.parity then star c else c) • d.realIsometry X := by
  cases d with
  | linear U V s =>
    cases s
    · change U.operatorCongr V (c • X) = c • U.operatorCongr V X
      exact (U.operatorCongr V).map_smul c X
    · change U.operatorCongr V (ContinuousLinearMap.adjoint (c • X)) =
        star c • U.operatorCongr V X.adjoint
      rw [ContinuousLinearMap.adjoint.map_smulₛₗ, (U.operatorCongr V).map_smul,
        starRingEnd_apply]
  | conjugate U V s =>
    cases s
    · change U.operatorCongrConj V (c • X) = star c • U.operatorCongrConj V X
      rw [(U.operatorCongrConj V).map_smulₛₗ, starRingEnd_apply]
    · change U.operatorCongrConj V (ContinuousLinearMap.adjoint (c • X)) =
        c • U.operatorCongrConj V X.adjoint
      rw [ContinuousLinearMap.adjoint.map_smulₛₗ, (U.operatorCongrConj V).map_smulₛₗ]
      simp only [starRingEnd_apply, star_star]

/-- The coefficient modulus formula on the same vectors and the same local
operator. It supplies both kernel and global-maximum filter identities. -/
theorem norm_coefficient_realIsometry (d : LocalOperatorImplementation H K)
    (X : H →L[ℂ] H) (x y : H) :
    ‖inner ℂ (d.outputVector (if d.swapBit then x else y))
      (d.realIsometry X (d.inputVector (if d.swapBit then y else x)))‖ =
      ‖inner ℂ y (X x)‖ := by
  cases d with
  | linear U V s =>
    cases s <;> simp [realIsometry, inputVector, outputVector, swapBit,
      realOfLinear, realOfConjugate, LinearIsometryEquiv.operatorCongr_apply,
      LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_right,
      norm_inner_symm]
  | conjugate U V s =>
    cases s <;> simp [realIsometry, inputVector, outputVector, swapBit,
      realOfLinear, realOfConjugate, LinearIsometryEquiv.operatorCongrConj_apply,
      LinearIsometryEquiv.inner_map_map_conj, ContinuousLinearMap.adjoint_inner_right,
      norm_inner_symm]

theorem coefficient_eq_zero_realIsometry_iff (d : LocalOperatorImplementation H K)
    (X : H →L[ℂ] H) (x y : H) :
    inner ℂ (d.outputVector (if d.swapBit then x else y))
      (d.realIsometry X (d.inputVector (if d.swapBit then y else x))) = 0 ↔
      inner ℂ y (X x) = 0 := by
  rw [← norm_eq_zero, d.norm_coefficient_realIsometry, norm_eq_zero]

theorem coefficient_norming_realIsometry_iff (d : LocalOperatorImplementation H K)
    (X : H →L[ℂ] H) (x y : H) :
    ‖inner ℂ (d.outputVector (if d.swapBit then x else y))
      (d.realIsometry X (d.inputVector (if d.swapBit then y else x)))‖ = ‖d.realIsometry X‖ ↔
      ‖inner ℂ y (X x)‖ = ‖X‖ := by
  rw [d.norm_coefficient_realIsometry, d.realIsometry.norm_map]

/-- At parity zero, the already specified real isometry is complex-linear. -/
def complexIsometry (d : LocalOperatorImplementation H K) (hd : d.parity = false) :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] K) where
  toLinearEquiv :=
    { toEquiv := d.realIsometry.toEquiv
      map_add' := d.realIsometry.map_add
      map_smul' c X := by simpa only [hd, Bool.false_eq_true, if_false] using!
        d.realIsometry_map_complex_smul c X }
  norm_map' := d.realIsometry.norm_map

/-- At parity one, the same map is conjugate-linear. -/
def conjugateIsometry (d : LocalOperatorImplementation H K) (hd : d.parity = true) :
    (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (K →L[ℂ] K) where
  toLinearEquiv :=
    { toEquiv := d.realIsometry.toEquiv
      map_add' := d.realIsometry.map_add
      map_smul' c X := by
        change d.realIsometry (c • X) = star c • d.realIsometry X
        simpa only [hd, if_true] using d.realIsometry_map_complex_smul c X }
  norm_map' := d.realIsometry.norm_map

/-- Post-normalization is complex-linear in both parity cases. Its composite
with the prescribed local map is identity or adjoint, respectively. -/
def normalization (d : LocalOperatorImplementation H K) :
    (K →L[ℂ] K) ≃ₗᵢ[ℂ] (H →L[ℂ] H) := by
  by_cases hd : d.parity = false
  · exact (d.complexIsometry hd).symm
  · have ht : d.parity = true := by cases h : d.parity <;> simp_all
    exact (d.conjugateIsometry ht).symm.trans
      (ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H))

theorem normalization_realIsometry (d : LocalOperatorImplementation H K)
    (X : H →L[ℂ] H) :
    d.normalization (d.realIsometry X) = if d.parity then X.adjoint else X := by
  unfold normalization
  split <;> rename_i hd
  · change (d.complexIsometry hd).symm (d.complexIsometry hd X) = _
    simp [hd]
  · have ht : d.parity = true := by cases h : d.parity <;> simp_all
    change ((d.conjugateIsometry ht).symm (d.conjugateIsometry ht X)).adjoint = _
    simp [ht]

end LocalOperatorImplementation

namespace FiniteOperator

variable {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ]
  (m : ι → ℕ) (n : κ → ℕ) (s : ι ≃ κ)
  (d : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (n (s a))))

/-- A specified block permutation and arbitrary four-case local choices
always give a surjective real-linear isometry of the actual finite products. -/
def assembleReal : (∀ a, Algebra (m a)) ≃ₗᵢ[ℝ] (∀ b, Algebra (n b)) :=
  LinearIsometryEquiv.piCongrFinite s (fun a => (d a).realIsometry)

@[simp] theorem assembleReal_apply (x : ∀ a, Algebra (m a)) (a : ι) :
    assembleReal m n s d x (s a) = (d a).realIsometry (x a) := by
  simp only [assembleReal, LinearIsometryEquiv.piCongrFinite_apply]

@[simp] theorem assembleReal_symm_apply (y : ∀ b, Algebra (n b)) (a : ι) :
    (assembleReal m n s d).symm y a = (d a).realIsometry.symm (y (s a)) := rfl

def assembleComplex (hparity : ∀ a, (d a).parity = false) :
    (∀ a, Algebra (m a)) ≃ₗᵢ[ℂ] (∀ b, Algebra (n b)) :=
  LinearIsometryEquiv.piCongrFinite s (fun a => (d a).complexIsometry (hparity a))

def assembleConjugate (hparity : ∀ a, (d a).parity = true) :
    (∀ a, Algebra (m a)) ≃ₗᵢ⋆[ℂ] (∀ b, Algebra (n b)) :=
  LinearIsometryEquiv.piCongrFinite s (fun a => (d a).conjugateIsometry (hparity a))

@[simp] theorem assembleComplex_apply (hparity : ∀ a, (d a).parity = false)
    (x : ∀ a, Algebra (m a)) (a : ι) :
    assembleComplex m n s d hparity x (s a) = (d a).realIsometry (x a) := by
  simp only [assembleComplex, LinearIsometryEquiv.piCongrFinite_apply]
  rfl

@[simp] theorem assembleConjugate_apply (hparity : ∀ a, (d a).parity = true)
    (x : ∀ a, Algebra (m a)) (a : ι) :
    assembleConjugate m n s d hparity x (s a) = (d a).realIsometry (x a) := by
  simp only [assembleConjugate, LinearIsometryEquiv.piCongrFinite_apply]
  rfl

/-- The common even parity gives BJ preservation and reflection, at the
literal component values used by the real-linear construction. -/
theorem assembleComplex_birkhoffJames_iff (hparity : ∀ a, (d a).parity = false)
    (x y : ∀ a, Algebra (m a)) :
    NormedSpace.BirkhoffJamesOrthogonal ℂ
      (assembleComplex m n s d hparity x) (assembleComplex m n s d hparity y) ↔
      NormedSpace.BirkhoffJamesOrthogonal ℂ x y :=
  (assembleComplex m n s d hparity).birkhoffJamesOrthogonal_map_iff x y

/-- The common odd parity has the same complex BJ conclusion. -/
theorem assembleConjugate_birkhoffJames_iff (hparity : ∀ a, (d a).parity = true)
    (x y : ∀ a, Algebra (m a)) :
    NormedSpace.BirkhoffJamesOrthogonal ℂ
      (assembleConjugate m n s d hparity x) (assembleConjugate m n s d hparity y) ↔
      NormedSpace.BirkhoffJamesOrthogonal ℂ x y :=
  (assembleConjugate m n s d hparity).birkhoffJamesOrthogonal_map_conj_iff x y

end FiniteOperator
end MathlibAnnex.Analysis.CStarAlgebra
