/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorSignature
import MathlibAnnex.Analysis.InnerProductSpace.EuclideanConjugation
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The local projective-unitary semidirect product

The discrete four-element subgroup is constructed from one involutive
antiunitary and the actual ruling swap. Its signature is a right inverse to
the intrinsic two-bit homomorphism. The semidirect-product map is proved
bijective on the same actual local action group. Euclidean coordinates
supply the antiunitary internally for every matrix size, including size2.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra

open Projectivization

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The four actual permutations, before identifying their bits with C₂². -/
def localSignatureElement (J : H ≃ₗᵢ⋆[ℂ] H) (b t : Bool) : LocalOperatorActionGroup H :=
  LocalOperatorImplementation.actionElement H
    (if b then .conjugate J J t else
      .linear (LinearIsometryEquiv.refl ℂ H) (LinearIsometryEquiv.refl ℂ H) t)

theorem localSignatureElement_apply (J : H ≃ₗᵢ⋆[ℂ] H) (b t : Bool)
    (p : ℙ ℂ H × ℙ ℂ H) :
    (localSignatureElement J b t).val p =
      if t then
        (if b then ofSemilinearIsometryEquiv J p.2 else p.2,
          if b then ofSemilinearIsometryEquiv J p.1 else p.1)
      else
        (if b then ofSemilinearIsometryEquiv J p.1 else p.1,
          if b then ofSemilinearIsometryEquiv J p.2 else p.2) := by
  rcases p with ⟨p, q⟩
  cases b <;> cases t <;>
    induction p using Projectivization.ind <;> induction q using Projectivization.ind <;> rfl

@[simp] theorem localSignatureElement_false_false (J : H ≃ₗᵢ⋆[ℂ] H) :
    localSignatureElement J false false = 1 :=
  Subtype.ext LocalOperatorImplementation.rayAction_refl

@[simp] theorem localSignatureElement_false_true (J : H ≃ₗᵢ⋆[ℂ] H) :
    localSignatureElement J false true = localRulingSwap H := rfl

theorem localSignatureElement_mul (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (b t c s : Bool) :
    localSignatureElement J b t * localSignatureElement J c s =
      localSignatureElement J (Bool.xor b c) (Bool.xor t s) := by
  have hj : Function.Involutive (ofSemilinearIsometryEquiv J) := by
    intro p
    induction p using Projectivization.ind with
    | h x hx =>
      change Projectivization.mk ℂ (J (J x)) _ = Projectivization.mk ℂ x hx
      exact congrArg (Projectivization.mk' ℂ) (Subtype.ext (hJ x))
  apply Subtype.ext
  apply Equiv.ext
  intro p
  change (localSignatureElement J b t).val ((localSignatureElement J c s).val p) = _
  rcases p with ⟨p, q⟩
  cases b <;> cases t <;> cases c <;> cases s <;>
    simp [localSignatureElement_apply] <;>
    first | exact ⟨hj p, hj q⟩ | exact ⟨hj q, hj p⟩

/-- The discrete splitting is an actual group homomorphism. -/
def localSignatureSection (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    LocalOperatorSignature →* LocalOperatorActionGroup H where
  toFun q := localSignatureElement J (localSignatureBit.symm q.1) (localSignatureBit.symm q.2)
  map_one' := by
    change localSignatureElement J (localSignatureBit.symm 1) (localSignatureBit.symm 1) = 1
    simp only [localSignatureBit_symm_one, localSignatureElement_false_false]
  map_mul' q r := by
    change localSignatureElement J (localSignatureBit.symm (q.1 * r.1))
      (localSignatureBit.symm (q.2 * r.2)) = _
    rw [localSignatureBit_symm_mul, localSignatureBit_symm_mul]
    exact (localSignatureElement_mul J hJ _ _ _ _).symm

theorem localOperatorActionSignatureHom_signatureElement
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (b t : Bool) :
    localOperatorActionSignatureHom frame hframe (localSignatureElement J b t) =
      (localSignatureBit b, localSignatureBit t) := by
  cases b <;> cases t <;>
    simp only [localSignatureElement, Bool.false_eq_true, if_false, if_true,
      localOperatorActionSignatureHom_actionElement,
      LocalOperatorImplementation.signature, LocalOperatorImplementation.typeBit,
      LocalOperatorImplementation.swapBit]

/-- The same constructed section is a right inverse, not a supplied
splitting field in the local classification theorem. -/
theorem localOperatorActionSignatureHom_section
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (q : LocalOperatorSignature) :
    localOperatorActionSignatureHom frame hframe (localSignatureSection J hJ q) = q := by
  change localOperatorActionSignatureHom frame hframe
    (localSignatureElement J (localSignatureBit.symm q.1) (localSignatureBit.symm q.2)) = q
  rw [localOperatorActionSignatureHom_signatureElement]
  exact Prod.ext (localSignatureBit.apply_symm_apply q.1)
    (localSignatureBit.apply_symm_apply q.2)

theorem localSignatureSection_injective
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    Function.Injective (localSignatureSection J hJ) := by
  intro q r h
  have h' := congrArg (localOperatorActionSignatureHom frame hframe) h
  simpa only [localOperatorActionSignatureHom_section] using h'

def localSignatureNormalizerHom (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    LocalOperatorSignature →*
      Subgroup.normalizer (unitaryNonswapActionSubgroup H : Set (LocalOperatorActionGroup H)) where
  toFun q := ⟨localSignatureSection J hJ q, by
    rw [(unitaryNonswapActionSubgroup H).normalizer_eq_top]
    trivial⟩
  map_one' := Subtype.ext (localSignatureSection J hJ).map_one
  map_mul' q r := Subtype.ext ((localSignatureSection J hJ).map_mul q r)

/-- Conjugation by the actual four-element section on the actual PU×PU image. -/
def localSignatureAction (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    LocalOperatorSignature →* MulAut (unitaryNonswapActionSubgroup H) :=
  (unitaryNonswapActionSubgroup H).normalizerMonoidHom.comp (localSignatureNormalizerHom J hJ)

@[simp] theorem localSignatureAction_apply (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (q : LocalOperatorSignature) (p : unitaryNonswapActionSubgroup H) :
    (localSignatureAction J hJ q p).val =
      localSignatureSection J hJ q * p.val * (localSignatureSection J hJ q)⁻¹ := rfl

/-- The multiplication map on the same actual action group. -/
def localSemidirectProductHom (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    (unitaryNonswapActionSubgroup H) ⋊[localSignatureAction J hJ] LocalOperatorSignature →*
      LocalOperatorActionGroup H :=
  SemidirectProduct.lift (unitaryNonswapActionSubgroup H).subtype
    (localSignatureSection J hJ) (by intro q; apply MonoidHom.ext; intro p; rfl)

@[simp] theorem localSemidirectProductHom_apply
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (p : (unitaryNonswapActionSubgroup H) ⋊[localSignatureAction J hJ] LocalOperatorSignature) :
    localSemidirectProductHom J hJ p = p.left.val * localSignatureSection J hJ p.right := rfl

theorem localOperatorActionSignatureHom_unitaryNonswap
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (p : unitaryNonswapActionSubgroup H) :
    localOperatorActionSignatureHom frame hframe p.val = 1 := by
  have hp : p.val ∈ (localOperatorActionSignatureHom frame hframe).ker := by
    rw [ker_localOperatorActionSignatureHom]
    exact p.property
  exact hp

theorem localSemidirectProductHom_bijective
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    Function.Bijective (localSemidirectProductHom J hJ) := by
  constructor
  · intro p q hpq
    have hright : p.right = q.right := by
      have h := congrArg (localOperatorActionSignatureHom frame hframe) hpq
      simpa only [localSemidirectProductHom_apply, map_mul,
        localOperatorActionSignatureHom_unitaryNonswap,
        localOperatorActionSignatureHom_section, one_mul] using h
    have hleft : p.left = q.left := by
      apply Subtype.ext
      have h : p.left.val * localSignatureSection J hJ q.right =
          q.left.val * localSignatureSection J hJ q.right := by
        simpa only [localSemidirectProductHom_apply, hright] using hpq
      exact mul_right_cancel h
    exact SemidirectProduct.ext hleft hright
  · intro g
    let q := localOperatorActionSignatureHom frame hframe g
    have hg : g * (localSignatureSection J hJ q)⁻¹ ∈ unitaryNonswapActionSubgroup H := by
      rw [← ker_localOperatorActionSignatureHom frame hframe, MonoidHom.mem_ker, map_mul,
        map_inv, localOperatorActionSignatureHom_section]
      exact mul_inv_cancel q
    refine ⟨⟨⟨g * (localSignatureSection J hJ q)⁻¹, hg⟩, q⟩, ?_⟩
    exact inv_mul_cancel_right g (localSignatureSection J hJ q)

/-- The complete local split extension on the existing action group. -/
def localSemidirectProductEquiv
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    (unitaryNonswapActionSubgroup H) ⋊[localSignatureAction J hJ] LocalOperatorSignature ≃*
      LocalOperatorActionGroup H :=
  MulEquiv.ofBijective (localSemidirectProductHom J hJ)
    (localSemidirectProductHom_bijective frame hframe J hJ)

/-- The same action after identifying the normal subgroup with literal PU×PU. -/
def projectiveUnitarySignatureAction (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    LocalOperatorSignature →* MulAut (ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H) :=
  MonoidHom.comp (MulAut.congr (projectiveUnitaryPairActionEquiv H).symm)
    (localSignatureAction J hJ)

/-- The actual local group is PU×PU semidirect C₂². The action is conjugation
by the displayed coordinate conjugation and ruling swap, not an arbitrary
or caller-supplied action. -/
def projectiveUnitarySemidirectProductEquiv
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    (ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H)
      ⋊[projectiveUnitarySignatureAction J hJ] LocalOperatorSignature ≃*
        LocalOperatorActionGroup H :=
  (SemidirectProduct.congr' (projectiveUnitaryPairActionEquiv H).symm
    (MulEquiv.refl LocalOperatorSignature)).symm.trans
      (localSemidirectProductEquiv frame hframe J hJ)

@[simp] theorem projectiveUnitarySemidirectProductEquiv_apply
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (p : (ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H)
      ⋊[projectiveUnitarySignatureAction J hJ] LocalOperatorSignature) :
    projectiveUnitarySemidirectProductEquiv frame hframe J hJ p =
      projectiveUnitaryPairActionHom H p.left * localSignatureSection J hJ p.right := rfl

/-- The right semidirect coordinate is the same intrinsic local signature. -/
@[simp] theorem localOperatorActionSignatureHom_semidirectProductEquiv
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (p : (ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H)
      ⋊[projectiveUnitarySignatureAction J hJ] LocalOperatorSignature) :
    localOperatorActionSignatureHom frame hframe
      (projectiveUnitarySemidirectProductEquiv frame hframe J hJ p) = p.right := by
  rw [projectiveUnitarySemidirectProductEquiv_apply, map_mul,
    localOperatorActionSignatureHom_section]
  have h := localOperatorActionSignatureHom_unitaryNonswap frame hframe
    (projectiveUnitaryPairActionEquiv H p.left)
  change localOperatorActionSignatureHom frame hframe
    (projectiveUnitaryPairActionHom H p.left) = 1 at h
  rw [h, one_mul]

theorem localOperatorActionParityHom_semidirectProductEquiv
    (frame : Fin 2 → H) (hframe : Orthonormal ℂ frame)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (p : (ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H)
      ⋊[projectiveUnitarySignatureAction J hJ] LocalOperatorSignature) :
    localOperatorActionParityHom frame hframe
      (projectiveUnitarySemidirectProductEquiv frame hframe J hJ p) =
        p.right.1 * p.right.2 := by
  rw [localOperatorActionParityHom_eq_signature_product,
    localOperatorActionSignatureHom_semidirectProductEquiv]

@[simp] theorem localSignatureSection_bits
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (b t : Bool) :
    localSignatureSection J hJ (localSignatureBit b, localSignatureBit t) =
      localSignatureElement J b t := by
  change localSignatureElement J (localSignatureBit.symm (localSignatureBit b))
    (localSignatureBit.symm (localSignatureBit t)) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem localSignatureElement_inv
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (b t : Bool) :
    (localSignatureElement J b t)⁻¹ = localSignatureElement J b t := by
  have hsq : localSignatureElement J b t * localSignatureElement J b t = 1 := by
    rw [localSignatureElement_mul J hJ]
    cases b <;> cases t <;> exact localSignatureElement_false_false J
  calc
    (localSignatureElement J b t)⁻¹ = (localSignatureElement J b t)⁻¹ *
        (localSignatureElement J b t * localSignatureElement J b t) := by rw [hsq, mul_one]
    _ = localSignatureElement J b t := by rw [inv_mul_cancel_left]

/-- The transported action is literally conjugation after its faithful
embedding into the same actual local permutation group. -/
theorem projectiveUnitarySignatureAction_image
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (q : LocalOperatorSignature) (p : ProjectiveUnitaryGroup H × ProjectiveUnitaryGroup H) :
    projectiveUnitaryPairActionHom H (projectiveUnitarySignatureAction J hJ q p) =
      localSignatureSection J hJ q * projectiveUnitaryPairActionHom H p *
        (localSignatureSection J hJ q)⁻¹ := by
  change ((projectiveUnitaryPairActionEquiv H)
    ((projectiveUnitaryPairActionEquiv H).symm
      (localSignatureAction J hJ q (projectiveUnitaryPairActionEquiv H p)))).val = _
  rw [MulEquiv.apply_symm_apply] <;> rfl

/-- The second bit exchanges the two actual PU factors. -/
theorem projectiveUnitarySignatureAction_swap
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (p q : ProjectiveUnitaryGroup H) :
    projectiveUnitarySignatureAction J hJ
      (localSignatureBit false, localSignatureBit true) (p, q) = (q, p) := by
  apply projectiveUnitaryPairActionHom_injective H
  rw [projectiveUnitarySignatureAction_image, localSignatureSection_bits,
    localSignatureElement_false_true]
  exact localRulingSwap_conjugate_projectiveUnitaryPairAction H p q

/-- The first bit conjugates both PU factors by the same antiunitary.
The two conjugations cancel, so the displayed representatives are unitary. -/
theorem projectiveUnitarySignatureAction_conjugation
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (U V : H ≃ₗᵢ[ℂ] H) :
    projectiveUnitarySignatureAction J hJ
      (localSignatureBit true, localSignatureBit false)
      (unitaryClass H U, unitaryClass H V) =
        (unitaryClass H ((J.trans U).trans J), unitaryClass H ((J.trans V).trans J)) := by
  apply projectiveUnitaryPairActionHom_injective H
  rw [projectiveUnitarySignatureAction_image, localSignatureSection_bits,
    localSignatureElement_inv J hJ, projectiveUnitaryPairActionHom_unitaryClass,
    projectiveUnitaryPairActionHom_unitaryClass]
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨p, q⟩
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy => rfl

namespace FiniteOperator

/-- The canonical action for an actual n×n block, supplied by literal
coordinate conjugation. No antiunitary is an input of this finite endpoint. -/
def localProjectiveUnitarySignatureAction (n : ℕ) :
    LocalOperatorSignature →* MulAut (ProjectiveUnitaryGroup (Hilbert n) ×
      ProjectiveUnitaryGroup (Hilbert n)) :=
  projectiveUnitarySignatureAction (EuclideanSpace.coordinateConjugation (Fin n))
    (EuclideanSpace.coordinateConjugation_involutive (Fin n))

/-- Every noncommutative finite block, with dimension2 included, has the
actual PU(n)² semidirect C₂² group. The same Equiv carries inverses. -/
def localProjectiveUnitarySemidirectProductEquiv (n : ℕ) (hn : 2 ≤ n) :
    (ProjectiveUnitaryGroup (Hilbert n) × ProjectiveUnitaryGroup (Hilbert n))
      ⋊[localProjectiveUnitarySignatureAction n] LocalOperatorSignature ≃*
        LocalOperatorActionGroup (Hilbert n) :=
  projectiveUnitarySemidirectProductEquiv
    ((EuclideanSpace.basisFun (Fin n) ℂ) ∘ Fin.castLE hn)
    ((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.comp
      (Fin.castLE hn) (Fin.castLE_injective hn))
    (EuclideanSpace.coordinateConjugation (Fin n))
    (EuclideanSpace.coordinateConjugation_involutive (Fin n))

@[simp] theorem localProjectiveUnitarySemidirectProductEquiv_inv
    (n : ℕ) (hn : 2 ≤ n)
    (p : (ProjectiveUnitaryGroup (Hilbert n) × ProjectiveUnitaryGroup (Hilbert n))
      ⋊[localProjectiveUnitarySignatureAction n] LocalOperatorSignature) :
    localProjectiveUnitarySemidirectProductEquiv n hn p⁻¹ =
      (localProjectiveUnitarySemidirectProductEquiv n hn p)⁻¹ :=
  map_inv (localProjectiveUnitarySemidirectProductEquiv n hn) p

end FiniteOperator

end MathlibAnnex.Analysis.CStarAlgebra
