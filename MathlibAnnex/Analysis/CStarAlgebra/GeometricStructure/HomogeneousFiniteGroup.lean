/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteClosureAutomorphism
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalSemidirectProduct
import MathlibAnnex.GroupTheory.PermutationWreathProduct

/-!
# The actual group on a finite family of equal matrix blocks

Every element of the actual simultaneous closure-automorphism group occurs
in this wreath action. Surjectivity uses the arbitrary-h local supplier;
it is not restricted to maps initially presented by local data. Size one
leaves exactly the symmetric group. For size at least two the same local
PU² semidirect C₂² equivalence supplies the full local group, including2.
-/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter Projectivization

variable (ι : Type u) [Fintype ι] [Nonempty ι]

section PositiveSize

variable (n : ℕ) [NeZero n]

def wreathLocalData (p : PermutationWreathProduct (LocalOperatorActionGroup (Hilbert n)) ι)
    (a : ι) : LocalOperatorImplementation (Hilbert n) (Hilbert n) :=
  Classical.choose (p.left (p.right a)).property

/-- The base function is indexed by the target block, as in the natural
permutational wreath group law. -/
def wreathFilterAction
    (p : PermutationWreathProduct (LocalOperatorActionGroup (Hilbert n)) ι) :
    ClosureAutomorphism (ProductAlgebra (fun _ : ι => n)) :=
  ⟨productFilterAction (fun _ : ι => n) (fun _ : ι => n) p.right (wreathLocalData ι n p),
    productFilterAction_preservesClosures (fun _ : ι => n) (fun _ : ι => n)
      p.right (wreathLocalData ι n p)⟩

@[simp] theorem wreathFilterAction_apply
    (p : PermutationWreathProduct (LocalOperatorActionGroup (Hilbert n)) ι)
    (a : ι) (q : RayPair n) :
    (wreathFilterAction ι n p).val (productCoefficientFilter (fun _ : ι => n) ⟨a, q⟩) =
      productCoefficientFilter (fun _ : ι => n) ⟨p.right a, (p.left (p.right a)).val q⟩ := by
  change productFilterAction (fun _ : ι => n) (fun _ : ι => n)
    p.right (wreathLocalData ι n p) _ = _
  rw [productFilterAction_apply]
  have hd : (wreathLocalData ι n p a).rayAction = (p.left (p.right a)).val :=
    Classical.choose_spec (p.left (p.right a)).property
  rw [hd]

/-- The action is a homomorphism into the original all-subsets two-closure
automorphism group, with its existing composition law. -/
def homogeneousWreathActionHom :
    PermutationWreathProduct (LocalOperatorActionGroup (Hilbert n)) ι →*
      ClosureAutomorphism (ProductAlgebra (fun _ : ι => n)) where
  toFun := wreathFilterAction ι n
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro F
    obtain ⟨⟨a, q⟩, rfl⟩ := productCoefficientFilter_surjective (fun _ : ι => n) F
    exact wreathFilterAction_apply ι n 1 a q
  map_mul' p q := by
    apply Subtype.ext
    apply Equiv.ext
    intro F
    obtain ⟨⟨a, r⟩, rfl⟩ := productCoefficientFilter_surjective (fun _ : ι => n) F
    have hl : (p * q).left (p.right (q.right a)) =
        p.left (p.right (q.right a)) * q.left (q.right a) := by
      rw [PermutationWreathProduct.mul_left_apply, p.right.symm_apply_apply]
    have hr := congrArg (fun i : ι =>
      productCoefficientFilter (fun _ : ι => n) ⟨i, ((p * q).left i).val r⟩)
      (PermutationWreathProduct.mul_right_apply p q a)
    have hm (x y : LocalOperatorActionGroup (Hilbert n)) :
        (x * y).val r = x.val (y.val r) := rfl
    have hv := (congrArg (fun k : LocalOperatorActionGroup (Hilbert n) => k.val r) hl).trans
      (hm (p.left (p.right (q.right a))) (q.left (q.right a)))
    have hs := congrArg (fun t : RayPair n =>
      productCoefficientFilter (fun _ : ι => n) ⟨p.right (q.right a), t⟩) hv
    have hmul (x y : ClosureAutomorphism (ProductAlgebra (fun _ : ι => n)))
        (U : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra (fun _ : ι => n))) :
        (x * y).val U = x.val (y.val U) := rfl
    have hpq := wreathFilterAction_apply ι n (p * q) a r
    have hq := congrArg (wreathFilterAction ι n p).val (wreathFilterAction_apply ι n q a r)
    have hp := wreathFilterAction_apply ι n p (q.right a) ((q.left (q.right a)).val r)
    have hc := hmul (wreathFilterAction ι n p) (wreathFilterAction ι n q)
      (productCoefficientFilter (fun _ : ι => n) ⟨a, r⟩)
    exact hpq.trans (hr.trans (hs.trans (hc.trans (hq.trans hp)).symm))

theorem homogeneousWreathActionHom_injective :
    Function.Injective (homogeneousWreathActionHom ι n) := by
  intro p q hpq
  have hvalue (F : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra (fun _ : ι => n))) :
      (wreathFilterAction ι n p).val F = (wreathFilterAction ι n q).val F :=
    congrArg (fun h : ClosureAutomorphism (ProductAlgebra (fun _ : ι => n)) => h.val F) hpq
  have hright : p.right = q.right := by
    apply Equiv.ext
    intro a
    have h := hvalue (productCoefficientFilter (fun _ : ι => n)
      ⟨a, productBlockAnchor (fun _ : ι => n) a⟩)
    simp only [wreathFilterAction_apply] at h
    exact congrArg Sigma.fst (productCoefficientFilter_injective (fun _ : ι => n) h)
  refine SemidirectProduct.ext ?_ hright
  funext b
  apply Subtype.ext
  apply Equiv.ext
  intro r
  have h := hvalue (productCoefficientFilter (fun _ : ι => n) ⟨p.right.symm b, r⟩)
  simp only [wreathFilterAction_apply] at h
  have hh := congrArg (fun z : ProductCoordinate (fun _ : ι => n) => z.2)
    (productCoefficientFilter_injective (fun _ : ι => n) h)
  simpa only [hright, Equiv.apply_symm_apply] using hh

/-- Crucially, the input is an arbitrary actual automorphism. Its local
data is recovered from the whole components by the earlier original-h theorem. -/
theorem homogeneousWreathActionHom_surjective :
    Function.Surjective (homogeneousWreathActionHom ι n) := by
  intro h
  obtain ⟨s, d, hd, -⟩ := exists_eq_productFilterAction_of_preservesClosures
    (fun _ : ι => n) (fun _ : ι => n) h.val h.property
  let p : PermutationWreathProduct (LocalOperatorActionGroup (Hilbert n)) ι :=
    ⟨fun b => LocalOperatorImplementation.actionElement (Hilbert n) (d (s.symm b)), s⟩
  refine ⟨p, Subtype.ext ?_⟩
  apply Equiv.ext
  intro F
  obtain ⟨⟨a, q⟩, rfl⟩ := (productCoordinateEquiv (fun _ : ι => n)).surjective F
  change (wreathFilterAction ι n p).val
    (productCoefficientFilter (fun _ : ι => n) ⟨a, q⟩) =
      h.val (productCoefficientFilter (fun _ : ι => n) ⟨a, q⟩)
  rw [wreathFilterAction_apply, hd, productFilterAction_apply]
  simp only [p, Equiv.symm_apply_apply] <;> rfl

/-- Complete actual group classification for a homogeneous finite family. -/
def homogeneousWreathEquiv :
    PermutationWreathProduct (LocalOperatorActionGroup (Hilbert n)) ι ≃*
      ClosureAutomorphism (ProductAlgebra (fun _ : ι => n)) :=
  MulEquiv.ofBijective (homogeneousWreathActionHom ι n)
    ⟨homogeneousWreathActionHom_injective ι n, homogeneousWreathActionHom_surjective ι n⟩

@[simp] theorem homogeneousWreathEquiv_apply
    (p : PermutationWreathProduct (LocalOperatorActionGroup (Hilbert n)) ι)
    (a : ι) (q : RayPair n) :
    (homogeneousWreathEquiv ι n p).val
      (productCoefficientFilter (fun _ : ι => n) ⟨a, q⟩) =
        productCoefficientFilter (fun _ : ι => n) ⟨p.right a, (p.left (p.right a)).val q⟩ :=
  wreathFilterAction_apply ι n p a q

end PositiveSize

/-- Scalar components contribute the symmetric group, with no hidden
nontrivial local factor or scalar parity requirement. -/
def scalarProductClosureAutomorphismEquiv :
    ClosureAutomorphism (ProductAlgebra (fun _ : ι => 1)) ≃* Equiv.Perm ι := by
  letI : Subsingleton (ℙ ℂ (Hilbert 1)) := subsingleton_ray_Hilbert_one
  letI : Subsingleton (LocalOperatorActionGroup (Hilbert 1)) :=
    ⟨fun g k => Subtype.ext (Equiv.ext fun p => Subsingleton.elim _ _)⟩
  exact (homogeneousWreathEquiv ι 1).symm.trans PermutationWreathProduct.rightMulEquiv

/-- The local PU² semidirect C₂² description is inserted into every actual
block before the same block permutations act. No dimension3 restriction. -/
def homogeneousProjectiveUnitaryWreathEquiv (n : ℕ) (hn : 2 ≤ n) :
    PermutationWreathProduct
      ((ProjectiveUnitaryGroup (Hilbert n) × ProjectiveUnitaryGroup (Hilbert n))
        ⋊[localProjectiveUnitarySignatureAction n] LocalOperatorSignature) ι ≃*
      ClosureAutomorphism (ProductAlgebra (fun _ : ι => n)) := by
  letI : NeZero n := ⟨by omega⟩
  exact (PermutationWreathProduct.congr (localProjectiveUnitarySemidirectProductEquiv n hn)).trans
    (homogeneousWreathEquiv ι n)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
