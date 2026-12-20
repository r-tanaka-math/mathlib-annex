/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteSizeCoordinates

/-!
# The actual finite group, split into its size fibers

The model is a product of permutational wreath groups, one for each size
actually present. Every model element is realized on the original maximal
filters. Conversely an arbitrary closure automorphism supplies the same
size-preserving block permutation and actual local actions, which are
restricted to those fibers and reassembled without replacing h or h⁻¹.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

universe u

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {ι : Type u} (n : ι → ℕ)

abbrev MatrixSizeWreathGroup :=
  ∀ k : MatrixSizeSupport n,
    PermutationWreathProduct (LocalOperatorActionGroup (Hilbert k.val)) (MatrixSizeFiber n k)

/-- The direct product acts on the literal size-indexed coordinate sum. -/
def sizeWreathCoordinateHom : MatrixSizeWreathGroup n →* Equiv.Perm (MatrixSizeCoordinate n) where
  toFun q := Equiv.sigmaCongrRight fun k =>
    PermutationWreathProduct.coordinateActionHom
      (localOperatorActionSubgroup (Hilbert k.val)).subtype (q k)
  map_one' := by
    apply Equiv.ext
    rintro ⟨k, x⟩
    change (⟨k, PermutationWreathProduct.coordinateActionHom
      (localOperatorActionSubgroup (Hilbert k.val)).subtype 1 x⟩ : MatrixSizeCoordinate n) =
        ⟨k, x⟩
    rw [map_one] <;> rfl
  map_mul' q r := by
    apply Equiv.ext
    rintro ⟨k, x⟩
    change (⟨k, PermutationWreathProduct.coordinateActionHom
      (localOperatorActionSubgroup (Hilbert k.val)).subtype (q k * r k) x⟩ :
        MatrixSizeCoordinate n) =
      ⟨k, PermutationWreathProduct.coordinateActionHom
        (localOperatorActionSubgroup (Hilbert k.val)).subtype (q k)
          (PermutationWreathProduct.coordinateActionHom
            (localOperatorActionSubgroup (Hilbert k.val)).subtype (r k) x)⟩
    rw [map_mul] <;> rfl

@[simp] theorem sizeWreathCoordinateHom_apply (q : MatrixSizeWreathGroup n)
    (k : MatrixSizeSupport n) (a : MatrixSizeFiber n k) (p : RayPair k.val) :
    sizeWreathCoordinateHom n q ⟨k, a, p⟩ =
      ⟨k, (q k).right a, ((q k).left ((q k).right a)).val p⟩ := rfl

theorem sizeWreathCoordinateHom_injective [∀ a, NeZero (n a)] :
    Function.Injective (sizeWreathCoordinateHom n) := by
  intro q r h
  funext k
  letI : NeZero k.val := matrixSizeSupport_neZero n k
  apply PermutationWreathProduct.coordinateActionHom_injective
    (localOperatorActionSubgroup (Hilbert k.val)).subtype
    (fun _ _ h => Subtype.ext h)
  apply Equiv.ext
  intro p
  have hp := congrArg (fun e : Equiv.Perm (MatrixSizeCoordinate n) => e ⟨k, p⟩) h
  change (⟨k, PermutationWreathProduct.coordinateActionHom
    (localOperatorActionSubgroup (Hilbert k.val)).subtype (q k) p⟩ :
      MatrixSizeCoordinate n) =
    ⟨k, PermutationWreathProduct.coordinateActionHom
      (localOperatorActionSubgroup (Hilbert k.val)).subtype (r k) p⟩ at hp
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hp

/-- The reassembled permutation of the original component indices. -/
def sizeWreathBlockEquiv (q : MatrixSizeWreathGroup n) : Equiv.Perm ι :=
  (matrixSizeIndexEquiv n).trans
    ((Equiv.sigmaCongrRight fun k => (q k).right).trans (matrixSizeIndexEquiv n).symm)

@[simp] theorem sizeWreathBlockEquiv_apply (q : MatrixSizeWreathGroup n) (a : ι) :
    sizeWreathBlockEquiv n q a =
      ((q ⟨n a, ⟨a, rfl⟩⟩).right ⟨a, rfl⟩).val := rfl

theorem sizeWreathBlockEquiv_size (q : MatrixSizeWreathGroup n) (a : ι) :
    n (sizeWreathBlockEquiv n q a) = n a :=
  ((q ⟨n a, ⟨a, rfl⟩⟩).right ⟨a, rfl⟩).property

def sizeWreathLocalData (q : MatrixSizeWreathGroup n) (a : ι) :
    LocalOperatorImplementation (Hilbert (n a)) (Hilbert (n (sizeWreathBlockEquiv n q a))) :=
  castImplementation rfl (sizeWreathBlockEquiv_size n q a).symm
    (Classical.choose
      ((q ⟨n a, ⟨a, rfl⟩⟩).left ((q ⟨n a, ⟨a, rfl⟩⟩).right ⟨a, rfl⟩)).property)

theorem rayAction_sizeWreathLocalData (q : MatrixSizeWreathGroup n)
    (a : ι) (p : RayPair (n a)) :
    (sizeWreathLocalData n q a).rayAction p =
      rayPairCast (sizeWreathBlockEquiv_size n q a).symm
        (((q ⟨n a, ⟨a, rfl⟩⟩).left
          ((q ⟨n a, ⟨a, rfl⟩⟩).right ⟨a, rfl⟩)).val p) := by
  rw [sizeWreathLocalData, rayAction_castImplementation]
  have hd := Classical.choose_spec
    ((q ⟨n a, ⟨a, rfl⟩⟩).left ((q ⟨n a, ⟨a, rfl⟩⟩).right ⟨a, rfl⟩)).property
  rw [hd] <;> rfl

section ActualGroup

variable [Fintype ι] [Nonempty ι] [∀ a, NeZero (n a)]

/-- The same direct-product action transported to the original full MF carrier. -/
def sizeWreathFilterPermutationHom : MatrixSizeWreathGroup n →*
    Equiv.Perm (MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :=
  MonoidHom.comp (matrixSizeFilterEquiv n).symm.permCongrHom (sizeWreathCoordinateHom n)

theorem sizeWreathFilterPermutationHom_apply (q : MatrixSizeWreathGroup n)
    (a : ι) (p : RayPair (n a)) :
    sizeWreathFilterPermutationHom n q (productCoefficientFilter n ⟨a, p⟩) =
      productCoefficientFilter n ⟨sizeWreathBlockEquiv n q a,
        rayPairCast (sizeWreathBlockEquiv_size n q a).symm
          (((q ⟨n a, ⟨a, rfl⟩⟩).left
            ((q ⟨n a, ⟨a, rfl⟩⟩).right ⟨a, rfl⟩)).val p)⟩ := by
  change (matrixSizeFilterEquiv n).symm
    (sizeWreathCoordinateHom n q
      (matrixSizeFilterEquiv n (productCoefficientFilter n ⟨a, p⟩))) = _
  rw [matrixSizeFilterEquiv_coefficient] <;> rfl

@[simp] theorem sizeWreathFilterPermutationHom_sizeCoefficient
    (q : MatrixSizeWreathGroup n)
    (k : MatrixSizeSupport n) (a : MatrixSizeFiber n k) (p : RayPair k.val) :
    sizeWreathFilterPermutationHom n q (sizeCoefficientFilter n k a p) =
      sizeCoefficientFilter n k ((q k).right a) (((q k).left ((q k).right a)).val p) := by
  change (matrixSizeFilterEquiv n).symm
    (sizeWreathCoordinateHom n q
      (matrixSizeFilterEquiv n (sizeCoefficientFilter n k a p))) = _
  rw [matrixSizeFilterEquiv_sizeCoefficientFilter] <;> rfl

/-- The reassembled permutation is exactly an existing actual product
action, so both raw closures are preserved on all subsets. -/
theorem sizeWreathFilterPermutationHom_eq_productFilterAction (q : MatrixSizeWreathGroup n) :
    sizeWreathFilterPermutationHom n q =
      productFilterAction n n (sizeWreathBlockEquiv n q) (sizeWreathLocalData n q) := by
  apply Equiv.ext
  intro F
  obtain ⟨⟨a, p⟩, rfl⟩ := (productCoordinateEquiv n).surjective F
  change sizeWreathFilterPermutationHom n q (productCoefficientFilter n ⟨a, p⟩) =
    productFilterAction n n (sizeWreathBlockEquiv n q) (sizeWreathLocalData n q)
      (productCoefficientFilter n ⟨a, p⟩)
  rw [sizeWreathFilterPermutationHom_apply, productFilterAction_apply,
    rayAction_sizeWreathLocalData]

theorem sizeWreathFilterPermutationHom_preservesClosures (q : MatrixSizeWreathGroup n) :
    PreservesClosures (sizeWreathFilterPermutationHom n q) := by
  rw [sizeWreathFilterPermutationHom_eq_productFilterAction]
  exact productFilterAction_preservesClosures n n _ _

def sizeWreathActionHom : MatrixSizeWreathGroup n →* ClosureAutomorphism (ProductAlgebra n) where
  toFun q := ⟨sizeWreathFilterPermutationHom n q,
    sizeWreathFilterPermutationHom_preservesClosures n q⟩
  map_one' := Subtype.ext (sizeWreathFilterPermutationHom n).map_one
  map_mul' q r := Subtype.ext ((sizeWreathFilterPermutationHom n).map_mul q r)

theorem sizeWreathActionHom_injective : Function.Injective (sizeWreathActionHom n) := by
  intro q r h
  apply sizeWreathCoordinateHom_injective n
  apply (matrixSizeFilterEquiv n).symm.permCongrHom.injective
  exact congrArg Subtype.val h

/-- Restrict supplied actual product data to the literal size fibers. This
function is only used after the original-h theorem has proved the data exists. -/
def productDataSizeWreath (s : Equiv.Perm ι) (hs : ∀ a, n (s a) = n a)
    (d : ∀ a, LocalOperatorImplementation (Hilbert (n a)) (Hilbert (n (s a)))) :
    MatrixSizeWreathGroup n := fun k =>
  let e := matrixSizeBlockEquiv n s hs k
  ⟨fun b => LocalOperatorImplementation.actionElement (Hilbert k.val)
    (castImplementation (e.symm b).property
      ((hs (e.symm b).val).trans (e.symm b).property) (d (e.symm b).val)), e⟩

theorem productDataSizeWreath_left_at_image
    (s : Equiv.Perm ι) (hs : ∀ a, n (s a) = n a)
    (d : ∀ a, LocalOperatorImplementation (Hilbert (n a)) (Hilbert (n (s a))))
    (k : MatrixSizeSupport n) (a : MatrixSizeFiber n k) :
    (productDataSizeWreath n s hs d k).left
        ((productDataSizeWreath n s hs d k).right a) =
      LocalOperatorImplementation.actionElement (Hilbert k.val)
        (castImplementation a.property ((hs a.val).trans a.property) (d a.val)) := by
  exact congrArg (fun x : MatrixSizeFiber n k =>
    LocalOperatorImplementation.actionElement (Hilbert k.val)
      (castImplementation x.property ((hs x.val).trans x.property) (d x.val)))
    ((matrixSizeBlockEquiv n s hs k).symm_apply_apply a)

/-- Exact reassembly of the same product action, including every coefficient
point in every size fiber. -/
theorem sizeWreathFilterPermutationHom_productData
    (s : Equiv.Perm ι) (hs : ∀ a, n (s a) = n a)
    (d : ∀ a, LocalOperatorImplementation (Hilbert (n a)) (Hilbert (n (s a)))) :
    sizeWreathFilterPermutationHom n (productDataSizeWreath n s hs d) =
      productFilterAction n n s d := by
  apply Equiv.ext
  intro F
  obtain ⟨⟨k, a, p⟩, rfl⟩ := (matrixSizeFilterEquiv n).symm.surjective F
  change sizeWreathFilterPermutationHom n (productDataSizeWreath n s hs d)
    (sizeCoefficientFilter n k a p) = productFilterAction n n s d (sizeCoefficientFilter n k a p)
  rw [sizeWreathFilterPermutationHom_sizeCoefficient, productDataSizeWreath_left_at_image]
  change sizeCoefficientFilter n k (matrixSizeBlockEquiv n s hs k a)
    ((castImplementation a.property ((hs a.val).trans a.property) (d a.val)).rayAction p) = _
  refine (sizeCoefficientFilter_castImplementation n k a
    (matrixSizeBlockEquiv n s hs k a) (d a.val) p).trans ?_
  rw [sizeCoefficientFilter_eq, productFilterAction_apply]
  <;> rfl

/-- Every arbitrary actual automorphism is recovered, by first extracting
its original-h data and then grouping the same data by intrinsic size. -/
theorem sizeWreathActionHom_surjective : Function.Surjective (sizeWreathActionHom n) := by
  intro h
  obtain ⟨s, d, hd, hsize⟩ := exists_eq_productFilterAction_of_preservesClosures n n h.val h.property
  let hs : ∀ a, n (s a) = n a := fun a => (hsize a).symm
  refine ⟨productDataSizeWreath n s hs d, Subtype.ext ?_⟩
  change sizeWreathFilterPermutationHom n (productDataSizeWreath n s hs d) = h.val
  rw [sizeWreathFilterPermutationHom_productData, ← hd]

/-- Full size-wise wreath/product classification on the existing carrier. -/
def finiteProductSizeWreathEquiv : MatrixSizeWreathGroup n ≃*
    ClosureAutomorphism (ProductAlgebra n) :=
  MulEquiv.ofBijective (sizeWreathActionHom n)
    ⟨sizeWreathActionHom_injective n, sizeWreathActionHom_surjective n⟩

@[simp] theorem finiteProductSizeWreathEquiv_inv (q : MatrixSizeWreathGroup n) :
    finiteProductSizeWreathEquiv n q⁻¹ = (finiteProductSizeWreathEquiv n q)⁻¹ :=
  map_inv (finiteProductSizeWreathEquiv n) q

end ActualGroup

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
