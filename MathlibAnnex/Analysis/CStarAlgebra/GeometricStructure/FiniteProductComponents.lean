/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CyclicFilterComponents

/-!
# Recovering the block permutation from the actual first closure

Every block family is one whole existing `Related` component.  The permutation
below is extracted from the given map and its actual inverse, using a single
anchor in each block.  Neither a permutation nor a family-image hypothesis is
an input to the extraction theorem.  Scalar blocks remain singleton components.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

universe i j

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {ι : Type i} [Fintype ι] (n : ι → ℕ) [∀ a, NeZero (n a)]

/-- The existing coefficient family of coordinate evaluation, with no new carrier. -/
abbrev productCoefficientFamily (a : ι) :
    Set (MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :=
  coefficientMaximalBirkhoffJamesFilterFamily (evaluationRepresentation n a)
    (evaluation_isIrreducible n a)

theorem mem_productCoefficientFamily_iff (a : ι)
    (U : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :
    U ∈ productCoefficientFamily n a ↔
      ∃ p : RayPair (n a), productCoefficientFilter n ⟨a, p⟩ = U := by
  constructor
  · intro hU
    obtain ⟨p, hp⟩ := (coefficientFilterProjectivizationEquiv
      (evaluationRepresentation n a) (evaluation_isIrreducible n a)).surjective ⟨U, hU⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  · rintro ⟨p, rfl⟩
    exact (coefficientFilterProjectivizationEquiv (evaluationRepresentation n a)
      (evaluation_isIrreducible n a) p).property

@[simp] theorem productCoefficientFilter_mem_family (a : ι) (p : RayPair (n a)) :
    productCoefficientFilter n ⟨a, p⟩ ∈ productCoefficientFamily n a :=
  (mem_productCoefficientFamily_iff n a _).2 ⟨p, rfl⟩

@[simp] theorem productCoefficientFilter_mem_family_iff (a b : ι) (p : RayPair (n b)) :
    productCoefficientFilter n ⟨b, p⟩ ∈ productCoefficientFamily n a ↔ b = a := by
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := (mem_productCoefficientFamily_iff n a _).1 hp
    exact (congrArg Sigma.fst ((productCoefficientFilter_injective n) hq)).symm
  · rintro rfl
    exact productCoefficientFilter_mem_family n b p

theorem productCoefficientFamily_nonempty (a : ι) :
    (productCoefficientFamily n a).Nonempty :=
  coefficientMaximalBirkhoffJamesFilterFamily_nonempty
    (evaluationRepresentation n a) (evaluation_isIrreducible n a)

theorem disjoint_productCoefficientFamily (a b : ι) (hab : a ≠ b) :
    Disjoint (productCoefficientFamily n a) (productCoefficientFamily n b) := by
  rw [Set.disjoint_left]
  intro U hUa hUb
  obtain ⟨p, rfl⟩ := (mem_productCoefficientFamily_iff n a U).1 hUa
  exact hab ((productCoefficientFilter_mem_family_iff n b a p).1 hUb)

theorem productCoefficientFamily_injective : Function.Injective (productCoefficientFamily n) := by
  intro a b hab
  obtain ⟨U, hU⟩ := productCoefficientFamily_nonempty n a
  obtain ⟨p, rfl⟩ := (mem_productCoefficientFamily_iff n a U).1 hU
  exact (productCoefficientFilter_mem_family_iff n b a p).1
    (hab ▸ productCoefficientFilter_mem_family n a p)

/-- A unit anchor is chosen only to evaluate the component image. -/
def productBlockAnchor (a : ι) : RayPair (n a) :=
  Classical.choice (inferInstance : Nonempty (RayPair (n a)))

variable [Nonempty ι]

private theorem productAlgebra_nontrivial : Nontrivial (ProductAlgebra n) := by
  classical
  let a : ι := Classical.choice (inferInstance : Nonempty ι)
  refine ⟨⟨0, Pi.single a (1 : Algebra (n a)), ?_⟩⟩
  intro h
  have ha := congrFun h a
  exact zero_ne_one (by simpa only [Pi.zero_apply, Pi.single_eq_same] using ha)

attribute [local instance] productAlgebra_nontrivial

/-- The component is the whole evaluation family, even in size one. -/
theorem component_productCoefficientFilter_eq_family (a : ι) (p : RayPair (n a)) :
    (joinClosureSpace ℂ (ProductAlgebra n)).component
      (productCoefficientFilter n ⟨a, p⟩) = productCoefficientFamily n a := by
  exact component_coefficientMaximalBirkhoffJamesFilter_eq_family
    (evaluationRepresentation n a) (evaluation_isIrreducible n a)
    p.1.unitRepresentative p.2.unitRepresentative
    p.1.norm_unitRepresentative p.2.norm_unitRepresentative

variable {κ : Type j} [Fintype κ] [Nonempty κ]
  (m : ι → ℕ) [∀ a, NeZero (m a)]
  (k : κ → ℕ) [∀ b, NeZero (k b)]
  (h : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra m) ≃
    MaximalBirkhoffJamesFilter ℂ (ProductAlgebra k))

/-- The target block is read from the image of a source anchor. -/
def productBlockMap (a : ι) : κ :=
  ((productCoordinateEquiv k).symm
    (h (productCoefficientFilter m ⟨a, productBlockAnchor m a⟩))).1

theorem image_productCoefficientFamily
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h)
    (a : ι) :
    h '' productCoefficientFamily m a =
      productCoefficientFamily k (productBlockMap m k h a) := by
  let p := productBlockAnchor m a
  let q := (productCoordinateEquiv k).symm (h (productCoefficientFilter m ⟨a, p⟩))
  have hq : h (productCoefficientFilter m ⟨a, p⟩) = productCoefficientFilter k q :=
    ((productCoordinateEquiv k).apply_symm_apply _).symm
  let e : ClosureSpace.Homeomorph (joinClosureSpace ℂ (ProductAlgebra m))
      (joinClosureSpace ℂ (ProductAlgebra k)) :=
    ClosureSpace.Homeomorph.ofImageClosure _ _ h hj
  have hc := e.toFiniteHomeomorph.image_component (productCoefficientFilter m ⟨a, p⟩)
  change h '' (joinClosureSpace ℂ (ProductAlgebra m)).component
      (productCoefficientFilter m ⟨a, p⟩) =
    (joinClosureSpace ℂ (ProductAlgebra k)).component
      (h (productCoefficientFilter m ⟨a, p⟩)) at hc
  rw [component_productCoefficientFilter_eq_family, hq,
    component_productCoefficientFilter_eq_family] at hc
  exact hc

/-- The image block is independent of the ray pair used as anchor. -/
theorem productBlockMap_eq_coordinate_index
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h)
    (a : ι) (p : RayPair (m a)) :
    ((productCoordinateEquiv k).symm (h (productCoefficientFilter m ⟨a, p⟩))).1 =
      productBlockMap m k h a := by
  let q := (productCoordinateEquiv k).symm (h (productCoefficientFilter m ⟨a, p⟩))
  have hq : productCoefficientFilter k q = h (productCoefficientFilter m ⟨a, p⟩) :=
    (productCoordinateEquiv k).apply_symm_apply _
  apply (productCoefficientFilter_mem_family_iff k _ q.1 q.2).1
  rw [hq, ← image_productCoefficientFamily m k h hj a]
  exact ⟨_, productCoefficientFilter_mem_family m a p, rfl⟩

theorem productBlockMap_symm_apply
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h)
    (a : ι) :
    productBlockMap k m h.symm (productBlockMap m k h a) = a := by
  let p := productBlockAnchor m a
  let q := (productCoordinateEquiv k).symm (h (productCoefficientFilter m ⟨a, p⟩))
  have hq : productCoefficientFilter k q = h (productCoefficientFilter m ⟨a, p⟩) :=
    (productCoordinateEquiv k).apply_symm_apply _
  have hb := productBlockMap_eq_coordinate_index k m h.symm hj.symm q.1 q.2
  rw [hq, h.symm_apply_apply] at hb
  have hp : (productCoordinateEquiv m).symm (productCoefficientFilter m ⟨a, p⟩) =
      ⟨a, p⟩ := (productCoordinateEquiv m).symm_apply_apply ⟨a, p⟩
  rw [hp] at hb
  exact hb.symm

/-- The extracted permutation uses the same inverse ambient map. -/
def productBlockEquiv
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h) : ι ≃ κ where
  toFun := productBlockMap m k h
  invFun := productBlockMap k m h.symm
  left_inv := productBlockMap_symm_apply m k h hj
  right_inv := productBlockMap_symm_apply k m h.symm hj.symm

@[simp] theorem productBlockEquiv_apply
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h) (a : ι) :
    productBlockEquiv m k h hj a = productBlockMap m k h a := rfl

@[simp] theorem productBlockEquiv_symm
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h) :
    (productBlockEquiv m k h hj).symm = productBlockEquiv k m h.symm hj.symm := rfl

/-- Exact family equality for the extracted permutation. -/
theorem image_productCoefficientFamily_blockEquiv
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h) (a : ι) :
    h '' productCoefficientFamily m a =
      productCoefficientFamily k (productBlockEquiv m k h hj a) :=
  image_productCoefficientFamily m k h hj a

/-- Any permutation realizing the same whole family images is this one. -/
theorem productBlockEquiv_eq_of_image_family
    (hj : ClosureOperator.IsClosureEquiv
      (joinClosure ℂ (ProductAlgebra m)) (joinClosure ℂ (ProductAlgebra k)) h)
    (s : ι ≃ κ)
    (hs : ∀ a, h '' productCoefficientFamily m a = productCoefficientFamily k (s a)) :
    productBlockEquiv m k h hj = s := by
  apply Equiv.ext
  intro a
  apply productCoefficientFamily_injective k
  exact (image_productCoefficientFamily_blockEquiv m k h hj a).symm.trans (hs a)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
