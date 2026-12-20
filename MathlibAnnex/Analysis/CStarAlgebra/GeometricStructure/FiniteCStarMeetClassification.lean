/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductMeetClassification
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteCStarIncidence

/-!
# The raw second closure classifies finite-dimensional C*-algebras

All endpoints use the actual maximal-filter carrier of the original nonunital
C*-algebra. The finite operator decomposition is constructed from that algebra,
not assumed. A prescribed second-closure equivalence supplies the block
permutation and its same inverse; the resulting algebra isomorphism proves
classification, without claiming that it realizes the prescribed filter map.
-/

set_option autoImplicit false
noncomputable section
open Set NormedSpace NormedSpace.MaximalBirkhoffJamesFilter
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v

namespace FiniteOperator

variable {ι : Type u} [Fintype ι] [Nonempty ι]
variable (n : ι → ℕ) [∀ i, NeZero (n i)]

theorem isClosureEquiv_meet_productCoordinateEquiv :
    ClosureOperator.IsClosureEquiv (productCoordinateMeetClosure n)
      (meetClosure ℂ (ProductAlgebra n)) (productCoordinateEquiv n) :=
  image_productCoordinateMeetClosure n

theorem actual_productMeetGraph_reachable_iff
    (U V : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :
    (meetClosure ℂ (ProductAlgebra n)).pairAdjacencyGraph.Reachable U V ↔
      ((productCoordinateEquiv n).symm U).1 = ((productCoordinateEquiv n).symm V).1 := by
  have h := SimpleGraph.Iso.reachable_iff
    (φ := (isClosureEquiv_meet_productCoordinateEquiv n).pairAdjacencyGraphIso)
    (u := (productCoordinateEquiv n).symm U) (v := (productCoordinateEquiv n).symm V)
  change (meetClosure ℂ (ProductAlgebra n)).pairAdjacencyGraph.Reachable
    ((productCoordinateEquiv n) ((productCoordinateEquiv n).symm U))
    ((productCoordinateEquiv n) ((productCoordinateEquiv n).symm V)) ↔ _ at h
  simpa only [Equiv.apply_symm_apply,productMeetGraph_reachable_iff] using h

theorem actual_productMeetGraph_component_support
    (U : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n)) :
    ((meetClosure ℂ (ProductAlgebra n)).pairAdjacencyGraph.connectedComponentMk U).supp =
      {V : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) |
        ((productCoordinateEquiv n).symm V).1 = ((productCoordinateEquiv n).symm U).1} := by
  ext V
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact actual_productMeetGraph_reachable_iff n V U

theorem actual_meetClosure_sameBlock_pair_eq_self_iff
    (i : ι) (p q : RayPair (n i)) (hpq : p ≠ q) :
    meetClosure ℂ (ProductAlgebra n)
        {productCoefficientFilter n ⟨i,p⟩,productCoefficientFilter n ⟨i,q⟩} =
      {productCoefficientFilter n ⟨i,p⟩,productCoefficientFilter n ⟨i,q⟩} ↔
      inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0 := by
  have h := (isClosureEquiv_meet_productCoordinateEquiv n).isClosed_image_iff
    ({Sigma.mk i p,Sigma.mk i q} : Set (ProductCoordinate n))
  change meetClosure ℂ (ProductAlgebra n)
      (productCoordinateEquiv n '' {Sigma.mk i p,Sigma.mk i q}) =
        productCoordinateEquiv n '' {Sigma.mk i p,Sigma.mk i q} ↔
      productCoordinateMeetClosure n {Sigma.mk i p,Sigma.mk i q} =
        {Sigma.mk i p,Sigma.mk i q} at h
  simpa only [Set.image_pair,productCoordinateEquiv_apply,
    productCoordinateMeetClosure_sameBlock_pair_eq_self_iff n i p q hpq] using h

theorem actual_infinite_meetClosure_sameBlock_pair
    (i : ι) (p q : RayPair (n i)) (hpq : p ≠ q)
    (horth : ¬ (inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0)) :
    (meetClosure ℂ (ProductAlgebra n)
      {productCoefficientFilter n ⟨i,p⟩,productCoefficientFilter n ⟨i,q⟩}).Infinite := by
  have h := (infinite_productCoordinateMeetClosure_sameBlock_pair n i p q hpq horth).image
    (productCoordinateEquiv n).injective.injOn
  rw [image_productCoordinateMeetClosure] at h
  simpa only [Set.image_pair,productCoordinateEquiv_apply] using h

end FiniteOperator

namespace NonUnitalCStarRepresentation

variable (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A]

/-- Actual finite projective coordinates of the original maximal-filter space. -/
def finiteCStarCoordinateEquiv :
    FiniteOperator.ProductCoordinate (finiteCStarSize A) ≃ MaximalBirkhoffJamesFilter ℂ A :=
  (FiniteOperator.productCoordinateEquiv (finiteCStarSize A)).trans
    (finiteCStarFilterEquiv (A := A)).symm

@[simp] theorem finiteCStarCoordinateEquiv_apply
    (p : FiniteOperator.ProductCoordinate (finiteCStarSize A)) :
    finiteCStarCoordinateEquiv A p = (finiteCStarFilterEquiv (A := A)).symm
      (FiniteOperator.productCoefficientFilter (finiteCStarSize A) p) := rfl

theorem isClosureEquiv_meet_finiteCStarCoordinateEquiv :
    ClosureOperator.IsClosureEquiv
      (FiniteOperator.productCoordinateMeetClosure (finiteCStarSize A))
      (meetClosure ℂ A) (finiteCStarCoordinateEquiv A) :=
  (FiniteOperator.isClosureEquiv_meet_productCoordinateEquiv (finiteCStarSize A)).trans
    (preservesClosures_finiteCStarFilterEquiv (A := A)).2.symm

/-- The actual strict second-closure graph on original maximal filters has
exactly the recovered finite operator blocks as connected components. -/
theorem finiteCStarMeetGraph_reachable_iff
    (U V : MaximalBirkhoffJamesFilter ℂ A) :
    (meetClosure ℂ A).pairAdjacencyGraph.Reachable U V ↔
      ((finiteCStarCoordinateEquiv A).symm U).1 =
        ((finiteCStarCoordinateEquiv A).symm V).1 := by
  have h := SimpleGraph.Iso.reachable_iff
    (φ := (isClosureEquiv_meet_finiteCStarCoordinateEquiv A).pairAdjacencyGraphIso)
    (u := (finiteCStarCoordinateEquiv A).symm U)
    (v := (finiteCStarCoordinateEquiv A).symm V)
  change (meetClosure ℂ A).pairAdjacencyGraph.Reachable
    ((finiteCStarCoordinateEquiv A) ((finiteCStarCoordinateEquiv A).symm U))
    ((finiteCStarCoordinateEquiv A) ((finiteCStarCoordinateEquiv A).symm V)) ↔ _ at h
  simpa only [Equiv.apply_symm_apply,FiniteOperator.productMeetGraph_reachable_iff] using h

theorem finiteCStarMeetGraph_component_support
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    ((meetClosure ℂ A).pairAdjacencyGraph.connectedComponentMk U).supp =
      {V : MaximalBirkhoffJamesFilter ℂ A |
        ((finiteCStarCoordinateEquiv A).symm V).1 =
          ((finiteCStarCoordinateEquiv A).symm U).1} := by
  ext V
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact finiteCStarMeetGraph_reachable_iff A V U

theorem finiteCStarMeetClosure_pair_of_ne
    (i j : FiniteCStarIndex A) (hij : i ≠ j)
    (p : FiniteOperator.RayPair (finiteCStarSize A i))
    (q : FiniteOperator.RayPair (finiteCStarSize A j)) :
    meetClosure ℂ A {finiteCStarCoordinateEquiv A ⟨i,p⟩,
      finiteCStarCoordinateEquiv A ⟨j,q⟩} =
      {finiteCStarCoordinateEquiv A ⟨i,p⟩,finiteCStarCoordinateEquiv A ⟨j,q⟩} := by
  have h := isClosureEquiv_meet_finiteCStarCoordinateEquiv A
    ({Sigma.mk i p,Sigma.mk j q} : Set (FiniteOperator.ProductCoordinate (finiteCStarSize A)))
  rw [FiniteOperator.productCoordinateMeetClosure_pair_of_ne
    (finiteCStarSize A) i j hij p q] at h
  simpa only [Set.image_pair] using h.symm

theorem finiteCStarMeetClosure_sameBlock_pair_eq_self_iff
    (i : FiniteCStarIndex A) (p q : FiniteOperator.RayPair (finiteCStarSize A i))
    (hpq : p ≠ q) :
    meetClosure ℂ A {finiteCStarCoordinateEquiv A ⟨i,p⟩,
      finiteCStarCoordinateEquiv A ⟨i,q⟩} =
      {finiteCStarCoordinateEquiv A ⟨i,p⟩,finiteCStarCoordinateEquiv A ⟨i,q⟩} ↔
      inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0 := by
  have h := (isClosureEquiv_meet_finiteCStarCoordinateEquiv A).isClosed_image_iff
    ({Sigma.mk i p,Sigma.mk i q} : Set (FiniteOperator.ProductCoordinate (finiteCStarSize A)))
  change meetClosure ℂ A (finiteCStarCoordinateEquiv A '' {Sigma.mk i p,Sigma.mk i q}) =
      finiteCStarCoordinateEquiv A '' {Sigma.mk i p,Sigma.mk i q} ↔
      FiniteOperator.productCoordinateMeetClosure (finiteCStarSize A)
        {Sigma.mk i p,Sigma.mk i q} = {Sigma.mk i p,Sigma.mk i q} at h
  simpa only [Set.image_pair,
    FiniteOperator.productCoordinateMeetClosure_sameBlock_pair_eq_self_iff
      (finiteCStarSize A) i p q hpq] using h

theorem infinite_finiteCStarMeetClosure_sameBlock_pair
    (i : FiniteCStarIndex A) (p q : FiniteOperator.RayPair (finiteCStarSize A i))
    (hpq : p ≠ q)
    (horth : ¬ (inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0)) :
    (meetClosure ℂ A {finiteCStarCoordinateEquiv A ⟨i,p⟩,
      finiteCStarCoordinateEquiv A ⟨i,q⟩}).Infinite := by
  have h := (FiniteOperator.infinite_productCoordinateMeetClosure_sameBlock_pair
    (finiteCStarSize A) i p q hpq horth).image (finiteCStarCoordinateEquiv A).injective.injOn
  rw [isClosureEquiv_meet_finiteCStarCoordinateEquiv A] at h
  simpa only [Set.image_pair] using h

theorem ncard_le_of_finiteCStarMeetClosed
    (i : FiniteCStarIndex A) (S : Set (MaximalBirkhoffJamesFilter ℂ A)) (hS : S.Finite)
    (hclosed : meetClosure ℂ A S = S)
    (hblock : ∀ U ∈ S, ((finiteCStarCoordinateEquiv A).symm U).1 = i) :
    S.ncard ≤ finiteCStarSize A i := by
  let e := finiteCStarCoordinateEquiv A
  have hE : FiniteOperator.productCoordinateMeetClosure (finiteCStarSize A) (e.symm '' S) =
      e.symm '' S := by
    rw [← (isClosureEquiv_meet_finiteCStarCoordinateEquiv A).symm S,hclosed]
  have hEi : ∀ p ∈ e.symm '' S, p.1 = i := by
    rintro p ⟨U,hU,rfl⟩
    exact hblock U hU
  have hc := FiniteOperator.ncard_le_of_finite_productCoordinateMeetClosed
    (finiteCStarSize A) i (e.symm '' S) (hS.image e.symm) hE hEi
  rwa [Set.ncard_image_of_injective S e.symm.injective] at hc

theorem exists_finiteCStarMeetClosed_ncard_eq (i : FiniteCStarIndex A) :
    ∃ S : Set (MaximalBirkhoffJamesFilter ℂ A), S.Finite ∧ meetClosure ℂ A S = S ∧
      (∀ U ∈ S, ((finiteCStarCoordinateEquiv A).symm U).1 = i) ∧
      S.ncard = finiteCStarSize A i := by
  obtain ⟨E,hE,hclosed,hblock,hcard⟩ :=
    FiniteOperator.exists_finite_productCoordinateMeetClosed_ncard_eq (finiteCStarSize A) i
  let e := finiteCStarCoordinateEquiv A
  refine ⟨e '' E,hE.image e,?_,?_,?_⟩
  · rw [← isClosureEquiv_meet_finiteCStarCoordinateEquiv A E,hclosed]
  · rintro U ⟨p,hp,rfl⟩
    simpa only [e, Equiv.symm_apply_apply] using hblock p hp
  · rw [Set.ncard_image_of_injective E e.injective,hcard]

/-- Cardinal upper bound stated on the actual graph component support. -/
theorem ncard_le_of_finiteCStarMeetComponent_closed
    (U : MaximalBirkhoffJamesFilter ℂ A)
    (S : Set (MaximalBirkhoffJamesFilter ℂ A)) (hS : S.Finite)
    (hclosed : meetClosure ℂ A S = S)
    (hsub : S ⊆ ((meetClosure ℂ A).pairAdjacencyGraph.connectedComponentMk U).supp) :
    S.ncard ≤ finiteCStarSize A ((finiteCStarCoordinateEquiv A).symm U).1 := by
  apply ncard_le_of_finiteCStarMeetClosed A _ S hS hclosed
  rw [finiteCStarMeetGraph_component_support] at hsub
  exact hsub

/-- The same actual component support contains a closed set attaining the
upper bound; the scalar isolated component attains one. -/
theorem exists_finiteCStarMeetComponent_closed_ncard_eq
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    ∃ S : Set (MaximalBirkhoffJamesFilter ℂ A), S.Finite ∧ meetClosure ℂ A S = S ∧
      S ⊆ ((meetClosure ℂ A).pairAdjacencyGraph.connectedComponentMk U).supp ∧
      S.ncard = finiteCStarSize A ((finiteCStarCoordinateEquiv A).symm U).1 := by
  obtain ⟨S,hS,hclosed,hblock,hcard⟩ :=
    exists_finiteCStarMeetClosed_ncard_eq A ((finiteCStarCoordinateEquiv A).symm U).1
  refine ⟨S,hS,hclosed,?_,hcard⟩
  rw [finiteCStarMeetGraph_component_support]
  exact hblock

variable {A}
variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B] [FiniteDimensional ℂ B]
variable (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
  (hh : ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) h)

/-- Conjugate the same supplied filter equivalence into the two constructed
finite models, retaining its inverse. -/
def finiteCStarMeetCoordinateEquiv :
    FiniteOperator.ProductCoordinate (finiteCStarSize A) ≃
      FiniteOperator.ProductCoordinate (finiteCStarSize B) :=
  (finiteCStarCoordinateEquiv A).trans (h.trans (finiteCStarCoordinateEquiv B).symm)

include hh in
theorem isClosureEquiv_finiteCStarMeetCoordinateEquiv :
    ClosureOperator.IsClosureEquiv
      (FiniteOperator.productCoordinateMeetClosure (finiteCStarSize A))
      (FiniteOperator.productCoordinateMeetClosure (finiteCStarSize B))
      (finiteCStarMeetCoordinateEquiv h) :=
  (isClosureEquiv_meet_finiteCStarCoordinateEquiv A).trans
    (hh.trans (isClosureEquiv_meet_finiteCStarCoordinateEquiv B).symm)

@[simp] theorem finiteCStarMeetCoordinateEquiv_symm :
    (finiteCStarMeetCoordinateEquiv h).symm = finiteCStarMeetCoordinateEquiv h.symm := by
  apply Equiv.ext
  intro p
  rfl

def finiteCStarBlockEquivOfMeetEquiv : FiniteCStarIndex A ≃ FiniteCStarIndex B :=
  FiniteOperator.productMeetBlockEquiv (finiteCStarSize A) (finiteCStarSize B)
    (finiteCStarMeetCoordinateEquiv h) (isClosureEquiv_finiteCStarMeetCoordinateEquiv h hh)

theorem finiteCStarBlockSize_eq_of_meetEquiv (i : FiniteCStarIndex A) :
    finiteCStarSize A i = finiteCStarSize B (finiteCStarBlockEquivOfMeetEquiv h hh i) :=
  FiniteOperator.size_eq_of_productMeetClosureEquiv (finiteCStarSize A) (finiteCStarSize B)
    (finiteCStarMeetCoordinateEquiv h) (isClosureEquiv_finiteCStarMeetCoordinateEquiv h hh) i

@[simp] theorem finiteCStarBlockEquivOfMeetEquiv_symm :
    (finiteCStarBlockEquivOfMeetEquiv h hh).symm =
      finiteCStarBlockEquivOfMeetEquiv h.symm hh.symm := by
  apply Equiv.ext
  intro i
  rfl

/-- Classification from the second closure under the original finite nonunital
assumptions. The constructed star equivalence proves algebra isomorphism;
it is not asserted to be a lifting of the prescribed `h`. -/
def finiteCStarStarAlgEquivOfMeetEquiv : A ≃⋆ₐ[ℂ] B :=
  ((finiteCStarModel A).trans
    (FiniteOperator.productStarAlgEquivOfMeetClosureEquiv
      (finiteCStarSize A) (finiteCStarSize B) (finiteCStarMeetCoordinateEquiv h)
      (isClosureEquiv_finiteCStarMeetCoordinateEquiv h hh))).trans (finiteCStarModel B).symm

@[simp] theorem norm_finiteCStarStarAlgEquivOfMeetEquiv (a : A) :
    ‖finiteCStarStarAlgEquivOfMeetEquiv h hh a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (finiteCStarStarAlgEquivOfMeetEquiv h hh) a

@[simp] theorem finiteCStarStarAlgEquivOfMeetEquiv_symm_apply_apply (a : A) :
    (finiteCStarStarAlgEquivOfMeetEquiv h hh).symm
      (finiteCStarStarAlgEquivOfMeetEquiv h hh a) = a :=
  (finiteCStarStarAlgEquivOfMeetEquiv h hh).symm_apply_apply a

@[simp] theorem finiteCStarStarAlgEquivOfMeetEquiv_apply_symm_apply (b : B) :
    finiteCStarStarAlgEquivOfMeetEquiv h hh
      ((finiteCStarStarAlgEquivOfMeetEquiv h hh).symm b) = b :=
  (finiteCStarStarAlgEquivOfMeetEquiv h hh).apply_symm_apply b

/-- The raw second closure is a complete invariant within the class of
nonzero finite-dimensional complex C*-algebras. -/
theorem exists_meetClosureEquiv_iff_nonempty_starAlgEquiv_of_finiteDimensional :
    (∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
      ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) h) ↔
        Nonempty (A ≃⋆ₐ[ℂ] B) := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨finiteCStarStarAlgEquivOfMeetEquiv h hh⟩
  · rintro ⟨e⟩
    exact ⟨maximalFilterEquivOfStarAlgEquiv e,
      (preservesClosures_maximalFilterEquivOfStarAlgEquiv e).2⟩

end NonUnitalCStarRepresentation

end MathlibAnnex.Analysis.CStarAlgebra
