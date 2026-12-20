/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductClosedPairs
import MathlibAnnex.Logic.Equiv.SigmaComponents

/-!
# Reconstructing finite operator blocks from the raw second closure

The finite closed subsets of one actual graph component have cardinal at
most the block size, and this bound is attained. Consequently every given
raw second-closure equivalence determines a block permutation preserving
sizes. Its inverse permutation is induced by that same equivalence's inverse.
No first-closure preservation is assumed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open Set
open scoped Classical LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

universe u v
variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
variable (n : ι → ℕ) (m : κ → ℕ) [∀ i, NeZero (n i)] [∀ j, NeZero (m j)]

theorem ncard_le_of_finite_productCoordinateMeetClosed_block
    (i : ι) (E : Set (RayPair (n i))) (hE : E.Finite)
    (hclosed : productCoordinateMeetClosure n (Sigma.mk i '' E) = Sigma.mk i '' E) :
    E.ncard ≤ n i := by
  by_cases hne : E.Nonempty
  · have hinj : Function.Injective (fun r : RayPair (n i) => (⟨i, r⟩ : ProductCoordinate n)) := by
      intro p q h
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
    have hlocal : coordinateMeetClosure (n i) E = E := by
      apply Set.Subset.antisymm
      · intro p hp
        have hpi := (mem_productCoordinateMeetClosure_block_iff n i E hne p).mpr hp
        rw [hclosed] at hpi
        obtain ⟨q,hq,hqp⟩ := hpi
        exact hinj hqp ▸ hq
      · exact (coordinateMeetClosure (n i)).le_closure E
    exact ncard_le_of_finite_coordinateMeetClosed (n i) E hE hlocal
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A finite closed set contained in one actual second-graph component has
cardinal at most the corresponding block size. -/
theorem ncard_le_of_finite_productCoordinateMeetClosed
    (i : ι) (S : Set (ProductCoordinate n)) (hS : S.Finite)
    (hclosed : productCoordinateMeetClosure n S = S)
    (hblock : ∀ p ∈ S, p.1 = i) : S.ncard ≤ n i := by
  let E : Set (RayPair (n i)) := (fun r : RayPair (n i) => (⟨i, r⟩ : ProductCoordinate n)) ⁻¹' S
  have hinj : Function.Injective (fun r : RayPair (n i) => (⟨i, r⟩ : ProductCoordinate n)) := by
    intro p q h
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  have hE : E.Finite := Set.Finite.preimage hinj.injOn hS
  have himage : (fun r : RayPair (n i) => (⟨i, r⟩ : ProductCoordinate n)) '' E = S := by
    apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    rintro ⟨j,p⟩ hp
    have hj : j = i := hblock ⟨j,p⟩ hp
    subst j
    exact ⟨p,hp,rfl⟩
  rw [← himage, Set.ncard_image_of_injective E hinj]
  apply ncard_le_of_finite_productCoordinateMeetClosed_block n i E hE
  rwa [himage]

/-- The upper bound is attained inside each block, including a scalar block. -/
theorem exists_finite_productCoordinateMeetClosed_ncard_eq (i : ι) :
    ∃ S : Set (ProductCoordinate n), S.Finite ∧
      productCoordinateMeetClosure n S = S ∧
      (∀ p ∈ S, p.1 = i) ∧ S.ncard = n i := by
  let E : Set (RayPair (n i)) := Set.range (coordinateBasisPair (n i))
  have hE : E.Nonempty := ⟨coordinateBasisPair (n i) 0,⟨0,rfl⟩⟩
  have hlocal : coordinateMeetClosure (n i) E = E := by
    simpa only [E,Set.image_univ] using
      coordinateMeetClosure_coordinateBasisPair_image (n i) Set.univ Set.univ_nonempty
  have hcommon : E ⊆ normingProfile (n i) (1 : Algebra (n i)) := by
    rintro p ⟨j,rfl⟩
    exact (mem_normingProfile_one_iff (n i) _).mpr rfl
  have hclosed := productCoordinateMeetClosure_block_eq_image n i E hE
    (1 : Algebra (n i)) one_ne_zero hcommon
  refine ⟨(fun r : RayPair (n i) => (⟨i, r⟩ : ProductCoordinate n)) '' E,(Set.finite_range _).image _,?_,?_,?_⟩
  · simpa only [hlocal] using hclosed
  · rintro p ⟨q,hq,rfl⟩
    rfl
  · have hinj : Function.Injective (fun r : RayPair (n i) => (⟨i, r⟩ : ProductCoordinate n)) := by
      intro p q h
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
    rw [Set.ncard_image_of_injective E hinj]
    simpa only [E,Nat.card_fin] using
      Set.ncard_range_of_injective (coordinateBasisPair_injective (n i))

variable (e : ProductCoordinate n ≃ ProductCoordinate m)
  (he : ClosureOperator.IsClosureEquiv
    (productCoordinateMeetClosure n) (productCoordinateMeetClosure m) e)

include he in
theorem fst_eq_iff_of_productMeetClosureEquiv (p q : ProductCoordinate n) :
    (e p).1 = (e q).1 ↔ p.1 = q.1 := by
  rw [← productMeetGraph_reachable_iff m (e p) (e q),
    ← productMeetGraph_reachable_iff n p q]
  exact SimpleGraph.Iso.reachable_iff (φ := he.pairAdjacencyGraphIso)

/-- The block permutation read from the given raw second-closure equivalence. -/
def productMeetBlockEquiv : ι ≃ κ :=
  Equiv.sigmaBaseEquiv e (fst_eq_iff_of_productMeetClosureEquiv n m e he)

@[simp] theorem productMeetBlockEquiv_fst (p : ProductCoordinate n) :
    productMeetBlockEquiv n m e he p.1 = (e p).1 :=
  Equiv.sigmaBaseEquiv_fst e (fst_eq_iff_of_productMeetClosureEquiv n m e he) p

@[simp] theorem productMeetBlockEquiv_symm :
    (productMeetBlockEquiv n m e he).symm =
      productMeetBlockEquiv m n e.symm he.symm := rfl

theorem productMeetBlockEquiv_image_fiber (i : ι) :
    e '' {p : ProductCoordinate n | p.1 = i} =
      {q : ProductCoordinate m | q.1 = productMeetBlockEquiv n m e he i} :=
  Equiv.sigmaBaseEquiv_image_fiber e (fst_eq_iff_of_productMeetClosureEquiv n m e he) i

theorem size_le_of_productMeetClosureEquiv (i : ι) :
    n i ≤ m (productMeetBlockEquiv n m e he i) := by
  obtain ⟨S,hS,hclosed,hblock,hcard⟩ :=
    exists_finite_productCoordinateMeetClosed_ncard_eq n i
  have htarget : productCoordinateMeetClosure m (e '' S) = e '' S := by
    rw [← he S,hclosed]
  have htargetblock : ∀ q ∈ e '' S, q.1 = productMeetBlockEquiv n m e he i := by
    rintro q ⟨p,hp,rfl⟩
    rw [← productMeetBlockEquiv_fst n m e he p,hblock p hp]
  have hbound := ncard_le_of_finite_productCoordinateMeetClosed m
    (productMeetBlockEquiv n m e he i) (e '' S) (hS.image e) htarget htargetblock
  rwa [Set.ncard_image_of_injective S e.injective,hcard] at hbound

/-- Block sizes are recovered solely from finite closed subsets of actual
second-graph components. -/
theorem size_eq_of_productMeetClosureEquiv (i : ι) :
    n i = m (productMeetBlockEquiv n m e he i) := by
  apply Nat.le_antisymm (size_le_of_productMeetClosureEquiv n m e he i)
  have h := size_le_of_productMeetClosureEquiv m n e.symm he.symm
    (productMeetBlockEquiv n m e he i)
  rwa [← productMeetBlockEquiv_symm,Equiv.symm_apply_apply] at h

/-- Equality of dimensions gives the literal equality-transport star
equivalence of the chosen standard operator spaces. -/
def algebraSizeStarAlgEquiv {r s : ℕ} (h : r = s) : Algebra r ≃⋆ₐ[ℂ] Algebra s := by
  subst s
  exact StarAlgEquiv.refl ℂ (Algebra r)

/-- Reindex whole products and identify equal-size full operator algebras. -/
def productStarAlgEquivOfSizes (ρ : ι ≃ κ) (hs : ∀ i, n i = m (ρ i)) :
    ProductAlgebra n ≃⋆ₐ[ℂ] ProductAlgebra m := by
  let E : ∀ i, Algebra (n i) ≃⋆ₐ[ℂ] Algebra (m (ρ i)) := fun i => algebraSizeStarAlgEquiv (hs i)
  let f : ProductAlgebra n ≃ ProductAlgebra m :=
    (Equiv.piCongrRight (fun i => (E i).toEquiv)).trans
      (Equiv.piCongrLeft (fun j => Algebra (m j)) ρ)
  have hf (a : ProductAlgebra n) (i : ι) : f a (ρ i) = E i (a i) := by
    simp [f] <;> rfl
  refine { toEquiv := f
           map_add' := ?madd
           map_mul' := ?mmul
           map_smul' := ?msmul
           map_star' := ?mstar }
  case madd =>
    intro a b
    funext j
    obtain ⟨i,rfl⟩ := ρ.surjective j
    change f (a + b) (ρ i) = (f a + f b) (ρ i)
    simpa only [hf,Pi.add_apply] using! map_add (E i) (a i) (b i)
  case mmul =>
    intro a b
    funext j
    obtain ⟨i,rfl⟩ := ρ.surjective j
    change f (a * b) (ρ i) = (f a * f b) (ρ i)
    simpa only [hf,Pi.mul_apply] using! map_mul (E i) (a i) (b i)
  case msmul =>
    intro c a
    funext j
    obtain ⟨i,rfl⟩ := ρ.surjective j
    change f (c • a) (ρ i) = (c • f a) (ρ i)
    simpa only [hf,Pi.smul_apply] using! map_smul (E i) c (a i)
  case mstar =>
    intro a
    funext j
    obtain ⟨i,rfl⟩ := ρ.surjective j
    change f (star a) (ρ i) = star (f a) (ρ i)
    simpa only [hf,Pi.star_apply] using! map_star (E i) (a i)

/-- A second-closure equivalence supplies an algebra isomorphism. This
isomorphism need not induce the prescribed map on individual filters. -/
def productStarAlgEquivOfMeetClosureEquiv : ProductAlgebra n ≃⋆ₐ[ℂ] ProductAlgebra m :=
  productStarAlgEquivOfSizes n m (productMeetBlockEquiv n m e he)
    (size_eq_of_productMeetClosureEquiv n m e he)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
