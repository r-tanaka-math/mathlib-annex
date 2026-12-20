/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductMeetClosure
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorClosedPairs
import MathlibAnnex.Order.Closure.PairAdjacency

/-! # Closed pairs and the actual second-closure graph of a finite product -/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

universe u
variable {ι : Type u} [Fintype ι] [Nonempty ι]
variable (n : ι → ℕ) [∀ i, NeZero (n i)]

theorem productCoordinateMeetClosure_sameBlock_pair_of_orthogonal
    (i : ι) (p q : RayPair (n i))
    (hfst : inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0)
    (hsnd : inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0) :
    productCoordinateMeetClosure n {Sigma.mk i p,Sigma.mk i q} =
      {Sigma.mk i p,Sigma.mk i q} := by
  obtain ⟨a,ha,hp,hq⟩ :=
    NonUnitalCStarRepresentation.exists_norm_eq_one_and_norm_matrixCoefficient_eq_one_pair
      (identityRepresentation (n i)) (identity_isIrreducible (n i))
      p.1.unitRepresentative p.2.unitRepresentative q.1.unitRepresentative q.2.unitRepresentative
      p.1.norm_unitRepresentative p.2.norm_unitRepresentative
      q.1.norm_unitRepresentative q.2.norm_unitRepresentative (by simp [hfst,hsnd])
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hpair : ({p,q} : Set (RayPair (n i))) ⊆ normingProfile (n i) a := by
    intro r hr
    rcases hr with rfl | hr
    · exact hp.trans ha.symm
    · have hr' : r = q := Set.mem_singleton_iff.mp hr
      subst r
      exact hq.trans ha.symm
  have h := productCoordinateMeetClosure_block_eq_image n i {p,q}
    (by exact ⟨p,by simp⟩) a ha0 hpair
  simpa only [Set.image_pair, coordinateMeetClosure_pair_of_orthogonal (n i) p q hfst hsnd] using h

theorem infinite_productCoordinateMeetClosure_sameBlock_pair
    (i : ι) (p q : RayPair (n i)) (hpq : p ≠ q)
    (horth : ¬ (inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0)) :
    (productCoordinateMeetClosure n {Sigma.mk i p,Sigma.mk i q}).Infinite := by
  have hinf := infinite_coordinateMeetClosure_pair_of_not_orthogonal (n i) p q hpq horth
  have hinj : Function.Injective (fun r : RayPair (n i) => (⟨i, r⟩ : ProductCoordinate n)) := by
    intro r s h
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  apply (hinf.image hinj.injOn).mono
  rintro r ⟨s,hs,rfl⟩
  have h := (mem_productCoordinateMeetClosure_block_iff n i {p,q}
    (by exact ⟨p,by simp⟩) s).mpr hs
  simpa only [Set.image_pair] using h

theorem productCoordinateMeetClosure_sameBlock_pair_eq_self_iff
    (i : ι) (p q : RayPair (n i)) (hpq : p ≠ q) :
    productCoordinateMeetClosure n {Sigma.mk i p,Sigma.mk i q} =
      {Sigma.mk i p,Sigma.mk i q} ↔
        inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
        inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0 := by
  constructor
  · intro hclosed
    by_contra horth
    have hinf := infinite_productCoordinateMeetClosure_sameBlock_pair n i p q hpq horth
    rw [hclosed] at hinf
    exact hinf.not_finite ((Set.finite_singleton (⟨i, q⟩ : ProductCoordinate n)).insert ⟨i, p⟩)
  · rintro ⟨hfst,hsnd⟩
    exact productCoordinateMeetClosure_sameBlock_pair_of_orthogonal n i p q hfst hsnd

theorem productMeetGraph_adj_iff (p q : ProductCoordinate n) :
    (productCoordinateMeetClosure n).pairAdjacencyGraph.Adj p q ↔
      p ≠ q ∧ productCoordinateMeetClosure n {p,q} ≠ {p,q} := by
  rw [ClosureOperator.pairAdjacencyGraph_adj,
    ← ClosureOperator.not_isClosed_pair_iff_exists_mem_ne]
  rfl

theorem productMeetGraph_adj_sameBlock_iff (i : ι) (p q : RayPair (n i)) :
    (productCoordinateMeetClosure n).pairAdjacencyGraph.Adj (Sigma.mk i p) (Sigma.mk i q) ↔
      p ≠ q ∧ ¬ (inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
        inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0) := by
  rw [productMeetGraph_adj_iff]
  by_cases hpq : p = q
  · subst q
    simp
  · simp only [ne_eq, productCoordinateMeetClosure_sameBlock_pair_eq_self_iff n i p q hpq]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]

theorem productMeetGraph_adj_index_eq {p q : ProductCoordinate n}
    (h : (productCoordinateMeetClosure n).pairAdjacencyGraph.Adj p q) : p.1 = q.1 := by
  by_contra hpq
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  exact (productMeetGraph_adj_iff n _ _).mp h |>.2
    (productCoordinateMeetClosure_pair_of_ne n i j hpq p q)

/-- Any two points of one block are joined by at most two actual graph edges;
a scalar block contributes only the reflexive case. -/
theorem productMeetGraph_reachable_sameBlock (i : ι) (p q : RayPair (n i)) :
    (productCoordinateMeetClosure n).pairAdjacencyGraph.Reachable (Sigma.mk i p) (Sigma.mk i q) := by
  by_cases hpq : p = q
  · subst q
    exact SimpleGraph.Reachable.refl _
  by_cases horth : inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0
  · let r : RayPair (n i) := (p.1,q.2)
    have hpr : p ≠ r := by
      intro h
      have heq : p.2 = q.2 := by
        have hh := congrArg Prod.snd h
        exact hh
      have hz := horth.2
      rw [heq,inner_self_eq_one_of_norm_eq_one q.2.norm_unitRepresentative] at hz
      exact one_ne_zero hz
    have hrq : r ≠ q := by
      intro h
      have heq : p.1 = q.1 := by
        have hh := congrArg Prod.fst h
        exact hh
      have hz := horth.1
      rw [heq,inner_self_eq_one_of_norm_eq_one q.1.norm_unitRepresentative] at hz
      exact one_ne_zero hz
    have h₁ : (productCoordinateMeetClosure n).pairAdjacencyGraph.Adj
        (Sigma.mk i p) (Sigma.mk i r) := by
      apply (productMeetGraph_adj_sameBlock_iff n i p r).mpr
      refine ⟨hpr,?_⟩
      intro h
      exact one_ne_zero ((inner_self_eq_one_of_norm_eq_one p.1.norm_unitRepresentative).symm.trans h.1)
    have h₂ : (productCoordinateMeetClosure n).pairAdjacencyGraph.Adj
        (Sigma.mk i r) (Sigma.mk i q) := by
      apply (productMeetGraph_adj_sameBlock_iff n i r q).mpr
      refine ⟨hrq,?_⟩
      intro h
      exact one_ne_zero ((inner_self_eq_one_of_norm_eq_one q.2.norm_unitRepresentative).symm.trans h.2)
    exact h₁.reachable.trans h₂.reachable
  · exact ((productMeetGraph_adj_sameBlock_iff n i p q).mpr ⟨hpq,horth⟩).reachable

theorem productMeetGraph_reachable_iff (p q : ProductCoordinate n) :
    (productCoordinateMeetClosure n).pairAdjacencyGraph.Reachable p q ↔ p.1 = q.1 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h w ih => exact (productMeetGraph_adj_index_eq n h).trans ih
  · rcases p with ⟨i,p⟩
    rcases q with ⟨j,q⟩
    intro hij
    change i = j at hij
    subst j
    exact productMeetGraph_reachable_sameBlock n i p q

/-- The strict graph's actual connected-component support is the block family. -/
theorem productMeetGraph_component_support (p : ProductCoordinate n) :
    ((productCoordinateMeetClosure n).pairAdjacencyGraph.connectedComponentMk p).supp =
      {q : ProductCoordinate n | q.1 = p.1} := by
  ext q
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  change (productCoordinateMeetClosure n).pairAdjacencyGraph.Reachable q p ↔ q.1 = p.1
  exact productMeetGraph_reachable_iff n q p

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
