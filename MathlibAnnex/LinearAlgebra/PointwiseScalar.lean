/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import MathlibAnnex.LinearAlgebra.TwoVectorCoefficients
import Mathlib.Tactic

/-!
# Additive maps which preserve every scalar line

The codomain in this file is an arbitrary vector space. No inner product,
continuity, finite dimension, or scalar-linearity of the additive map is used.
In dimension greater than one, additivity and preservation of every individual
scalar line force one constant scalar on the whole space.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace AddMonoidHom

variable {K : Type u} [Field K]
variable {E : Type v} [AddCommGroup E] [Module K E]

/-- Additivity compares the eigenvalues at two independent vectors and their
sum. The hypothesis explicitly says that each vector has an eigenvalue. -/
theorem scalar_eq_of_additive_of_not_exists_smul
    (f : E →+ E) (hf : ∀ z : E, ∃ c : K, f z = c • z)
    {x y : E} (hx : x ≠ 0) (hy : ¬ ∃ c : K, y = c • x)
    {a b : K} (hfx : f x = a • x) (hfy : f y = b • y) : a = b := by
  obtain ⟨c, hc⟩ := hf (x + y)
  have heq : a • x + b • y = c • x + c • y := by
    rw [← hfx, ← hfy, ← map_add, hc, smul_add]
  obtain ⟨ha, hb⟩ := coefficients_eq_of_not_exists_smul hx hy heq
  exact ha.trans hb.symm

/-- An additive map preserving every complex (or field) line has a single
scalar value when the vector-space rank is greater than one. In particular,
this applies to the ratio of two bijective semilinear maps, without putting an
inner-product-space instance on their domain. -/
theorem exists_eq_smul_of_forall_exists_smul [Nontrivial E]
    (f : E →+ E) (hdim : 1 < Module.rank K E)
    (hf : ∀ x : E, ∃ c : K, f x = c • x) :
    ∃ c : K, ∀ x : E, f x = c • x := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ : ∃ y : E, ¬ ∃ c : K, y = c • x := by
    by_contra! hall
    apply (not_le_of_gt hdim)
    apply (rank_le_one_iff (K := K) (V := E)).mpr
    exact ⟨x, fun z => (hall z).imp fun c hc => hc.symm⟩
  obtain ⟨a, hfx⟩ := hf x
  obtain ⟨b, hfy⟩ := hf y
  have hab : a = b := scalar_eq_of_additive_of_not_exists_smul f hf hx hy hfx hfy
  refine ⟨a, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨c, hfz⟩ := hf z
  have hca : c = a := by
    by_cases hzx : ∃ t : K, z = t • x
    · have hyz : ¬ ∃ t : K, y = t • z := by
        rintro ⟨t, ht⟩
        obtain ⟨s, hs⟩ := hzx
        exact hy ⟨t * s, by rw [ht, hs, smul_smul]⟩
      exact (scalar_eq_of_additive_of_not_exists_smul f hf hz hyz hfz hfy).trans hab.symm
    · exact (scalar_eq_of_additive_of_not_exists_smul f hf hx hzx hfx hfz).symm
  exact hfz.trans (congrArg (fun t : K => t • z) hca)

end AddMonoidHom
