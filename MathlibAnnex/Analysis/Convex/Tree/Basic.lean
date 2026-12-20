/-
New Lean proofs following Exact Mathematics with AI, FPP expository note,
version 1 (2026-10-16), §§4, 7 and 8.2. No upstream Lean proofs are ported.
See the repository LICENSE for Apache-2.0 terms.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Finite levels and probability weights on an unordered tree

A probability distribution on each parent fiber determines the path weights.
Summing over descendants works for every additive family. Applying this first
to the weights, then to weighted vectors, gives both conditional identities.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace MathlibAnnex.ConvexTree

universe u

/-- An unordered rooted tree with finite levels and nonnegative transition probabilities.
The fiber of a parent may contain children of probability zero. -/
structure FiniteLevelTree where
  ι : ℕ → Type u
  [finiteLevel : ∀ n, Fintype (ι n)]
  [levelNonempty : ∀ n, Nonempty (ι n)]
  [rootUnique : Subsingleton (ι 0)]
  parent : ∀ n, ι (n + 1) → ι n
  α : ∀ n, ι (n + 1) → ℝ
  α_nonneg : ∀ n v, 0 ≤ α n v
  sum_α : ∀ n (a : ι n), ∑ v with parent n v = a, α n v = 1

attribute [instance] FiniteLevelTree.finiteLevel FiniteLevelTree.levelNonempty
  FiniteLevelTree.rootUnique

variable (T : FiniteLevelTree)

/-- Children, with no order on the fiber. -/
def children {n : ℕ} (a : T.ι n) : Finset (T.ι (n + 1)) :=
  Finset.univ.filter fun v => T.parent n v = a

@[simp] theorem mem_children {n : ℕ} {a : T.ι n} {v : T.ι (n + 1)} :
    v ∈ children T a ↔ T.parent n v = a := by
  simp [children]

theorem parent_surjective (n : ℕ) : Function.Surjective (T.parent n) := by
  intro a
  by_contra h
  have hem : children T a = ∅ := by
    ext v
    simp [show T.parent n v ≠ a from fun hv => h ⟨v, hv⟩]
  have hs : ∑ v ∈ children T a, T.α n v = 1 := T.sum_α n a
  simp [hem] at hs

/-- A path weight includes all the transitions from the root through the given vertex. -/
def pathWeight : ∀ n, T.ι n → ℝ
  | 0, _ => 1
  | n + 1, v => pathWeight n (T.parent n v) * T.α n v

@[simp] theorem pathWeight_zero (v : T.ι 0) : pathWeight T 0 v = 1 := rfl

theorem pathWeight_succ (n : ℕ) (v : T.ι (n + 1)) :
    pathWeight T (n + 1) v = pathWeight T n (T.parent n v) * T.α n v := rfl

theorem pathWeight_nonneg (n : ℕ) (v : T.ι n) : 0 ≤ pathWeight T n v := by
  induction n with
  | zero => simp
  | succ n ih => exact mul_nonneg (ih _) (T.α_nonneg n v)

theorem pathWeight_eq_zero_of_parent {n : ℕ} {v : T.ι (n + 1)}
    (h : pathWeight T n (T.parent n v) = 0) : pathWeight T (n + 1) v = 0 := by
  rw [pathWeight_succ, h, zero_mul]

theorem sum_pathWeight_children {n : ℕ} (a : T.ι n) :
    ∑ v ∈ children T a, pathWeight T (n + 1) v = pathWeight T n a := by
  calc
    _ = ∑ v ∈ children T a, pathWeight T n a * T.α n v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [pathWeight_succ, (mem_children T).mp hv]
    _ = _ := by
      rw [← Finset.mul_sum, show ∑ v ∈ children T a, T.α n v = 1 from T.sum_α n a,
        mul_one]

theorem sum_pathWeight (n : ℕ) : ∑ v, pathWeight T n v = 1 := by
  induction n with
  | zero =>
    let _ : Unique (T.ι 0) := uniqueOfSubsingleton (Classical.arbitrary _)
    rw [Fintype.sum_unique, pathWeight_zero]
  | succ n ih =>
    rw [← Finset.sum_fiberwise Finset.univ (T.parent n)]
    exact (Finset.sum_congr rfl fun a _ => sum_pathWeight_children T a).trans ih

theorem pathWeight_le_one (n : ℕ) (v : T.ι n) : pathWeight T n v ≤ 1 := by
  rw [← sum_pathWeight T n]
  exact Finset.single_le_sum (fun w _ => pathWeight_nonneg T n w) (Finset.mem_univ v)

/-- The ancestor at level `k`, including the vertex itself when `k = n`. -/
def ancestor {k n : ℕ} (h : k ≤ n) : T.ι n → T.ι k :=
  Nat.leRecOn (C := fun m => T.ι m → T.ι k) h
    (fun {m} a v => a (T.parent m v)) id

@[simp] theorem ancestor_self {k : ℕ} (v : T.ι k) : ancestor T le_rfl v = v := by
  unfold ancestor
  rw [Nat.leRecOn_self]
  rfl

theorem ancestor_succ {k n : ℕ} (h : k ≤ n) (v : T.ι (n + 1)) :
    ancestor T (Nat.le.step h) v = ancestor T h (T.parent n v) := by
  unfold ancestor
  rw [Nat.leRecOn_succ h]

/-- Descendants at a specified later level. -/
def descendants {k n : ℕ} (h : k ≤ n) (a : T.ι k) : Finset (T.ι n) :=
  Finset.univ.filter fun v => ancestor T h v = a

@[simp] theorem mem_descendants {k n : ℕ} {h : k ≤ n} {a : T.ι k} {v : T.ι n} :
    v ∈ descendants T h a ↔ ancestor T h v = a := by
  simp [descendants]

/-- An additive family telescopes on each descendant fiber. -/
theorem sum_descendants_eq {E : Type*} [AddCommMonoid E] (b : ∀ n, T.ι n → E)
    (hb : ∀ n (a : T.ι n), ∑ v ∈ children T a, b (n + 1) v = b n a)
    {k n : ℕ} (h : k ≤ n) (a : T.ι k) :
    ∑ v ∈ descendants T h a, b n v = b k a := by
  induction n, h using Nat.le_induction with
  | base =>
    have hs : descendants T le_rfl a = {a} := by ext; simp
    rw [hs, Finset.sum_singleton]
  | succ n h ih =>
    have hs : descendants T (Nat.le.step h) a =
        Finset.univ.filter (fun v => T.parent n v ∈ descendants T h a) := by
      ext v
      simp only [mem_descendants, ancestor_succ T h, Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [hs, ← Finset.sum_fiberwise_eq_sum_filter Finset.univ (descendants T h a)
      (T.parent n)]
    exact (Finset.sum_congr rfl fun w _ => hb n w).trans ih

theorem sum_pathWeight_descendants {k n : ℕ} (h : k ≤ n) (a : T.ι k) :
    ∑ v ∈ descendants T h a, pathWeight T n v = pathWeight T k a :=
  sum_descendants_eq T (pathWeight T) (fun _ => sum_pathWeight_children T) h a

theorem pathWeight_le_ancestor {k n : ℕ} (h : k ≤ n) (v : T.ι n) :
    pathWeight T n v ≤ pathWeight T k (ancestor T h v) := by
  rw [← sum_pathWeight_descendants T h]
  exact Finset.single_le_sum (fun w _ => pathWeight_nonneg T n w)
    ((mem_descendants T).mpr rfl)

theorem pathWeight_ancestor_pos {k n : ℕ} (h : k ≤ n) {v : T.ι n}
    (hv : 0 < pathWeight T n v) : 0 < pathWeight T k (ancestor T h v) :=
  hv.trans_le (pathWeight_le_ancestor T h v)

theorem sum_relativeWeight_descendants {k n : ℕ} (h : k ≤ n) {a : T.ι k}
    (ha : 0 < pathWeight T k a) :
    ∑ v ∈ descendants T h a, pathWeight T n v / pathWeight T k a = 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_pathWeight_descendants, mul_inv_cancel₀ ha.ne']

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Exact transition identities imply the unnormalized identities even at zero-weight nodes. -/
theorem sum_weighted_descendants (d : ∀ n, T.ι n → X)
    (hd : ∀ n (a : T.ι n), d n a = ∑ v ∈ children T a, T.α n v • d (n + 1) v)
    {k n : ℕ} (h : k ≤ n) (a : T.ι k) :
    ∑ v ∈ descendants T h a, pathWeight T n v • d n v = pathWeight T k a • d k a := by
  apply sum_descendants_eq T (fun m w => pathWeight T m w • d m w) _ h a
  intro m w
  rw [hd m w, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [pathWeight_succ, (mem_children T).mp hv, mul_smul]

/-- Conditional barycenter at every later level, normalized only by the fixed parent weight. -/
theorem descendant_barycenter (d : ∀ n, T.ι n → X)
    (hd : ∀ n (a : T.ι n), d n a = ∑ v ∈ children T a, T.α n v • d (n + 1) v)
    {k n : ℕ} (h : k ≤ n) {a : T.ι k} (ha : 0 < pathWeight T k a) :
    d k a = ∑ v ∈ descendants T h a, (pathWeight T n v / pathWeight T k a) • d n v := by
  simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum,
    sum_weighted_descendants T d hd h a, inv_smul_smul₀ ha.ne']

end MathlibAnnex.ConvexTree
