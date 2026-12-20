/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Logic.Equiv.Set

/-! # The base equivalence of an equivalence preserving nonempty sigma fibers -/

set_option autoImplicit false
noncomputable section

universe u v w z

namespace Equiv

variable {ι : Type u} {κ : Type v} {α : ι → Type w} {β : κ → Type z}
  [∀ i, Nonempty (α i)] [∀ j, Nonempty (β j)]
  (e : (Σ i, α i) ≃ (Σ j, β j))

/-- Read the target base index at one source point. -/
def sigmaBaseMap (i : ι) : κ :=
  (e ⟨i, Classical.choice (inferInstance : Nonempty (α i))⟩).1

theorem sigmaBaseMap_eq_fst
    (hf : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1) (p : Σ i, α i) :
    sigmaBaseMap e p.1 = (e p).1 :=
  (hf ⟨p.1, Classical.choice (inferInstance : Nonempty (α p.1))⟩ p).2 rfl

theorem symm_fst_eq_iff
    (hf : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1)
    (p q : Σ j, β j) :
    (e.symm p).1 = (e.symm q).1 ↔ p.1 = q.1 := by
  simpa only [e.apply_symm_apply] using (hf (e.symm p) (e.symm q)).symm

theorem sigmaBaseMap_symm_apply
    (hf : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1) (i : ι) :
    sigmaBaseMap e.symm (sigmaBaseMap e i) = i := by
  let p : Σ i, α i := ⟨i, Classical.choice (inferInstance : Nonempty (α i))⟩
  let q : Σ j, β j :=
    ⟨sigmaBaseMap e i, Classical.choice (inferInstance : Nonempty (β (sigmaBaseMap e i)))⟩
  have heq : (e (e.symm q)).1 = (e p).1 := by
    rw [e.apply_symm_apply]
    rfl
  exact (hf (e.symm q) p).1 heq

/-- The original inverse induces the inverse base permutation. -/
def sigmaBaseEquiv
    (hf : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1) : ι ≃ κ where
  toFun := sigmaBaseMap e
  invFun := sigmaBaseMap e.symm
  left_inv := sigmaBaseMap_symm_apply e hf
  right_inv := sigmaBaseMap_symm_apply e.symm (symm_fst_eq_iff e hf)

@[simp] theorem sigmaBaseEquiv_fst
    (hf : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1) (p : Σ i, α i) :
    sigmaBaseEquiv e hf p.1 = (e p).1 :=
  sigmaBaseMap_eq_fst e hf p

@[simp] theorem sigmaBaseEquiv_symm
    (hf : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1) :
    (sigmaBaseEquiv e hf).symm = sigmaBaseEquiv e.symm (symm_fst_eq_iff e hf) := rfl

/-- The image is the entire target fiber, not only a containment. -/
theorem sigmaBaseEquiv_image_fiber
    (hf : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1) (i : ι) :
    e '' {p : Σ i, α i | p.1 = i} =
      {q : Σ j, β j | q.1 = sigmaBaseEquiv e hf i} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (e p).1 = sigmaBaseEquiv e hf i
    rw [← sigmaBaseEquiv_fst e hf p, hp]
  · intro hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    apply (sigmaBaseEquiv e hf).injective
    rw [sigmaBaseEquiv_fst, e.apply_symm_apply]
    exact hq

end Equiv
