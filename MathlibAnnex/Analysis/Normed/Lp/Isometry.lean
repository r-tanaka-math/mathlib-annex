/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Isometric reindexing of dependent bounded families

This is the actual `lp E ∞` carrier.  Its proof of boundedness uses the given
fiber norm equalities, and the inverse uses the same index equivalence and
same fiber inverses.  Empty index types and different index/fiber universes
are included.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace LinearIsometryEquiv

universe u v w z

variable {ι : Type u} {κ : Type v} {E : ι → Type w} {F : κ → Type z}
  [∀ i, NormedAddCommGroup (E i)] [∀ j, NormedAddCommGroup (F j)]
  [∀ i, NormedSpace ℂ (E i)] [∀ j, NormedSpace ℂ (F j)]

/-- Reindex and apply the given isometries coordinatewise on genuine bounded
families.  The actual inverse at `i` is `(L i).symm (y (e i))`. -/
def lpInftyCongr (e : ι ≃ κ) (L : ∀ i, E i ≃ₗᵢ[ℂ] F (e i)) :
    lp E ∞ ≃ₗᵢ[ℂ] lp F ∞ where
  toLinearEquiv :=
    { toFun := fun x =>
        ⟨e.piCongr (fun i => (L i).toEquiv) x, by
          apply memℓp_infty
          refine ⟨‖x‖, ?_⟩
          rintro _ ⟨j, rfl⟩
          obtain ⟨i, rfl⟩ := e.surjective j
          simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, (L i).norm_map]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero x i⟩
      invFun := fun y =>
        ⟨fun i => (L i).symm (y (e i)), by
          apply memℓp_infty
          refine ⟨‖y‖, ?_⟩
          rintro _ ⟨i, rfl⟩
          simp only [(L i).symm.norm_map]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero y (e i)⟩
      left_inv := by
        intro x
        apply lp.ext
        funext i
        change (L i).symm ((e.piCongr (fun i => (L i).toEquiv) x) (e i)) = x i
        simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, (L i).symm_apply_apply]
      right_inv := by
        intro y
        apply lp.ext
        funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        change (e.piCongr (fun i => (L i).toEquiv)
          (fun i => (L i).symm (y (e i)))) (e i) = y (e i)
        simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, (L i).apply_symm_apply]
      map_add' := by
        intro x y
        apply lp.ext
        funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        change (e.piCongr (fun i => (L i).toEquiv) (x + y)) (e i) =
          (e.piCongr (fun i => (L i).toEquiv) x) (e i) +
            (e.piCongr (fun i => (L i).toEquiv) y) (e i)
        simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := by
        intro c x
        apply lp.ext
        funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        change (e.piCongr (fun i => (L i).toEquiv) (c • x)) (e i) =
          c • (e.piCongr (fun i => (L i).toEquiv) x) (e i)
        simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, lp.coeFn_smul, Pi.smul_apply, map_smul] }
  norm_map' x := by
    apply le_antisymm
    · apply lp.norm_le_of_forall_le (norm_nonneg x)
      intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      change ‖(e.piCongr (fun i => (L i).toEquiv) x) (e i)‖ ≤ ‖x‖
      simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, (L i).norm_map]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x i
    · apply lp.norm_le_of_forall_le (norm_nonneg _)
      intro i
      have hi := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (⟨e.piCongr (fun i => (L i).toEquiv) x, by
          apply memℓp_infty
          refine ⟨‖x‖, ?_⟩
          rintro _ ⟨j, rfl⟩
          obtain ⟨k, rfl⟩ := e.surjective j
          simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, (L k).norm_map]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k⟩ : lp F ∞) (e i)
      change ‖(e.piCongr (fun i => (L i).toEquiv) x) (e i)‖ ≤ _ at hi
      simp only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(L j).toEquiv = ⇑(L j) from fun _ => rfl, (L i).norm_map] at hi
      exact hi

/-- Forward coordinate values at the actual permuted component. -/
@[simp] theorem lpInftyCongr_apply_apply (e : ι ≃ κ)
    (L : ∀ i, E i ≃ₗᵢ[ℂ] F (e i)) (x : lp E ∞) (i : ι) :
    lpInftyCongr e L x (e i) = L i (x i) :=
  Equiv.piCongr_apply_apply _ _ _ _

/-- Inverse coordinate values, with the same fiber inverses. -/
@[simp] theorem lpInftyCongr_symm_apply (e : ι ≃ κ)
    (L : ∀ i, E i ≃ₗᵢ[ℂ] F (e i)) (y : lp F ∞) (i : ι) :
    (lpInftyCongr e L).symm y i = (L i).symm (y (e i)) := rfl

end LinearIsometryEquiv
