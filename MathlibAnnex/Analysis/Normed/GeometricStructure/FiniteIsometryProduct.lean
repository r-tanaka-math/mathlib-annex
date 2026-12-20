/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Logic.Equiv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Permuted finite products of semilinear isometric equivalences

The product norm is the actual finite sup norm. The equivalence includes its
literal inverse and permits independent universes for the source and target
index and fiber types. A common scalar homomorphism is needed only when a
complex-linear or conjugate-linear product is requested; arbitrary real-linear
local isometries can always be assembled with scalar field `ℝ`.
-/

set_option autoImplicit false
noncomputable section

universe r i j u v

namespace LinearIsometryEquiv

variable {𝕜 : Type r} [NormedField 𝕜]
  {σ σ' : 𝕜 →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {ι : Type i} {κ : Type j} [Fintype ι] [Fintype κ]
  {E : ι → Type u} {F : κ → Type v}
  [∀ a, NormedAddCommGroup (E a)] [∀ b, NormedAddCommGroup (F b)]
  [∀ a, NormedSpace 𝕜 (E a)] [∀ b, NormedSpace 𝕜 (F b)]

/-- Assemble the local maps and the specified block permutation. -/
def piCongrFinite (s : ι ≃ κ) (U : ∀ a, E a ≃ₛₗᵢ[σ] F (s a)) :
    (∀ a, E a) ≃ₛₗᵢ[σ] (∀ b, F b) where
  toLinearEquiv :=
    { toEquiv := s.piCongr (fun a => (U a).toEquiv)
      map_add' x y := by
        funext b
        obtain ⟨a, rfl⟩ := s.surjective b
        simp only [show ∀ (e : (∀ i, E i) ≃ (∀ j, F j)), e.toFun = ⇑e from fun _ => rfl,
          Equiv.piCongr_apply_apply, show ∀ j, ⇑(U j).toEquiv = ⇑(U j) from fun _ => rfl, Pi.add_apply, map_add]
      map_smul' c x := by
        funext b
        obtain ⟨a, rfl⟩ := s.surjective b
        simp only [show ∀ (e : (∀ i, E i) ≃ (∀ j, F j)), e.toFun = ⇑e from fun _ => rfl,
          Equiv.piCongr_apply_apply, show ∀ j, ⇑(U j).toEquiv = ⇑(U j) from fun _ => rfl, Pi.smul_apply, map_smulₛₗ] }
  norm_map' x := by
    change ‖s.piCongr (fun a => (U a).toEquiv) x‖ = ‖x‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
      intro b
      obtain ⟨a, rfl⟩ := s.surjective b
      simpa only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(U j).toEquiv = ⇑(U j) from fun _ => rfl, (U a).norm_map] using norm_le_pi_norm x a
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro a
      have h := norm_le_pi_norm (s.piCongr (fun a => (U a).toEquiv) x) (s a)
      simpa only [Equiv.piCongr_apply_apply, show ∀ j, ⇑(U j).toEquiv = ⇑(U j) from fun _ => rfl, (U a).norm_map] using h

@[simp] theorem piCongrFinite_apply (s : ι ≃ κ)
    (U : ∀ a, E a ≃ₛₗᵢ[σ] F (s a)) (x : ∀ a, E a) (a : ι) :
    piCongrFinite s U x (s a) = U a (x a) :=
  Equiv.piCongr_apply_apply s (fun a => (U a).toEquiv) x a

@[simp] theorem piCongrFinite_symm_apply (s : ι ≃ κ)
    (U : ∀ a, E a ≃ₛₗᵢ[σ] F (s a)) (y : ∀ b, F b) (a : ι) :
    (piCongrFinite s U).symm y a = (U a).symm (y (s a)) := rfl

/-- The same specified component index is used in the global map and inverse. -/
theorem piCongrFinite_component_eq_zero_iff (s : ι ≃ κ)
    (U : ∀ a, E a ≃ₛₗᵢ[σ] F (s a)) (x : ∀ a, E a) (a : ι) :
    piCongrFinite s U x (s a) = 0 ↔ x a = 0 := by
  rw [piCongrFinite_apply]
  exact (U a).map_eq_zero_iff

end LinearIsometryEquiv
