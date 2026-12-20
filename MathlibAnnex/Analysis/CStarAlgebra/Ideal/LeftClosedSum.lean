/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.ClosedLeft
import MathlibAnnex.Analysis.Normed.Module.ClosedSum

/-!
# Actual sums of closed left ideals

When the algebraic sum is norm closed, the closed-left-ideal supremum
has exactly the algebraic sum carrier. A quantitative complementary
projection bound provides one useful way to verify this hypothesis.
-/

set_option autoImplicit false
open scoped NNReal
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- The sum of the underlying complex submodules is already a left ideal.
This definition uses the displayed closedness proof for its actual carrier. -/
def algebraicSum (L K : ClosedLeftIdeal A)
    (hclosed : IsClosed ((L.toSubmodule ⊔ K.toSubmodule : Submodule ℂ A) : Set A)) :
    ClosedLeftIdeal A where
  toSubmodule := L.toSubmodule ⊔ K.toSubmodule
  mul_mem_left' a b hb := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hb
    exact Submodule.mem_sup.mpr
      ⟨a * x, L.mul_mem_left a hx, a * y, K.mul_mem_left a hy, (mul_add a x y).symm⟩
  isClosed' := hclosed

@[simp]
theorem mem_algebraicSum (L K : ClosedLeftIdeal A)
    (hclosed : IsClosed ((L.toSubmodule ⊔ K.toSubmodule : Submodule ℂ A) : Set A))
    (a : A) :
    a ∈ L.algebraicSum K hclosed ↔ ∃ x ∈ L, ∃ y ∈ K, x + y = a :=
  Submodule.mem_sup

theorem algebraicSum_eq_sup (L K : ClosedLeftIdeal A)
    (hclosed : IsClosed ((L.toSubmodule ⊔ K.toSubmodule : Submodule ℂ A) : Set A)) :
    L.algebraicSum K hclosed = L ⊔ K := by
  apply le_antisymm
  · intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := (mem_algebraicSum L K hclosed a).mp ha
    exact (L ⊔ K).add_mem ((show L ≤ L ⊔ K from le_sup_left) hx)
      ((show K ≤ L ⊔ K from le_sup_right) hy)
  · apply sup_le
    · intro x hx
      exact (mem_algebraicSum L K hclosed x).mpr ⟨x, hx, 0, K.zero_mem, add_zero x⟩
    · intro y hy
      exact (mem_algebraicSum L K hclosed y).mpr ⟨0, L.zero_mem, y, hy, zero_add y⟩

/-- No norm closure remains in the carrier when the algebraic sum is closed. -/
theorem mem_sup_iff_of_isClosed (L K : ClosedLeftIdeal A)
    (hclosed : IsClosed ((L.toSubmodule ⊔ K.toSubmodule : Submodule ℂ A) : Set A))
    (a : A) :
    a ∈ L ⊔ K ↔ ∃ x ∈ L, ∃ y ∈ K, x + y = a := by
  rw [← algebraicSum_eq_sup L K hclosed]
  exact mem_algebraicSum L K hclosed a

/-- The displayed estimate makes the ideal supremum an actual direct
sum at the level of its carrier; existence is asserted without choosing
a new ambient vector-space model. -/
theorem mem_sup_iff_of_norm_add_bound (L K : ClosedLeftIdeal A)
    (C : ℝ≥0)
    (hC : ∀ (x : L.toSubmodule) (y : K.toSubmodule),
      max ‖(x : A)‖ ‖(y : A)‖ ≤ C * ‖(x : A) + (y : A)‖)
    (a : A) :
    a ∈ L ⊔ K ↔ ∃ x ∈ L, ∃ y ∈ K, x + y = a :=
  mem_sup_iff_of_isClosed L K
    (Submodule.isClosed_sup_of_norm_add_bound L.toSubmodule K.toSubmodule
      L.isClosed K.isClosed C hC) a

end MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal
