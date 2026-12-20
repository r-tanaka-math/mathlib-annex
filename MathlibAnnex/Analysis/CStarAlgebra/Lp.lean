/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.lpSpace

/-!
# Bundling the existing unital bounded-product instances

The fixed Mathlib file already supplies the nonunital C-star structure and
the normed ring structure for a bounded product with nonzero unital fibers.
This declaration combines those same existing operations into the unital
C-star class. It introduces no changed multiplication, norm, or unit.
The index type may be empty, so the resulting algebra may be zero.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace lp

universe u v
variable {ι : Type u} {A : ι → Type v}

instance instCStarAlgebra [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)] :
    CStarAlgebra (lp A ∞) where

end lp
