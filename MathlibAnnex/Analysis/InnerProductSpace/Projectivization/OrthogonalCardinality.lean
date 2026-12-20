/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitRepresentative
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Set.Card

/-!
# Cardinality bounds for orthogonal finite families of actual projective pairs

This is the dimension step used after pair-closure geometry has forced
orthogonality. It does not assume or assert the missing pair-closure
classification itself.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

theorem ncard_le_finrank_of_pairwise_orthogonal_fst
    {S : Set ((ℙ ℂ H) × (ℙ ℂ H))} (hS : S.Finite)
    (horth : S.Pairwise fun p q =>
      inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0) :
    S.ncard ≤ Module.finrank ℂ H := by
  classical
  letI : Fintype S := hS.fintype
  have hON : Orthonormal ℂ (fun p : S => p.val.1.unitRepresentative) := by
    constructor
    · intro p
      exact p.val.1.norm_unitRepresentative
    · intro p q hpq
      exact horth p.property q.property (fun h => hpq (Subtype.ext h))
  simpa only [Set.fintypeCard_eq_ncard] using hON.linearIndependent.fintype_card_le_finrank

theorem ncard_le_finrank_of_pairwise_orthogonal_snd
    {S : Set ((ℙ ℂ H) × (ℙ ℂ H))} (hS : S.Finite)
    (horth : S.Pairwise fun p q =>
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0) :
    S.ncard ≤ Module.finrank ℂ H := by
  classical
  letI : Fintype S := hS.fintype
  have hON : Orthonormal ℂ (fun p : S => p.val.2.unitRepresentative) := by
    constructor
    · intro p
      exact p.val.2.norm_unitRepresentative
    · intro p q hpq
      exact horth p.property q.property (fun h => hpq (Subtype.ext h))
  simpa only [Set.fintypeCard_eq_ncard] using hON.linearIndependent.fintype_card_le_finrank

end Projectivization
