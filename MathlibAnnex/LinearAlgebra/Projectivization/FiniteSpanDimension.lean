/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.LinearAlgebra.Projectivization.SubspaceEquiv
import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Finite-span equivalences, actual projective subspaces and chain length

A prescribed equivalence preserving finite projective spans induces an order
equivalence of all projective subspaces, using its own inverse. The longest
strict chain of nonempty projective subspaces has `finrank` terms. This
recovers finite dimension in all dimensions, including one and two, without a
transition-probability or semilinear-implementation premise.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Classical LinearAlgebra.Projectivization

universe u v w

namespace Projectivization.Subspace

variable {𝕜 : Type u} [DivisionRing 𝕜]
variable {V : Type v} [AddCommGroup V] [Module 𝕜 V]
variable {W : Type w} [AddCommGroup W] [Module 𝕜 W]

/-- The reversed incidence convention is passed explicitly to the existing
inverse-incidence provider, over the same division ring on both sides. -/
theorem finiteSpan_iff_inverse
    (e : (ℙ 𝕜 V) ≃ (ℙ 𝕜 W))
    (he : ∀ s : Set (ℙ 𝕜 V), s.Finite → ∀ p : ℙ 𝕜 V,
      e p ∈ span (e '' s) ↔ p ∈ span s) :
    ∀ s : Set (ℙ 𝕜 W), s.Finite → ∀ p : ℙ 𝕜 W,
      e.symm p ∈ span (e.symm '' s) ↔ p ∈ span s := by
  intro s hs p
  exact (finite_span_symm_iff (K := 𝕜) (L := 𝕜) e
    (fun s hs p => (he s hs p).symm) s hs p).symm

/-- The fixed provider's actual preimage, in the reversed incidence convention. -/
@[simp] theorem mem_comapOfFiniteSpan
    (e : (ℙ 𝕜 V) ≃ (ℙ 𝕜 W))
    (he : ∀ s : Set (ℙ 𝕜 V), s.Finite → ∀ p : ℙ 𝕜 V,
      e p ∈ span (e '' s) ↔ p ∈ span s)
    (S : Projectivization.Subspace 𝕜 W) (p : ℙ 𝕜 V) :
    p ∈ comapOfFiniteSpan (K := 𝕜) (L := 𝕜) e
      (fun s hs p => (he s hs p).symm) S ↔ e p ∈ S :=
  mem_comapOfFiniteSpan_iff e (fun s hs p => (he s hs p).symm) S p

/-- The fixed provider has the literal image carrier; no further span is taken. -/
@[simp] theorem coe_orderIsoOfFiniteSpan
    (e : (ℙ 𝕜 V) ≃ (ℙ 𝕜 W))
    (he : ∀ s : Set (ℙ 𝕜 V), s.Finite → ∀ p : ℙ 𝕜 V,
      e p ∈ span (e '' s) ↔ p ∈ span s)
    (S : Projectivization.Subspace 𝕜 V) :
    (orderIsoOfFiniteSpan (K := 𝕜) (L := 𝕜) e
      (fun s hs p => (he s hs p).symm) S : Set (ℙ 𝕜 W)) =
        e '' (S : Set (ℙ 𝕜 V)) :=
  coe_mapOfFiniteSpan e (fun s hs p => (he s hs p).symm) S

/-- The standard projective-subspace/submodule correspondence is retained. -/
def submoduleOrderIsoOfFiniteSpan
    (e : (ℙ 𝕜 V) ≃ (ℙ 𝕜 W))
    (he : ∀ s : Set (ℙ 𝕜 V), s.Finite → ∀ p : ℙ 𝕜 V,
      e p ∈ span (e '' s) ↔ p ∈ span s) : Submodule 𝕜 V ≃o Submodule 𝕜 W :=
  Projectivization.submoduleOrderIsoOfFiniteSpan (K := 𝕜) (L := 𝕜) e
    (fun s hs p => (he s hs p).symm)

end Projectivization.Subspace

namespace Submodule

variable {𝕜 : Type u} [DivisionRing 𝕜]
variable {V : Type v} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type w} [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]

/-- The actual finite basis flag and strict growth of rank bound the source
dimension under an order embedding of submodule lattices. -/
theorem finrank_le_of_orderEmbedding (e : Submodule 𝕜 V ↪o Submodule 𝕜 W) :
    Module.finrank 𝕜 V ≤ Module.finrank 𝕜 W := by
  let b := Module.finBasis 𝕜 V
  let f : Fin (Module.finrank 𝕜 V + 1) → Fin (Module.finrank 𝕜 W + 1) :=
    fun i => ⟨Module.finrank 𝕜 (e (b.flag i)),
      Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
  have hf : StrictMono f := by
    intro i j hij
    exact Submodule.finrank_strictMono (e.strictMono (b.flag_strictMono hij))
  have h := Fintype.card_le_of_injective f hf.injective
  simpa only [Fintype.card_fin,Nat.add_le_add_iff_right] using h

theorem finrank_eq_of_orderIso (e : Submodule 𝕜 V ≃o Submodule 𝕜 W) :
    Module.finrank 𝕜 V = Module.finrank 𝕜 W :=
  Nat.le_antisymm (finrank_le_of_orderEmbedding e.toOrderEmbedding)
    (finrank_le_of_orderEmbedding e.symm.toOrderEmbedding)

end Submodule

namespace Projectivization.Subspace

variable {𝕜 : Type u} [DivisionRing 𝕜]
variable {V : Type v} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- A strict chain of nonempty projective subspaces has at most `finrank`
terms, so the statement counts terms rather than strict inclusions. -/
theorem length_le_finrank_of_strictMono_nonempty {r : ℕ}
    (c : Fin r → Projectivization.Subspace 𝕜 V) (hc : StrictMono c)
    (hne : ∀ i, (c i : Set (ℙ 𝕜 V)).Nonempty) : r ≤ Module.finrank 𝕜 V := by
  have hpos (i : Fin r) : 0 < Module.finrank 𝕜 (submodule (c i)) := by
    have hnebot : submodule (c i) ≠ ⊥ := by
      intro hb
      obtain ⟨p,hp⟩ := hne i
      change p ∈ c i at hp
      have hrep : p.rep ∈ submodule (c i) := by
        apply (mem_submodule_iff (c i) p.rep_nonzero).mpr
        simpa only [Projectivization.mk_rep] using hp
      rw [hb,Submodule.mem_bot] at hrep
      exact p.rep_nonzero hrep
    exact Nat.pos_of_ne_zero (fun hz => hnebot (Submodule.finrank_eq_zero.mp hz))
  have hrank : StrictMono (fun i => Module.finrank 𝕜 (submodule (c i))) :=
    Submodule.finrank_strictMono.comp (submodule.strictMono.comp hc)
  let f : Fin r → Fin (Module.finrank 𝕜 V) := fun i =>
    ⟨Module.finrank 𝕜 (submodule (c i)) - 1, by
      have hp := hpos i
      have hb := Submodule.finrank_le (submodule (c i))
      omega⟩
  have hf : StrictMono f := by
    intro i j hij
    change Module.finrank 𝕜 (submodule (c i)) - 1 <
      Module.finrank 𝕜 (submodule (c j)) - 1
    have h : Module.finrank 𝕜 (submodule (c i)) <
        Module.finrank 𝕜 (submodule (c j)) := hrank hij
    have hi : 0 < Module.finrank 𝕜 (submodule (c i)) := hpos i
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective

/-- Removing the zero term from the standard basis flag attains the bound. -/
theorem exists_strictMono_nonempty_chain_finrank :
    ∃ c : Fin (Module.finrank 𝕜 V) → Projectivization.Subspace 𝕜 V,
      StrictMono c ∧ ∀ i, (c i : Set (ℙ 𝕜 V)).Nonempty := by
  let b := Module.finBasis 𝕜 V
  refine ⟨fun i => (b.flag i.succ).projectivization, ?_, ?_⟩
  · intro i j hij
    exact Submodule.projectivization.strictMono
      (b.flag_strictMono (Fin.succ_lt_succ_iff.mpr hij))
  · intro i
    refine ⟨Projectivization.mk 𝕜 (b i) (b.ne_zero i), ?_⟩
    exact b.self_mem_flag (by simp)

variable {W : Type w} [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]

/-- Finite projective span incidence determines finite dimension, including
zero-, one- and two-dimensional ambient spaces. -/
theorem finrank_eq_of_finiteSpan
    (e : (ℙ 𝕜 V) ≃ (ℙ 𝕜 W))
    (he : ∀ s : Set (ℙ 𝕜 V), s.Finite → ∀ p : ℙ 𝕜 V,
      e p ∈ span (e '' s) ↔ p ∈ span s) :
    Module.finrank 𝕜 V = Module.finrank 𝕜 W :=
  Submodule.finrank_eq_of_orderIso (submoduleOrderIsoOfFiniteSpan e he)

end Projectivization.Subspace
