/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Order.Closure
public import MathlibAnnex.Analysis.Normed.GeometricStructure.PreorderFilter

/-!
# Birkhoff-James polarity

The right polar is the existing `birkhoffJamesKernel`. Its lower-adjoint
codomain is the order dual of `Set E`; the upper adjoint is the left polar.
Their composite is the order-theoretic BJ closure operator. No symmetry of
Birkhoff-James orthogonality and no empty-set axiom are used.

The closure of the empty set is the set of vectors of zero seminorm. It is
the singleton `{0}` when the ambient space is normed.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace NormedSpace

variable (𝕜 : Type v) [RCLike 𝕜]

section Seminormed

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The left BJ polar. The right polar remains `birkhoffJamesKernel`. -/
def birkhoffJamesLeftPolar (K : Set E) : Set E :=
  {x | ∀ y ∈ K, BirkhoffJamesOrthogonal 𝕜 x y}

@[simp]
theorem mem_birkhoffJamesLeftPolar {K : Set E} {x : E} :
    x ∈ birkhoffJamesLeftPolar 𝕜 K ↔
      ∀ y ∈ K, BirkhoffJamesOrthogonal 𝕜 x y := Iff.rfl

/-- The left polar reverses inclusions, just as the existing right polar does. -/
theorem birkhoffJamesLeftPolar_antitone :
    Antitone (birkhoffJamesLeftPolar 𝕜 (E := E)) :=
  fun _ _ h _ hx y hy => hx y (h hy)

@[simp]
theorem zero_mem_birkhoffJamesLeftPolar (K : Set E) :
    (0 : E) ∈ birkhoffJamesLeftPolar 𝕜 K :=
  fun y _ => birkhoffJamesOrthogonal_zero_left (𝕜 := 𝕜) y

/-- The directed polarity equivalence; no exchange of the two BJ arguments occurs. -/
theorem subset_birkhoffJamesKernel_iff (S K : Set E) :
    K ⊆ birkhoffJamesKernel 𝕜 S ↔ S ⊆ birkhoffJamesLeftPolar 𝕜 K :=
  ⟨fun h x hx _ hy => h hy x hx, fun h y hy _ hx => h hx y hy⟩

variable (E)

/-- The right polar is the lower adjoint into the order dual of the powerset. -/
theorem birkhoffJames_galoisConnection :
    GaloisConnection
      (fun S : Set E => OrderDual.toDual (birkhoffJamesKernel 𝕜 S))
      (fun K : (Set E)ᵒᵈ => birkhoffJamesLeftPolar 𝕜 (OrderDual.ofDual K)) := by
  intro S K
  change (OrderDual.ofDual K ⊆ birkhoffJamesKernel 𝕜 S) ↔
    S ⊆ birkhoffJamesLeftPolar 𝕜 (OrderDual.ofDual K)
  exact subset_birkhoffJamesKernel_iff 𝕜 S (OrderDual.ofDual K)

/-- The BJ bipolar closure, constructed by the existing Galois API. -/
def birkhoffJamesClosure : ClosureOperator (Set E) :=
  (birkhoffJames_galoisConnection 𝕜 E).closureOperator

variable {E}

/-- The closure is left polar after right polar, in that order. -/
theorem birkhoffJamesClosure_apply (S : Set E) :
    birkhoffJamesClosure 𝕜 E S =
      birkhoffJamesLeftPolar 𝕜 (birkhoffJamesKernel 𝕜 S) := rfl

@[simp]
theorem mem_birkhoffJamesClosure {S : Set E} {x : E} :
    x ∈ birkhoffJamesClosure 𝕜 E S ↔
      ∀ y ∈ birkhoffJamesKernel 𝕜 S, BirkhoffJamesOrthogonal 𝕜 x y := Iff.rfl

/-- Extensivity is the generic closure-operator law. -/
theorem subset_birkhoffJamesClosure (S : Set E) :
    S ⊆ birkhoffJamesClosure 𝕜 E S :=
  (birkhoffJamesClosure 𝕜 E).le_closure S

/-- Monotonicity is the generic closure-operator law. -/
theorem birkhoffJamesClosure_monotone : Monotone (birkhoffJamesClosure 𝕜 E) :=
  (birkhoffJamesClosure 𝕜 E).monotone

/-- Idempotence is the generic closure-operator law. -/
@[simp]
theorem birkhoffJamesClosure_idempotent (S : Set E) :
    birkhoffJamesClosure 𝕜 E (birkhoffJamesClosure 𝕜 E S) =
      birkhoffJamesClosure 𝕜 E S :=
  (birkhoffJamesClosure 𝕜 E).idempotent S

/-- Taking the BJ closure does not change the right polar. -/
@[simp]
theorem birkhoffJamesKernel_closure (S : Set E) :
    birkhoffJamesKernel 𝕜 (birkhoffJamesClosure 𝕜 E S) =
      birkhoffJamesKernel 𝕜 S := by
  exact congrArg (fun K : (Set E)ᵒᵈ => OrderDual.ofDual K)
    ((birkhoffJames_galoisConnection 𝕜 E).l_u_l_eq_l S)

variable (E)

/-- In a seminormed space, the bottom BJ-closed set is the zero-seminorm set. -/
theorem birkhoffJamesClosure_empty_eq_norm_zero :
    birkhoffJamesClosure 𝕜 E ∅ = {x : E | ‖x‖ = 0} := by
  ext x
  change (∀ y ∈ birkhoffJamesKernel 𝕜 (∅ : Set E),
    BirkhoffJamesOrthogonal 𝕜 x y) ↔ ‖x‖ = 0
  constructor
  · intro hx
    apply (birkhoffJamesOrthogonal_self_iff_norm_eq_zero (𝕜 := 𝕜) x).mp
    exact hx x (fun y hy => False.elim hy)
  · intro hx y _
    exact birkhoffJamesOrthogonal_of_norm_eq_zero hx

end Seminormed

section Normed

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The empty-set closure is `{0}` under the norm-separation hypothesis. -/
@[simp]
theorem birkhoffJamesClosure_empty : birkhoffJamesClosure 𝕜 E ∅ = {0} := by
  rw [birkhoffJamesClosure_empty_eq_norm_zero]
  ext x
  change (‖x‖ = 0) ↔ x = 0
  exact norm_eq_zero

end Normed

end NormedSpace
