/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Basic.SetLike.Basic
public import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilter

/-!
# The carrier of maximal Birkhoff-James filters

The carrier is the subtype of the existing maximal-filter predicate. Its
`SetLike` instance uses `Subtype.val`; filters need not be proper. Elementary
properties below are adapters to the existing unbundled filter API.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace NormedSpace

/-- Maximal filters of the Birkhoff-James preorder, with their actual set carriers. -/
@[reducible] def MaximalBirkhoffJamesFilter (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Type u :=
  {U : Set E // IsMaximalBirkhoffJamesFilter 𝕜 U}

namespace MaximalBirkhoffJamesFilter

section Seminormed

variable {𝕜 : Type v} [RCLike 𝕜]
variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The single set-like interface is the existing subtype projection. -/
instance instSetLike : SetLike (MaximalBirkhoffJamesFilter 𝕜 E) E :=
  SetLike.instSubtypeSet

@[simp]
theorem coe_mk (U : Set E) (hU : IsMaximalBirkhoffJamesFilter 𝕜 U) :
    ((⟨U, hU⟩ : MaximalBirkhoffJamesFilter 𝕜 E) : Set E) = U := rfl

@[simp]
theorem mem_mk {U : Set E} {hU : IsMaximalBirkhoffJamesFilter 𝕜 U} {x : E} :
    x ∈ (⟨U, hU⟩ : MaximalBirkhoffJamesFilter 𝕜 E) ↔ x ∈ U := Iff.rfl

@[simp]
theorem mem_coe {U : MaximalBirkhoffJamesFilter 𝕜 E} {x : E} :
    x ∈ (U : Set E) ↔ x ∈ U := Iff.rfl

@[ext]
theorem ext {U V : MaximalBirkhoffJamesFilter 𝕜 E}
    (h : ∀ x : E, x ∈ U ↔ x ∈ V) : U = V :=
  Subtype.ext (Set.ext h)

/-- Recover the existing maximal-filter predicate. -/
theorem isMaximal (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    IsMaximalBirkhoffJamesFilter 𝕜 (U : Set E) := U.property

/-- Recover the existing order-filter predicate. -/
theorem isFilter (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    IsBirkhoffJamesFilter 𝕜 (U : Set E) := U.property.1

theorem nonempty (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    (U : Set E).Nonempty := U.isFilter.nonempty 𝕜

@[simp]
theorem zero_mem (U : MaximalBirkhoffJamesFilter 𝕜 E) : (0 : E) ∈ U :=
  U.isFilter.zero_mem 𝕜

theorem smul_mem (U : MaximalBirkhoffJamesFilter 𝕜 E) {x : E}
    (hx : x ∈ U) (a : 𝕜) : a • x ∈ U :=
  U.isFilter.smul_mem 𝕜 hx a

/-- Nonzero scalar multiplication preserves membership in both directions. -/
theorem smul_mem_iff (U : MaximalBirkhoffJamesFilter 𝕜 E) {a : 𝕜}
    (ha : a ≠ 0) {x : E} : a • x ∈ U ↔ x ∈ U := by
  constructor
  · intro hx
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul]
      using U.smul_mem hx a⁻¹
  · intro hx
    exact U.smul_mem hx a

/-- Inclusion between two maximal filters forces equality, already in the
seminormed setting. -/
theorem eq_of_subset {U V : MaximalBirkhoffJamesFilter 𝕜 E}
    (hUV : (U : Set E) ⊆ (V : Set E)) : U = V :=
  Subtype.ext (Set.Subset.antisymm hUV (U.property.2 V.property.1 hUV))

theorem subset_iff_eq {U V : MaximalBirkhoffJamesFilter 𝕜 E} :
    (U : Set E) ⊆ (V : Set E) ↔ U = V := by
  constructor
  · exact eq_of_subset
  · rintro rfl
    exact Set.Subset.rfl

end Seminormed

section Normed

variable {𝕜 : Type v} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- Reuse the existing nonzero-vector provider; no completeness assumption is needed. -/
theorem exists_ne_zero (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    ∃ x ∈ U, x ≠ 0 := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  exact U.isMaximal.exists_ne_zero 𝕜

end Normed

end MaximalBirkhoffJamesFilter

end NormedSpace
