/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite common kernels of continuous scalar-valued linear maps

For a finite family of continuous linear functionals, inclusion of its common
kernel in another functional's kernel is equivalent to membership of that
functional in the family's linear span. The index type may be empty, and the
family need not be linearly independent.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

universe u v w

namespace ContinuousLinearMap

/-- The annihilator of the common kernel of finitely many continuous scalar-valued
linear maps is their algebraic span. No finite-dimensionality of the ambient
space is required. -/
theorem iInf_ker_le_ker_iff_mem_span
    {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type w} [Finite ι]
    (f : ι → E →L[𝕜] 𝕜) (g : E →L[𝕜] 𝕜) :
    (⨅ i, (f i).ker) ≤ g.ker ↔
      g ∈ Submodule.span 𝕜 (Set.range f) := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · intro hker
    have hspan : g.toLinearMap ∈
        Submodule.span 𝕜 (Set.range fun i => (f i).toLinearMap) :=
      _root_.mem_span_of_iInf_ker_le_ker
        (L := fun i => (f i).toLinearMap) (K := g.toLinearMap) hker
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hspan
    refine (Submodule.mem_span_range_iff_exists_fun 𝕜).mpr ⟨c, ?_⟩
    ext x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      _root_.sum_apply, _root_.smul_apply] using
      congrArg (fun q : E →ₗ[𝕜] 𝕜 => q x) hc
  · intro hspan
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hspan
    intro x hx
    have hfx : ∀ i, f i x = 0 := by
      intro i
      exact (Submodule.mem_iInf _).mp hx i
    change g x = 0
    rw [← hc, _root_.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [_root_.smul_apply, hfx i, smul_zero]

end ContinuousLinearMap
