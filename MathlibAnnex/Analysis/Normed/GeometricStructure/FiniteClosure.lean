/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.Normed.GeometricStructure.Basic
public import MathlibAnnex.Analysis.Normed.Module.DualKernelFinite

/-!
# Finite geometric-structure closure and spans of functionals

For actual geometric-structure points with specified functional-kernel values,
membership in the closure of a finite range is equivalent to membership in the
span of the corresponding continuous functionals. The kernel representations
are explicit hypotheses; no such representation is imposed on arbitrary
geometric-structure points. Empty and dependent families are included.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace NormedSpace

/-- A finite family of geometric-structure points with specified functional
kernels has its closure described by the span of those functionals. -/
theorem mem_geometricStructureClosure_range_iff_mem_span
    (𝕜 : Type v) [RCLike 𝕜]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type w} [Finite ι]
    (I : ι → GeometricStructureSpace 𝕜 E)
    (J : GeometricStructureSpace 𝕜 E)
    (f : ι → StrongDual 𝕜 E) (g : StrongDual 𝕜 E)
    (hI : ∀ i, (I i).val = ((f i).ker : Set E))
    (hJ : J.val = (g.ker : Set E)) :
    J ∈ (geometricStructureClosure 𝕜 E).closure (Set.range I) ↔
      g ∈ Submodule.span 𝕜 (Set.range f) := by
  rw [← ContinuousLinearMap.iInf_ker_le_ker_iff_mem_span f g,
    geometricStructureClosure_closure]
  change (∀ x : E,
    (∀ K : GeometricStructureSpace 𝕜 E, K ∈ Set.range I → x ∈ K.val) →
      x ∈ J.val) ↔ (⨅ i, (f i).ker) ≤ g.ker
  constructor
  · intro h x hx
    have hxJ : x ∈ J.val := h x (by
      rintro K ⟨i, rfl⟩
      rw [hI i]
      exact (Submodule.mem_iInf _).mp hx i)
    rwa [hJ] at hxJ
  · intro h x hx
    rw [hJ]
    apply h
    apply (Submodule.mem_iInf _).mpr
    intro i
    change x ∈ ((f i).ker : Set E)
    rw [← hI i]
    exact hx (I i) ⟨i, rfl⟩

end NormedSpace
