/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterLifting

/-!
# Zero profiles of maximal-filter right kernels

The kernel zero profile of a vector consists of the actual maximal filters
whose right Birkhoff–James kernels contain that vector. These profiles are
closed under the raw join closure. A specified closure equivalence carries
such a profile to a closed family, and each specified point outside that
family has a witness in the intersection of its kernels.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace NormedSpace.MaximalBirkhoffJamesFilter

/-- The maximal filters whose actual right kernels contain the given vector. -/
def kernelZeroProfile (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (a : E) :
    Set (MaximalBirkhoffJamesFilter 𝕜 E) :=
  {U | a ∈ birkhoffJamesKernel 𝕜 (U : Set E)}

/-- Membership in the profile is membership in the same actual right kernel. -/
@[simp]
theorem mem_kernelZeroProfile (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {a : E} {U : MaximalBirkhoffJamesFilter 𝕜 E} :
    U ∈ kernelZeroProfile 𝕜 E a ↔ a ∈ birkhoffJamesKernel 𝕜 (U : Set E) :=
  Iff.rfl

/-- Zero belongs to every right kernel, also in a seminormed or zero space. -/
@[simp]
theorem kernelZeroProfile_zero (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    kernelZeroProfile 𝕜 E 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro U
  exact (mem_kernelZeroProfile 𝕜 E).2 (zero_mem_birkhoffJamesKernel 𝕜 (U : Set E))

/-- In a normed space, the whole profile characterizes zero without a
nontriviality assumption. -/
theorem kernelZeroProfile_eq_univ_iff (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : E) :
    kernelZeroProfile 𝕜 E a = Set.univ ↔ a = 0 := by
  constructor
  · intro h
    have ha : a ∈ (⋂ U : MaximalBirkhoffJamesFilter 𝕜 E,
        birkhoffJamesKernel 𝕜 (U : Set E)) := by
      apply Set.mem_iInter.mpr
      intro U
      apply (mem_kernelZeroProfile 𝕜 E).1
      rw [h]
      exact Set.mem_univ U
    rw [iInter_birkhoffJamesKernel_eq_singleton_zero 𝕜 E] at ha
    exact Set.mem_singleton_iff.mp ha
  · intro h
    subst a
    exact kernelZeroProfile_zero 𝕜 E

/-- The actual zero profile is a fixed point of the raw join closure. -/
theorem isClosed_kernelZeroProfile (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] (a : E) :
    (joinClosure 𝕜 E).IsClosed (kernelZeroProfile 𝕜 E a) := by
  apply (joinClosure 𝕜 E).isClosed_iff.mpr
  apply Set.Subset.antisymm
  · intro U hU
    have ha : a ∈ (⋂ V ∈ kernelZeroProfile 𝕜 E a,
        birkhoffJamesKernel 𝕜 (V : Set E)) := by
      exact Set.mem_iInter.mpr fun V => Set.mem_iInter.mpr fun hV =>
        (mem_kernelZeroProfile 𝕜 E).1 hV
    exact (mem_kernelZeroProfile 𝕜 E).2
      ((mem_joinClosure_iff_iInter_kernel_subset 𝕜 E).1 hU ha)
  · exact (joinClosure 𝕜 E).le_closure _

/-- The same specified raw closure equivalence preserves closedness of the
actual image of a kernel zero profile. -/
theorem isClosed_image_kernelZeroProfile (𝕜 : Type w) [RCLike 𝕜]
    {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Nontrivial F]
    {h : MaximalBirkhoffJamesFilter 𝕜 E ≃ MaximalBirkhoffJamesFilter 𝕜 F}
    (hh : ClosureOperator.IsClosureEquiv (joinClosure 𝕜 E) (joinClosure 𝕜 F) h)
    (a : E) :
    (joinClosure 𝕜 F).IsClosed (h '' kernelZeroProfile 𝕜 E a) :=
  (hh.isClosed_image_iff _).2 (isClosed_kernelZeroProfile 𝕜 E a)

/-- A specified point outside a raw join closure has a witness in the actual
kernel intersection and outside the kernel of that point. -/
theorem exists_mem_iInter_kernel_notMem_kernel_of_notMem_joinClosure
    (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {S : Set (MaximalBirkhoffJamesFilter 𝕜 E)}
    {U : MaximalBirkhoffJamesFilter 𝕜 E}
    (hU : U ∉ joinClosure 𝕜 E S) :
    ∃ a : E, a ∈ (⋂ V ∈ S, birkhoffJamesKernel 𝕜 (V : Set E)) ∧
      a ∉ birkhoffJamesKernel 𝕜 (U : Set E) := by
  classical
  by_contra h
  apply hU
  apply (mem_joinClosure_iff_iInter_kernel_subset 𝕜 E).2
  intro a ha
  by_contra haU
  exact h ⟨a, ha, haU⟩

/-- The witness for the image of a profile uses the same supplied equivalence
and the exact specified target point. -/
theorem exists_mem_iInter_image_kernelZeroProfile_notMem_kernel
    (𝕜 : Type w) [RCLike 𝕜] {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Nontrivial F]
    {h : MaximalBirkhoffJamesFilter 𝕜 E ≃ MaximalBirkhoffJamesFilter 𝕜 F}
    (hh : ClosureOperator.IsClosureEquiv (joinClosure 𝕜 E) (joinClosure 𝕜 F) h)
    {a : E} {U : MaximalBirkhoffJamesFilter 𝕜 E}
    (hU : U ∉ kernelZeroProfile 𝕜 E a) :
    ∃ b : F,
      b ∈ (⋂ V ∈ h '' kernelZeroProfile 𝕜 E a,
        birkhoffJamesKernel 𝕜 (V : Set F)) ∧
      b ∉ birkhoffJamesKernel 𝕜 (h U : Set F) := by
  have hout : h U ∉ h '' kernelZeroProfile 𝕜 E a := by
    rintro ⟨V, hV, hVU⟩
    have hVU' : V = U := h.injective hVU
    subst V
    exact hU hV
  apply exists_mem_iInter_kernel_notMem_kernel_of_notMem_joinClosure 𝕜 F
  rw [(isClosed_image_kernelZeroProfile 𝕜 hh a).closure_eq]
  exact hout

/-- The image zero profile has exactly the total right-kernel intersection.
Only the given equivalence is needed, with no closure or nontriviality premise. -/
theorem iInter_image_kernelZeroProfile_zero (𝕜 : Type w) [RCLike 𝕜]
    {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : MaximalBirkhoffJamesFilter 𝕜 E ≃ MaximalBirkhoffJamesFilter 𝕜 F) :
    (⋂ V ∈ h '' kernelZeroProfile 𝕜 E 0,
      birkhoffJamesKernel 𝕜 (V : Set F)) = ({0} : Set F) := by
  rw [kernelZeroProfile_zero, ← iInter_birkhoffJamesKernel_eq_singleton_zero 𝕜 F]
  apply Set.ext
  intro b
  constructor
  · intro hb
    apply Set.mem_iInter.mpr
    intro V
    obtain ⟨U, rfl⟩ := h.surjective V
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hb (h U))
      ⟨U, Set.mem_univ U, rfl⟩
  · intro hb
    exact Set.mem_iInter.mpr fun V => Set.mem_iInter.mpr fun _ => Set.mem_iInter.mp hb V

end NormedSpace.MaximalBirkhoffJamesFilter
