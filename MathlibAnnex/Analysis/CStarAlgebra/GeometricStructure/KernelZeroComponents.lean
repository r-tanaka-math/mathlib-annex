/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientComponentImplementation
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveKernelLifting

/-!
# The actual image-profile intersection in every coefficient component

The two directions concern exactly the original intersection of BJ kernels.
All selected components are used in the converse. The separate nonvanishing
statement chooses an element only on one specified component.
-/

set_option autoImplicit false
noncomputable section
open Set NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [Nontrivial A] [Nontrivial B]
variable (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

/-- Membership in the actual image intersection is equivalent to the
transported operator-line condition on every irreducible unitary class. -/
theorem mem_iInter_image_kernelZeroProfile_iff_forall_component_smul (a : A) (b : B) :
    b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a, birkhoffJamesKernel ℂ (V : Set B)) ↔
      ∀ q : CoefficientComponentIndex A, ∃ c : ℂ,
        coefficientComponentRepresentation (coefficientComponentEquiv h hj q) b =
          c • (d q).toCoefficientKernelTransport.operatorEquiv
            (coefficientComponentRepresentation q a) := by
  constructor
  · intro hb q
    exact (d q).toCoefficientKernelTransport.exists_apply_eq_smul_of_mem_iInter_image_kernelZeroProfile a hb
  · intro hline
    apply Set.mem_iInter.mpr
    intro V
    apply Set.mem_iInter.mpr
    rintro ⟨U, hUa, rfl⟩
    let q := coefficientComponentIndexMk A U
    have hfamily : U ∈ coefficientMaximalBirkhoffJamesFilterFamily
        (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q) := by
      erw [← (cyclicCoefficientComponentData A q).component_eq_family]
      rfl
    have hprofile : U ∈ coefficientKernelProfile
        (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
        (coefficientComponentRepresentation q a) := by
      rw [coefficientKernelProfile_apply]
      exact ⟨hfamily, hUa⟩
    have htarget : h U ∈ coefficientKernelProfile
        (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        ((d q).toCoefficientKernelTransport.operatorEquiv (coefficientComponentRepresentation q a)) := by
      rw [← (d q).toCoefficientKernelTransport.image_coefficientKernelProfile]
      exact ⟨U, hprofile, rfl⟩
    obtain ⟨c, hc⟩ := hline q
    have hbprofile : h U ∈ coefficientKernelProfile
        (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
        (coefficientComponentRepresentation (coefficientComponentEquiv h hj q) b) := by
      rw [hc]
      rcases htarget with ⟨x, y, hx, hy, heq, hzero⟩
      exact ⟨x, y, hx, hy, heq, by
        simp only [ContinuousLinearMap.smul_apply, inner_smul_right, hzero, mul_zero]⟩
    rw [coefficientKernelProfile_apply] at hbprofile
    exact hbprofile.2

include d in
/-- The actual closed-profile witness is nonzero on the specified component.
There is no simultaneous-nonvanishing claim across all components. -/
theorem exists_mem_iInter_image_kernelZeroProfile_selected_apply_ne_zero
    (q : CoefficientComponentIndex A) {a : A}
    (ha : coefficientComponentRepresentation q a ≠ 0) :
    ∃ b : B, b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a,
      birkhoffJamesKernel ℂ (V : Set B)) ∧
      coefficientComponentRepresentation (coefficientComponentEquiv h hj q) b ≠ 0 :=
  (d q).toCoefficientKernelTransport.exists_mem_iInter_image_kernelZeroProfile_apply_ne_zero hj ha

/-- Full original closure hypotheses supply all local data in the preceding
actual all-component characterization. -/
theorem mem_iInter_image_kernelZeroProfile_iff_of_preservesClosures
    (hh : PreservesClosures h) (a : A) (b : B) :
    b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a, birkhoffJamesKernel ℂ (V : Set B)) ↔
      ∀ q : CoefficientComponentIndex A, ∃ c : ℂ,
        coefficientComponentRepresentation (coefficientComponentEquiv h hh.1 q) b =
          c • (coefficientComponentLocalImplementation h hh q).toCoefficientKernelTransport.operatorEquiv (coefficientComponentRepresentation q a) :=
  mem_iInter_image_kernelZeroProfile_iff_forall_component_smul h hh.1
    (coefficientComponentLocalImplementation h hh) a b

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
