/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.KernelProfile
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ExtremeKernel

/-!
# Actual maximal-filter kernels in a nonunital C⋆-algebra

The existing geometric-structure point associated with a maximal filter has
that filter's actual right Birkhoff--James polar as its value. The existing
extreme-kernel classification therefore presents this same set as a complex
continuous-linear functional kernel.

The submodule below keeps the right polar itself as its definitional carrier.
Only the proofs of its closure properties use the extreme functional.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace NormedSpace.MaximalBirkhoffJamesFilter

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- The actual right kernel of a maximal filter is the kernel of an extreme
functional on the complex algebra. Spectral order is local to the proof. -/
theorem exists_mem_extremePoints_dual_closedBall_birkhoffJamesKernel_eq_ker
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    ∃ rho : StrongDual ℂ A,
      rho ∈ (Metric.closedBall (0 : StrongDual ℂ A) 1).extremePoints ℝ ∧
        birkhoffJamesKernel ℂ (U : Set A) = (rho.ker : Set A) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨rho, hrho, hker⟩ :=
    (MathlibAnnex.Analysis.CStarAlgebra.mem_geometricStructureFamily_iff_exists_mem_extremePoints_dual_closedBall
        (toGeometricStructureSpace ℂ A U).val).mp
          (toGeometricStructureSpace ℂ A U).property
  exact ⟨rho, hrho, (toGeometricStructureSpace_val ℂ A U).symm.trans hker.symm⟩

/-- The actual right polar, as a complex submodule. Its carrier does not make
any choice of an extreme functional. -/
def birkhoffJamesKernelSubmodule (U : MaximalBirkhoffJamesFilter ℂ A) :
    Submodule ℂ A where
  carrier := birkhoffJamesKernel ℂ (U : Set A)
  zero_mem' := by
    obtain ⟨rho, _, hker⟩ :=
      exists_mem_extremePoints_dual_closedBall_birkhoffJamesKernel_eq_ker U
    rw [hker]
    exact rho.ker.zero_mem
  add_mem' := by
    intro a b ha hb
    obtain ⟨rho, _, hker⟩ :=
      exists_mem_extremePoints_dual_closedBall_birkhoffJamesKernel_eq_ker U
    rw [hker] at ha hb ⊢
    exact rho.ker.add_mem ha hb
  smul_mem' := by
    intro c a ha
    obtain ⟨rho, _, hker⟩ :=
      exists_mem_extremePoints_dual_closedBall_birkhoffJamesKernel_eq_ker U
    rw [hker] at ha ⊢
    exact rho.ker.smul_mem c ha

/-- The submodule carrier is definitionally the original right polar. -/
theorem coe_birkhoffJamesKernelSubmodule (U : MaximalBirkhoffJamesFilter ℂ A) :
    (birkhoffJamesKernelSubmodule U : Set A) =
      birkhoffJamesKernel ℂ (U : Set A) :=
  rfl

end NormedSpace.MaximalBirkhoffJamesFilter
