/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterClosures
public import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterPresentation
public import MathlibAnnex.Topology.ClosureSpace.OperatorEquiv

/-!
# Maximal filters and the geometric structure space

The right Birkhoff-James polar identifies maximal filters with the existing
geometric structure space. Under this equivalence, the join closure of every
family becomes the geometric hull-kernel closure.

The two raw closures can be preserved by a single equivalence without imposing
empty-set preservation. Their closure-space adapters use the established empty
join closure and an explicit empty meet closure hypothesis, respectively.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w

namespace NormedSpace

section Seminormed

variable (𝕜 : Type v) [RCLike 𝕜]
variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The right polar of an arbitrary union is the intersection of the right
polars, also for an empty index type. -/
theorem birkhoffJamesKernel_iUnion {ι : Sort w} (S : ι → Set E) :
    birkhoffJamesKernel 𝕜 (⋃ i, S i) = ⋂ i, birkhoffJamesKernel 𝕜 (S i) := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    exact Set.mem_iInter.2 fun i x hx => hy x (Set.mem_iUnion.2 ⟨i, hx⟩)
  · intro hy x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
    exact Set.mem_iInter.1 hy i x hi

end Seminormed

namespace MaximalBirkhoffJamesFilter

section Normed

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- A maximal filter determines the geometric-structure point given by its
right Birkhoff-James polar. -/
def toGeometricStructureSpace (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    GeometricStructureSpace 𝕜 E :=
  ⟨birkhoffJamesKernel 𝕜 (U : Set E),
    (mem_geometricStructureFamily_iff_exists_maximal_filter 𝕜 E _).2
      ⟨(U : Set E), U.isMaximal, rfl⟩⟩

/-- The forward map has exactly the prescribed right-polar value. -/
@[simp]
theorem toGeometricStructureSpace_val (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    (toGeometricStructureSpace 𝕜 E U).val = birkhoffJamesKernel 𝕜 (U : Set E) :=
  rfl

/-- Equality of the geometric-structure points forces equality of maximal
filters by the antichain theorem for their right polars. -/
theorem toGeometricStructureSpace_injective :
    Function.Injective (toGeometricStructureSpace 𝕜 E) := by
  intro U V h
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  apply Subtype.ext
  apply U.isMaximal.eq_of_kernel_subset 𝕜 V.isMaximal
  exact (congrArg Subtype.val h).subset

/-- Every point of the existing geometric structure space is represented by
the right polar of a maximal filter. -/
theorem toGeometricStructureSpace_surjective :
    Function.Surjective (toGeometricStructureSpace 𝕜 E) := by
  intro I
  obtain ⟨U, hU, hI⟩ :=
    (mem_geometricStructureFamily_iff_exists_maximal_filter 𝕜 E I.val).1 I.property
  exact ⟨⟨U, hU⟩, Subtype.ext hI⟩

/-- Maximal filters and the existing geometric structure space are equivalent
through the right-polar map. -/
def equivGeometricStructureSpace :
    MaximalBirkhoffJamesFilter 𝕜 E ≃ GeometricStructureSpace 𝕜 E :=
  Equiv.ofBijective (toGeometricStructureSpace 𝕜 E)
    ⟨toGeometricStructureSpace_injective 𝕜 E,
      toGeometricStructureSpace_surjective 𝕜 E⟩

/-- The equivalence uses the specified forward map. -/
@[simp]
theorem equivGeometricStructureSpace_apply (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    equivGeometricStructureSpace 𝕜 E U = toGeometricStructureSpace 𝕜 E U :=
  rfl

/-- The inverse maximal filter has the original geometric-structure set as
its right polar. -/
@[simp]
theorem birkhoffJamesKernel_equivGeometricStructureSpace_symm
    (I : GeometricStructureSpace 𝕜 E) :
    birkhoffJamesKernel 𝕜 ((equivGeometricStructureSpace 𝕜 E).symm I : Set E) =
      I.val := by
  exact congrArg Subtype.val ((equivGeometricStructureSpace 𝕜 E).apply_symm_apply I)

omit [Nontrivial E] in
/-- Join closure is characterized by containment of the intersection of the
right polars of every selected maximal filter. -/
theorem mem_joinClosure_iff_iInter_kernel_subset
    [Nontrivial E]
    {S : Set (MaximalBirkhoffJamesFilter 𝕜 E)}
    {U : MaximalBirkhoffJamesFilter 𝕜 E} :
    U ∈ joinClosure 𝕜 E S ↔
      (⋂ V ∈ S, birkhoffJamesKernel 𝕜 (V : Set E)) ⊆
        birkhoffJamesKernel 𝕜 (U : Set E) := by
  rw [mem_joinClosure, birkhoffJamesClosure_apply,
    ← subset_birkhoffJamesKernel_iff]
  simp_rw [birkhoffJamesKernel_iUnion]

/-- The right-polar equivalence transports join closure to the existing
geometric-structure closure for every family, including the empty family. -/
theorem image_joinClosure_equivGeometricStructureSpace
    (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    (equivGeometricStructureSpace 𝕜 E) '' joinClosure 𝕜 E S =
      (geometricStructureClosure 𝕜 E).closure
        ((equivGeometricStructureSpace 𝕜 E) '' S) := by
  rw [geometricStructureClosure_closure]
  apply Set.ext
  intro I
  constructor
  · rintro ⟨U, hU, rfl⟩
    intro x hx
    apply (mem_joinClosure_iff_iInter_kernel_subset 𝕜 E).1 hU
    exact Set.mem_iInter.2 fun V => Set.mem_iInter.2 fun hV =>
      hx (equivGeometricStructureSpace 𝕜 E V) ⟨V, hV, rfl⟩
  · intro hI
    refine ⟨(equivGeometricStructureSpace 𝕜 E).symm I, ?_,
      (equivGeometricStructureSpace 𝕜 E).apply_symm_apply I⟩
    apply (mem_joinClosure_iff_iInter_kernel_subset 𝕜 E).2
    intro x hx
    rw [birkhoffJamesKernel_equivGeometricStructureSpace_symm]
    apply hI x
    rintro J ⟨V, hV, rfl⟩
    exact Set.mem_iInter.1 (Set.mem_iInter.1 hx V) hV

/-- The join closure is a closure space by its established empty-family
preservation in a nontrivial normed space. -/
def joinClosureSpace : ClosureSpace (MaximalBirkhoffJamesFilter 𝕜 E) where
  toClosureOperator := joinClosure 𝕜 E
  map_empty' := joinClosure_empty 𝕜 E

/-- The closure-space adapter retains the raw join operator. -/
@[simp]
theorem joinClosureSpace_toClosureOperator :
    (joinClosureSpace 𝕜 E).toClosureOperator = joinClosure 𝕜 E :=
  rfl

/-- The value of the join closure-space adapter is the raw join closure. -/
@[simp]
theorem joinClosureSpace_closure (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    (joinClosureSpace 𝕜 E).closure S = joinClosure 𝕜 E S :=
  rfl

/-- The right-polar equivalence is a homeomorphism from join closure to the
existing geometric-structure closure. -/
def joinClosureHomeomorphGeometricStructureSpace :
    ClosureSpace.Homeomorph (joinClosureSpace 𝕜 E) (geometricStructureClosure 𝕜 E) :=
  ClosureSpace.Homeomorph.ofIsClosureEquiv (joinClosureSpace 𝕜 E)
    (geometricStructureClosure 𝕜 E) (equivGeometricStructureSpace 𝕜 E)
    (image_joinClosure_equivGeometricStructureSpace 𝕜 E)

/-- The homeomorphism retains the same right-polar equivalence. -/
@[simp]
theorem joinClosureHomeomorphGeometricStructureSpace_toEquiv :
    (joinClosureHomeomorphGeometricStructureSpace 𝕜 E).toEquiv =
      equivGeometricStructureSpace 𝕜 E :=
  rfl

end Normed

section Seminormed

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Meet closure becomes a closure space only with the stated empty-family
preservation hypothesis. -/
def meetClosureSpace (hEmpty : meetClosure 𝕜 E ∅ = ∅) :
    ClosureSpace (MaximalBirkhoffJamesFilter 𝕜 E) where
  toClosureOperator := meetClosure 𝕜 E
  map_empty' := hEmpty

/-- The meet closure-space adapter retains the raw meet operator. -/
@[simp]
theorem meetClosureSpace_toClosureOperator (hEmpty : meetClosure 𝕜 E ∅ = ∅) :
    (meetClosureSpace 𝕜 E hEmpty).toClosureOperator = meetClosure 𝕜 E :=
  rfl

/-- The value of the meet closure-space adapter is the raw meet closure. -/
@[simp]
theorem meetClosureSpace_closure (hEmpty : meetClosure 𝕜 E ∅ = ∅)
    (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    (meetClosureSpace 𝕜 E hEmpty).closure S = meetClosure 𝕜 E S :=
  rfl

end Seminormed

section Complex

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {C : Type w}
variable [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- One equivalence preserves both raw closures on complex maximal-filter
spaces. Empty-set preservation, rank, and nontriviality are not prerequisites. -/
def PreservesClosures
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B) : Prop :=
  ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h ∧
    ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) h

namespace PreservesClosures

/-- The identity equivalence preserves both raw closures. -/
theorem refl : PreservesClosures (Equiv.refl (MaximalBirkhoffJamesFilter ℂ A)) :=
  ⟨ClosureOperator.IsClosureEquiv.refl _, ClosureOperator.IsClosureEquiv.refl _⟩

/-- The inverse of the same equivalence preserves both raw closures. -/
theorem symm
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    (hh : PreservesClosures h) : PreservesClosures h.symm :=
  ⟨hh.1.symm, hh.2.symm⟩

/-- Composition uses the same composite equivalence for both raw closures. -/
theorem trans
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {k : MaximalBirkhoffJamesFilter ℂ B ≃ MaximalBirkhoffJamesFilter ℂ C}
    (hh : PreservesClosures h) (hk : PreservesClosures k) :
    PreservesClosures (h.trans k) :=
  ⟨hh.1.trans hk.1, hh.2.trans hk.2⟩

end PreservesClosures

end Complex

end MaximalBirkhoffJamesFilter

end NormedSpace
