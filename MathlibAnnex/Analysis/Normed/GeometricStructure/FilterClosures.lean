/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterAntichain
public import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterSpace
public import MathlibAnnex.Analysis.Normed.GeometricStructure.Polarity
public import MathlibAnnex.Order.Closure.Family
public import MathlibAnnex.Topology.ClosureSpace.HullKernelOperator
public import MathlibAnnex.Topology.ClosureSpace.HullKernelSeparation

/-!
# Closed sets and the two closures on maximal Birkhoff-James filters

The Birkhoff-James closed sets form a complete lattice. Norm-one absolute
norm-attainment sets, and hence maximal filters in nontrivial normed spaces,
are closed in this lattice.

The raw join and meet closures are obtained from the generic family closure
and hull-kernel closure operators. Their definitions use seminormed spaces
and arbitrary families, including the empty family. The complex scalar field
exhibits the one-dimensional exception for empty meet closure; in complex
rank greater than one, both closures preserve the empty family.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace NormedSpace

section SeminormedNormingCone

variable (𝕜 : Type v) [RCLike 𝕜]
variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The kernel of a contractive functional lies in the right polar of its
absolute norm-attainment set. -/
theorem ker_subset_birkhoffJamesKernel_setOf_norm_apply_eq
    {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1) :
    (LinearMap.ker f.toLinearMap : Set E) ⊆
      birkhoffJamesKernel 𝕜 {x : E | ‖f x‖ = ‖x‖} := by
  intro y hy x hx
  change f y = 0 at hy
  exact birkhoffJamesOrthogonal_of_mem_absoluteNormingFunctionals_apply_eq_zero
    𝕜 ⟨hf, hx⟩ hy

/-- The absolute norm-attainment set of any norm-one functional is fixed by
Birkhoff-James closure, including when the functional does not attain its norm
at any vector of nonzero seminorm. -/
theorem birkhoffJamesClosure_setOf_norm_apply_eq
    {f : StrongDual 𝕜 E} (hf : ‖f‖ = 1) :
    birkhoffJamesClosure 𝕜 E {x : E | ‖f x‖ = ‖x‖} =
      {x : E | ‖f x‖ = ‖x‖} := by
  apply Set.Subset.antisymm
  · intro x hx
    change ‖f x‖ = ‖x‖
    have hker := ker_subset_birkhoffJamesKernel_setOf_norm_apply_eq 𝕜 hf.le
    have horth : ∀ y : E, f y = 0 → BirkhoffJamesOrthogonal 𝕜 x y := by
      intro y hy
      apply (mem_birkhoffJamesClosure 𝕜).mp hx y
      apply hker
      change f y = 0
      exact hy
    exact (mem_absoluteNormingFunctionals_of_kernel_subset 𝕜 hf horth).2
  · exact subset_birkhoffJamesClosure 𝕜 _

end SeminormedNormingCone

section NormedNormingCone

variable (𝕜 : Type v) [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The kernel of a contractive functional is contained in the right polar
of its absolute norm-attainment set. -/
theorem ker_subset_birkhoffJamesKernel_absoluteNormAttainmentSet
    {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1) :
    (LinearMap.ker f.toLinearMap : Set E) ⊆
      birkhoffJamesKernel 𝕜 (absoluteNormAttainmentSet 𝕜 f) := by
  simpa only [absoluteNormAttainmentSet] using
    ker_subset_birkhoffJamesKernel_setOf_norm_apply_eq 𝕜 hf

/-- Every norm-one functional has a Birkhoff-James closed absolute
norm-attainment set. -/
theorem birkhoffJamesClosure_absoluteNormAttainmentSet
    {f : StrongDual 𝕜 E} (hf : ‖f‖ = 1) :
    birkhoffJamesClosure 𝕜 E (absoluteNormAttainmentSet 𝕜 f) =
      absoluteNormAttainmentSet 𝕜 f := by
  simpa only [absoluteNormAttainmentSet] using
    birkhoffJamesClosure_setOf_norm_apply_eq 𝕜 hf

end NormedNormingCone

namespace MaximalBirkhoffJamesFilter

variable {𝕜 : Type v} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- Every maximal Birkhoff-James filter in a nontrivial normed space is the
absolute norm-attainment set of a norm-one functional. -/
theorem exists_norm_eq_one_eq_absoluteNormAttainmentSet
    (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    ∃ f : StrongDual 𝕜 E,
      ‖f‖ = 1 ∧ (U : Set E) = absoluteNormAttainmentSet 𝕜 f := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨f, hf⟩ := U.isFilter.exists_common_absoluteNormingFunctional 𝕜
  exact ⟨f, U.isMaximal.norm_eq_one 𝕜 hf,
    U.isMaximal.eq_absoluteNormAttainmentSet 𝕜 hf⟩

/-- A maximal Birkhoff-James filter is fixed by Birkhoff-James closure. -/
@[simp]
theorem birkhoffJamesClosure_coe (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    birkhoffJamesClosure 𝕜 E (U : Set E) = (U : Set E) := by
  obtain ⟨f, hf, hU⟩ := U.exists_norm_eq_one_eq_absoluteNormAttainmentSet
  rw [hU]
  exact birkhoffJamesClosure_absoluteNormAttainmentSet 𝕜 hf

/-- A maximal Birkhoff-James filter is a closed set of the Birkhoff-James
closure operator. -/
theorem isClosed (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    (birkhoffJamesClosure 𝕜 E).IsClosed (U : Set E) :=
  (birkhoffJamesClosure 𝕜 E).isClosed_iff.mpr U.birkhoffJamesClosure_coe

end MaximalBirkhoffJamesFilter

end NormedSpace

namespace NormedSpace

/-- The sets fixed by the Birkhoff-James bipolar closure. -/
def BirkhoffJamesClosedSet (𝕜 : Type v) [RCLike 𝕜] (E : Type u)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Type u :=
  (birkhoffJamesClosure 𝕜 E).Closeds

namespace BirkhoffJamesClosedSet

section Seminormed

variable {𝕜 : Type v} [RCLike 𝕜]
variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The underlying set is the subtype value. -/
instance instSetLike : SetLike (BirkhoffJamesClosedSet 𝕜 E) E :=
  SetLike.instSubtypeSet

/-- The fixed sets inherit their complete lattice from the closure Galois insertion. -/
instance instCompleteLattice : CompleteLattice (BirkhoffJamesClosedSet 𝕜 E) :=
  (birkhoffJamesClosure 𝕜 E).gi.liftCompleteLattice

@[simp]
theorem coe_mk (S : Set E) (hS : (birkhoffJamesClosure 𝕜 E).IsClosed S) :
    ((⟨S, hS⟩ : BirkhoffJamesClosedSet 𝕜 E) : Set E) = S := rfl

@[simp]
theorem mem_coe {S : BirkhoffJamesClosedSet 𝕜 E} {x : E} :
    x ∈ (S : Set E) ↔ x ∈ S := Iff.rfl

@[ext]
theorem ext {S T : BirkhoffJamesClosedSet 𝕜 E}
    (h : ∀ x : E, x ∈ S ↔ x ∈ T) : S = T :=
  Subtype.ext (Set.ext h)

theorem isClosed (S : BirkhoffJamesClosedSet 𝕜 E) :
    (birkhoffJamesClosure 𝕜 E).IsClosed (S : Set E) := S.property

@[simp]
theorem birkhoffJamesClosure_coe (S : BirkhoffJamesClosedSet 𝕜 E) :
    birkhoffJamesClosure 𝕜 E (S : Set E) = (S : Set E) :=
  S.isClosed.closure_eq

theorem le_iff_subset {S T : BirkhoffJamesClosedSet 𝕜 E} :
    S ≤ T ↔ (S : Set E) ⊆ (T : Set E) := Iff.rfl

/-- Arbitrary infima are literal intersections, including the empty infimum. -/
theorem coe_sInf (S : Set (BirkhoffJamesClosedSet 𝕜 E)) :
    ((sInf S : BirkhoffJamesClosedSet 𝕜 E) : Set E) =
      ⋂ T ∈ S, (T : Set E) := by
  change ⋂₀ ((fun T : BirkhoffJamesClosedSet 𝕜 E => (T : Set E)) '' S) =
    ⋂ T ∈ S, (T : Set E)
  apply Set.ext
  intro x
  constructor
  · intro hx
    exact Set.mem_iInter.2 fun T => Set.mem_iInter.2 fun hT =>
      Set.mem_sInter.1 hx (T : Set E) ⟨T, hT, rfl⟩
  · intro hx
    apply Set.mem_sInter.2
    rintro T ⟨U, hU, rfl⟩
    exact Set.mem_iInter.1 (Set.mem_iInter.1 hx U) hU

/-- Arbitrary suprema are the BJ closure of the union. -/
theorem coe_sSup (S : Set (BirkhoffJamesClosedSet 𝕜 E)) :
    ((sSup S : BirkhoffJamesClosedSet 𝕜 E) : Set E) =
      birkhoffJamesClosure 𝕜 E (⋃ T ∈ S, (T : Set E)) := by
  change birkhoffJamesClosure 𝕜 E
    (⋃₀ ((fun T : BirkhoffJamesClosedSet 𝕜 E => (T : Set E)) '' S)) =
    birkhoffJamesClosure 𝕜 E (⋃ T ∈ S, (T : Set E))
  apply congrArg (birkhoffJamesClosure 𝕜 E)
  apply Set.ext
  intro x
  constructor
  · rintro ⟨T, ⟨U, hU, rfl⟩, hx⟩
    exact Set.mem_iUnion.2 ⟨U, Set.mem_iUnion.2 ⟨hU, hx⟩⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨U, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hU, hx⟩
    exact ⟨(U : Set E), ⟨U, hU, rfl⟩, hx⟩

/-- The set-valued formula for an arbitrary indexed infimum. -/
theorem coe_iInf {ι : Sort w} (S : ι → BirkhoffJamesClosedSet 𝕜 E) :
    ((⨅ i, S i : BirkhoffJamesClosedSet 𝕜 E) : Set E) =
      ⋂ i, (S i : Set E) := by
  change ((sInf (Set.range S) : BirkhoffJamesClosedSet 𝕜 E) : Set E) =
    ⋂ i, (S i : Set E)
  rw [coe_sInf]
  apply Set.ext
  intro x
  constructor
  · intro hx
    exact Set.mem_iInter.2 fun i =>
      Set.mem_iInter.1 (Set.mem_iInter.1 hx (S i)) ⟨i, rfl⟩
  · intro hx
    apply Set.mem_iInter.2
    intro T
    apply Set.mem_iInter.2
    rintro ⟨i, rfl⟩
    exact Set.mem_iInter.1 hx i

/-- The set-valued formula for an arbitrary indexed supremum. -/
theorem coe_iSup {ι : Sort w} (S : ι → BirkhoffJamesClosedSet 𝕜 E) :
    ((⨆ i, S i : BirkhoffJamesClosedSet 𝕜 E) : Set E) =
      birkhoffJamesClosure 𝕜 E (⋃ i, (S i : Set E)) := by
  change ((sSup (Set.range S) : BirkhoffJamesClosedSet 𝕜 E) : Set E) =
    birkhoffJamesClosure 𝕜 E (⋃ i, (S i : Set E))
  rw [coe_sSup]
  apply congrArg (birkhoffJamesClosure 𝕜 E)
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨T, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨⟨i, rfl⟩, hx⟩
    exact Set.mem_iUnion.2 ⟨i, hx⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩
    exact Set.mem_iUnion.2 ⟨S i, Set.mem_iUnion.2 ⟨⟨i, rfl⟩, hx⟩⟩

@[simp]
theorem coe_top : ((⊤ : BirkhoffJamesClosedSet 𝕜 E) : Set E) = Set.univ := rfl

/-- The least closed set is the closure of the empty set. -/
theorem coe_bot : ((⊥ : BirkhoffJamesClosedSet 𝕜 E) : Set E) =
    birkhoffJamesClosure 𝕜 E ∅ := rfl

end Seminormed

section Normed

variable {𝕜 : Type v} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

@[simp]
theorem coe_bot_normed : ((⊥ : BirkhoffJamesClosedSet 𝕜 E) : Set E) = {0} :=
  coe_bot.trans (birkhoffJamesClosure_empty 𝕜 E)

end Normed

end BirkhoffJamesClosedSet

namespace MaximalBirkhoffJamesFilter

section Normed

variable {𝕜 : Type v} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- A maximal filter, viewed as a BJ-closed set with the same carrier. -/
def toBirkhoffJamesClosedSet (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    BirkhoffJamesClosedSet 𝕜 E :=
  ⟨(U : Set E), U.isClosed⟩

@[simp]
theorem coe_toBirkhoffJamesClosedSet (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    (U.toBirkhoffJamesClosedSet : Set E) = (U : Set E) := rfl

theorem toBirkhoffJamesClosedSet_injective :
    Function.Injective (toBirkhoffJamesClosedSet (𝕜 := 𝕜) (E := E)) := by
  intro U V h
  exact Subtype.ext
    (congrArg (fun S : BirkhoffJamesClosedSet 𝕜 E => (S : Set E)) h)

end Normed

end MaximalBirkhoffJamesFilter

end NormedSpace

namespace NormedSpace.MaximalBirkhoffJamesFilter

section Seminormed

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The raw join closure on maximal filters. The maximal-filter carrier is
definitionally the subtype of the existing maximal-filter predicate. -/
def joinClosure : ClosureOperator (Set (MaximalBirkhoffJamesFilter 𝕜 E)) :=
  ClosureOperator.familyJoinClosure (birkhoffJamesClosure 𝕜 E)
    {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U}

/-- The raw meet closure on maximal filters. No exclusion of the whole
ambient space, and hence no empty-set preservation hypothesis, is imposed. -/
def meetClosure : ClosureOperator (Set (MaximalBirkhoffJamesFilter 𝕜 E)) :=
  ClosureSpace.HullKernel.closureOperator
    {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U}

/-- The set-valued formula for the raw join closure. -/
theorem joinClosure_apply (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    joinClosure 𝕜 E S =
      {U : MaximalBirkhoffJamesFilter 𝕜 E |
        (U : Set E) ⊆ birkhoffJamesClosure 𝕜 E (⋃ V ∈ S, (V : Set E))} :=
  rfl

/-- Membership in the raw join closure is inclusion in the closed union. -/
@[simp]
theorem mem_joinClosure {S : Set (MaximalBirkhoffJamesFilter 𝕜 E)}
    {U : MaximalBirkhoffJamesFilter 𝕜 E} :
    U ∈ joinClosure 𝕜 E S ↔
      (U : Set E) ⊆ birkhoffJamesClosure 𝕜 E (⋃ V ∈ S, (V : Set E)) :=
  Iff.rfl

/-- The set-valued formula for the raw meet closure, with the literal
intersection over an arbitrary family. -/
theorem meetClosure_apply (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    meetClosure 𝕜 E S =
      {U : MaximalBirkhoffJamesFilter 𝕜 E |
        (⋂ V ∈ S, (V : Set E)) ⊆ (U : Set E)} :=
  congrArg
    (ClosureSpace.HullKernel.hull {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U})
    (ClosureSpace.HullKernel.kernel_eq_iInter
      {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U} S)

/-- Membership in the raw meet closure is containment of the intersection. -/
@[simp]
theorem mem_meetClosure {S : Set (MaximalBirkhoffJamesFilter 𝕜 E)}
    {U : MaximalBirkhoffJamesFilter 𝕜 E} :
    U ∈ meetClosure 𝕜 E S ↔ (⋂ V ∈ S, (V : Set E)) ⊆ (U : Set E) := by
  rw [meetClosure_apply]
  rfl

/-- Passing to the join closure enlarges the union of the selected filters. -/
theorem iUnion_subset_iUnion_joinClosure (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    (⋃ U ∈ S, (U : Set E)) ⊆ ⋃ U ∈ joinClosure 𝕜 E S, (U : Set E) :=
  ClosureOperator.iUnion_subset_iUnion_familyJoinClosure (birkhoffJamesClosure 𝕜 E)
    {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U} S

/-- The union of the join closure remains in the BJ closure of the original union. -/
theorem iUnion_joinClosure_subset (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    (⋃ U ∈ joinClosure 𝕜 E S, (U : Set E)) ⊆
      birkhoffJamesClosure 𝕜 E (⋃ U ∈ S, (U : Set E)) :=
  ClosureOperator.iUnion_familyJoinClosure_subset (birkhoffJamesClosure 𝕜 E)
    {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U} S

/-- The BJ closure of the union is unchanged by the raw join closure. -/
theorem birkhoffJamesClosure_iUnion_joinClosure
    (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    birkhoffJamesClosure 𝕜 E (⋃ U ∈ joinClosure 𝕜 E S, (U : Set E)) =
      birkhoffJamesClosure 𝕜 E (⋃ U ∈ S, (U : Set E)) :=
  ClosureOperator.closure_iUnion_familyJoinClosure (birkhoffJamesClosure 𝕜 E)
    {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U} S

/-- The raw meet closure preserves the intersection, including for the empty family. -/
theorem iInter_meetClosure (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    (⋂ U ∈ meetClosure 𝕜 E S, (U : Set E)) = ⋂ U ∈ S, (U : Set E) :=
  (ClosureSpace.HullKernel.kernel_eq_iInter
    {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U} (meetClosure 𝕜 E S)).symm.trans
    ((ClosureSpace.HullKernel.kernel_closureOperator
      {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U} S).trans
      (ClosureSpace.HullKernel.kernel_eq_iInter
        {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U} S))

/-- The raw meet closure of the empty family records precisely the maximal
filters whose carrier is the whole space. -/
@[simp]
theorem meetClosure_empty :
    meetClosure 𝕜 E ∅ =
      {U : MaximalBirkhoffJamesFilter 𝕜 E | (U : Set E) = Set.univ} :=
  ClosureSpace.HullKernel.closureOperator_empty
    {U : Set E | IsMaximalBirkhoffJamesFilter 𝕜 U}

end Seminormed

section Normed

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In the BJ closed-set lattice, join closure selects the maximal filters
below the supremum of the given arbitrary family. -/
theorem joinClosure_eq_setOf_le_iSup [Nontrivial E]
    (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    joinClosure 𝕜 E S =
      {U | U.toBirkhoffJamesClosedSet ≤ ⨆ V : S, V.val.toBirkhoffJamesClosedSet} := by
  apply Set.ext
  intro U
  rw [mem_joinClosure]
  change ((U : Set E) ⊆ birkhoffJamesClosure 𝕜 E (⋃ V ∈ S, (V : Set E))) ↔
    ((U.toBirkhoffJamesClosedSet : Set E) ⊆
      ((⨆ V : S, V.val.toBirkhoffJamesClosedSet : BirkhoffJamesClosedSet 𝕜 E) : Set E))
  simp only [BirkhoffJamesClosedSet.coe_iSup, coe_toBirkhoffJamesClosedSet,
    Set.iUnion_subtype]

/-- In the BJ closed-set lattice, meet closure selects the maximal filters
above the infimum of the given arbitrary family. -/
theorem meetClosure_eq_setOf_iInf_le [Nontrivial E]
    (S : Set (MaximalBirkhoffJamesFilter 𝕜 E)) :
    meetClosure 𝕜 E S =
      {U | (⨅ V : S, V.val.toBirkhoffJamesClosedSet) ≤ U.toBirkhoffJamesClosedSet} := by
  apply Set.ext
  intro U
  rw [mem_meetClosure]
  change ((⋂ V ∈ S, (V : Set E)) ⊆ (U : Set E)) ↔
    (((⨅ V : S, V.val.toBirkhoffJamesClosedSet : BirkhoffJamesClosedSet 𝕜 E) : Set E) ⊆
      (U.toBirkhoffJamesClosedSet : Set E))
  simp only [BirkhoffJamesClosedSet.coe_iInf, coe_toBirkhoffJamesClosedSet,
    Set.iInter_subtype]

/-- The join closure preserves the empty family in a nontrivial normed space. -/
@[simp]
theorem joinClosure_empty [Nontrivial E] : joinClosure 𝕜 E ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro U hU
  have hsub : (U : Set E) ⊆ ({0} : Set E) := by
    have hU' := (mem_joinClosure 𝕜 E).mp hU
    rw [Set.biUnion_empty (fun V : MaximalBirkhoffJamesFilter 𝕜 E => (V : Set E)),
      birkhoffJamesClosure_empty] at hU'
    exact hU'
  obtain ⟨x, hx, hne⟩ := U.exists_ne_zero
  exact hne (Set.mem_singleton_iff.mp (hsub hx))

/-- Join closure fixes each singleton by closedness and maximal-filter antichain. -/
@[simp]
theorem joinClosure_singleton [Nontrivial E] (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    joinClosure 𝕜 E {U} = {U} := by
  apply Set.ext
  intro V
  rw [mem_joinClosure]
  rw [Set.biUnion_singleton U (fun W : MaximalBirkhoffJamesFilter 𝕜 E => (W : Set E)),
    birkhoffJamesClosure_coe, Set.mem_singleton_iff]
  exact subset_iff_eq (𝕜 := 𝕜) (E := E) (U := V) (V := U)

/-- Meet closure fixes each singleton by maximal-filter antichain. -/
@[simp]
theorem meetClosure_singleton [Nontrivial E] (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    meetClosure 𝕜 E {U} = {U} := by
  apply Set.ext
  intro V
  rw [mem_meetClosure]
  rw [Set.biInter_singleton U (fun W : MaximalBirkhoffJamesFilter 𝕜 E => (W : Set E)),
    Set.mem_singleton_iff]
  exact (subset_iff_eq (𝕜 := 𝕜) (E := E) (U := U) (V := V)).trans eq_comm

end Normed

end NormedSpace.MaximalBirkhoffJamesFilter

namespace NormedSpace

/-- The whole complex scalar field is a Birkhoff--James filter, witnessed by
the identity functional. -/
theorem isBirkhoffJamesFilter_univ_complex :
    IsBirkhoffJamesFilter ℂ (Set.univ : Set ℂ) := by
  have h := isBirkhoffJamesFilter_absoluteNormAttainmentSet ℂ
    (f := ContinuousLinearMap.id ℂ ℂ) ContinuousLinearMap.norm_id_le
  simpa only [absoluteNormAttainmentSet, ContinuousLinearMap.id_apply,
    eq_self_iff_true, Set.ofPred_true] using h

/-- The whole complex scalar field is a maximal Birkhoff--James filter. -/
theorem isMaximalBirkhoffJamesFilter_univ_complex :
    IsMaximalBirkhoffJamesFilter ℂ (Set.univ : Set ℂ) := by
  refine ⟨isBirkhoffJamesFilter_univ_complex, ?_⟩
  intro V _ _
  exact Set.subset_univ V

namespace MaximalBirkhoffJamesFilter

/-- An explicit maximal Birkhoff--James filter on the complex scalar field. -/
def complexUniv : MaximalBirkhoffJamesFilter ℂ ℂ :=
  ⟨Set.univ, isMaximalBirkhoffJamesFilter_univ_complex⟩

@[simp]
theorem coe_complexUniv : (complexUniv : Set ℂ) = Set.univ :=
  rfl

/-- Every maximal Birkhoff--James filter on the complex scalar field is the
whole field. -/
theorem coe_eq_univ_complex (U : MaximalBirkhoffJamesFilter ℂ ℂ) :
    (U : Set ℂ) = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  exact U.isMaximal.2 isBirkhoffJamesFilter_univ_complex (Set.subset_univ _)

/-- The complex scalar field has a unique maximal Birkhoff--James filter. -/
theorem eq_complexUniv (U : MaximalBirkhoffJamesFilter ℂ ℂ) :
    U = complexUniv := by
  apply Subtype.ext
  exact coe_eq_univ_complex U

/-- The raw meet closure of the empty family is the whole, inhabited
maximal-filter space for the complex scalar field. -/
theorem meetClosure_empty_complex :
    meetClosure ℂ ℂ ∅ = Set.univ := by
  rw [meetClosure_empty]
  apply Set.eq_univ_of_forall
  intro U
  exact coe_eq_univ_complex U

section ComplexRank

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In complex rank greater than one, no maximal Birkhoff--James filter is
the whole space. -/
theorem coe_ne_univ_of_one_lt_rank (h : 1 < Module.rank ℂ E)
    (U : MaximalBirkhoffJamesFilter ℂ E) : (U : Set E) ≠ Set.univ := by
  let : Nontrivial E := (rank_pos_iff_nontrivial (R := ℂ) (M := E)).mp
    ((zero_lt_one : (0 : Cardinal.{u}) < 1).trans h)
  intro hU
  obtain ⟨f, _, hUf⟩ := U.exists_norm_eq_one_eq_absoluteNormAttainmentSet
  have hnorm (x : E) : ‖f x‖ = ‖x‖ := by
    have hx : x ∈ (U : Set E) := hU.symm ▸ Set.mem_univ x
    exact show x ∈ absoluteNormAttainmentSet ℂ f from hUf ▸ hx
  have hinj : Function.Injective f.toLinearMap := by
    intro x y hxy
    change f x = f y at hxy
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hnorm (x - y), map_sub, hxy, sub_self, norm_zero]
  have hrank : Cardinal.lift.{0} (Module.rank ℂ E) ≤
      Cardinal.lift.{u} (Module.rank ℂ ℂ) :=
    f.toLinearMap.lift_rank_le_of_injective hinj
  have hrank' : Module.rank ℂ E ≤ 1 := by
    simpa only [CommSemiring.rank_self, Cardinal.lift_one,
      Cardinal.lift_uzero] using hrank
  exact (not_le_of_gt h) hrank'

/-- The raw meet closure preserves the empty family in every complex
normed space of rank greater than one, including infinite rank. -/
theorem meetClosure_empty_of_one_lt_rank (h : 1 < Module.rank ℂ E) :
    meetClosure ℂ E ∅ = ∅ := by
  rw [meetClosure_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro U hU
  exact coe_ne_univ_of_one_lt_rank h U hU

end ComplexRank

end MaximalBirkhoffJamesFilter

end NormedSpace
