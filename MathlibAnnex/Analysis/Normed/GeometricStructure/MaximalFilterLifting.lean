/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterSpaceEquiv
public import MathlibAnnex.Analysis.Normed.GeometricStructure.Preserver

/-!
# Prescribed liftings of maximal-filter equivalences

Filter liftings transport actual carriers, kernel liftings transport right
Birkhoff-James polars, and Birkhoff-James liftings additionally preserve and
reflect orthogonality. The induced maximal-filter equivalence uses actual
images under a bijection and its inverse.

Filter and kernel liftings preserve the raw meet and join closures,
respectively. Kernel liftings fix zero because the intersection of all
maximal-filter right kernels is the singleton zero. Filter lifting alone
does not require zero preservation. All constructions include the zero space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

universe u v w z

namespace NormedSpace

namespace MaximalBirkhoffJamesFilter

section Complex

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {C : Type w} [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- A bijection lifts the prescribed maximal-filter equivalence when its
actual image of each carrier is the prescribed carrier. -/
def IsFilterLifting
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (T : A ≃ B) : Prop :=
  ∀ U : MaximalBirkhoffJamesFilter ℂ A, T '' (U : Set A) = (h U : Set B)

/-- A bijection lifts the prescribed right kernels of maximal filters. -/
def IsKernelLifting
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (T : A ≃ B) : Prop :=
  ∀ U : MaximalBirkhoffJamesFilter ℂ A,
    T '' birkhoffJamesKernel ℂ (U : Set A) = birkhoffJamesKernel ℂ (h U : Set B)

/-- A kernel lifting that preserves and reflects Birkhoff-James
orthogonality, with the same prescribed maximal-filter equivalence. -/
def IsBirkhoffJamesLifting
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (T : A ≃ B) : Prop :=
  IsKernelLifting h T ∧
    (∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y)

/-- The identity lifts the identity map of maximal-filter carriers. -/
theorem IsFilterLifting.refl :
    IsFilterLifting (Equiv.refl (MaximalBirkhoffJamesFilter ℂ A)) (Equiv.refl A) :=
  fun U => Set.image_id (U : Set A)

/-- Inverting both specified equivalences preserves filter lifting. -/
theorem IsFilterLifting.symm
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {T : A ≃ B} (hT : IsFilterLifting h T) : IsFilterLifting h.symm T.symm := by
  intro V
  simpa only [Equiv.apply_symm_apply, Equiv.symm_image_image] using
    (congrArg (Set.image T.symm) (hT (h.symm V))).symm

/-- Filter liftings compose with the same composite of the prescribed maps. -/
theorem IsFilterLifting.trans
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {k : MaximalBirkhoffJamesFilter ℂ B ≃ MaximalBirkhoffJamesFilter ℂ C}
    {T : A ≃ B} {S : B ≃ C}
    (hT : IsFilterLifting h T) (hS : IsFilterLifting k S) :
    IsFilterLifting (h.trans k) (T.trans S) := by
  intro U
  change (fun x => S (T x)) '' (U : Set A) = (k (h U) : Set C)
  rw [← Set.image_image S T (U : Set A), hT U, hS (h U)]

/-- The identity lifts the identity map of maximal-filter right kernels. -/
theorem IsKernelLifting.refl :
    IsKernelLifting (Equiv.refl (MaximalBirkhoffJamesFilter ℂ A)) (Equiv.refl A) :=
  fun U => Set.image_id (birkhoffJamesKernel ℂ (U : Set A))

/-- Inverting both specified equivalences preserves kernel lifting. -/
theorem IsKernelLifting.symm
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {T : A ≃ B} (hT : IsKernelLifting h T) : IsKernelLifting h.symm T.symm := by
  intro V
  simpa only [Equiv.apply_symm_apply, Equiv.symm_image_image] using
    (congrArg (Set.image T.symm) (hT (h.symm V))).symm

/-- Kernel liftings compose with the same composite of the prescribed maps. -/
theorem IsKernelLifting.trans
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {k : MaximalBirkhoffJamesFilter ℂ B ≃ MaximalBirkhoffJamesFilter ℂ C}
    {T : A ≃ B} {S : B ≃ C}
    (hT : IsKernelLifting h T) (hS : IsKernelLifting k S) :
    IsKernelLifting (h.trans k) (T.trans S) := by
  intro U
  change (fun x => S (T x)) '' birkhoffJamesKernel ℂ (U : Set A) =
    birkhoffJamesKernel ℂ (k (h U) : Set C)
  rw [← Set.image_image S T (birkhoffJamesKernel ℂ (U : Set A)), hT U, hS (h U)]

/-- The identity is a Birkhoff-James lifting of the identity filter map. -/
theorem IsBirkhoffJamesLifting.refl :
    IsBirkhoffJamesLifting (Equiv.refl (MaximalBirkhoffJamesFilter ℂ A))
      (Equiv.refl A) :=
  ⟨IsKernelLifting.refl, fun _ _ => Iff.rfl⟩

/-- Inverting the specified maps preserves Birkhoff-James lifting. -/
theorem IsBirkhoffJamesLifting.symm
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {T : A ≃ B} (hT : IsBirkhoffJamesLifting h T) :
    IsBirkhoffJamesLifting h.symm T.symm :=
  ⟨hT.1.symm, birkhoffJamesOrthogonal_symm_equiv ℂ ℂ T hT.2⟩

/-- Birkhoff-James liftings compose with the same two composite maps. -/
theorem IsBirkhoffJamesLifting.trans
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {k : MaximalBirkhoffJamesFilter ℂ B ≃ MaximalBirkhoffJamesFilter ℂ C}
    {T : A ≃ B} {S : B ≃ C}
    (hT : IsBirkhoffJamesLifting h T) (hS : IsBirkhoffJamesLifting k S) :
    IsBirkhoffJamesLifting (h.trans k) (T.trans S) :=
  ⟨hT.1.trans hS.1, fun x y => (hS.2 (T x) (T y)).trans (hT.2 x y)⟩

/-- A Birkhoff-James equivalence sends a maximal filter to its actual image. -/
def mapOfBirkhoffJames (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y)
    (U : MaximalBirkhoffJamesFilter ℂ A) : MaximalBirkhoffJamesFilter ℂ B :=
  ⟨T '' (U : Set A), U.isMaximal.image_equiv ℂ ℂ T hBJ⟩

/-- The carrier of the induced map is exactly the original set image. -/
@[simp]
theorem coe_mapOfBirkhoffJames (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y)
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    (mapOfBirkhoffJames T hBJ U : Set B) = T '' (U : Set A) :=
  rfl

/-- The induced filter equivalence uses the actual images under the given
bijection and its inverse. -/
def equivOfBirkhoffJames (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y) :
    MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B where
  toFun := mapOfBirkhoffJames T hBJ
  invFun := mapOfBirkhoffJames T.symm (birkhoffJamesOrthogonal_symm_equiv ℂ ℂ T hBJ)
  left_inv U := by
    apply Subtype.ext
    exact T.symm_image_image (U : Set A)
  right_inv V := by
    apply Subtype.ext
    exact T.image_symm_image (V : Set B)

/-- The forward function is the specified actual-image map. -/
@[simp]
theorem equivOfBirkhoffJames_apply (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y)
    (U : MaximalBirkhoffJamesFilter ℂ A) :
    equivOfBirkhoffJames T hBJ U = mapOfBirkhoffJames T hBJ U :=
  rfl

/-- The inverse carrier is the actual image under the inverse bijection. -/
@[simp]
theorem coe_equivOfBirkhoffJames_symm_apply (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y)
    (V : MaximalBirkhoffJamesFilter ℂ B) :
    ((equivOfBirkhoffJames T hBJ).symm V : Set A) = T.symm '' (V : Set B) :=
  rfl

/-- The original bijection lifts its induced filter map on actual carriers. -/
theorem isFilterLifting_equivOfBirkhoffJames (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y) :
    IsFilterLifting (equivOfBirkhoffJames T hBJ) T :=
  fun _ => rfl

/-- Right-kernel transport makes the induced lifting a Birkhoff-James lifting. -/
theorem isBirkhoffJamesLifting_equivOfBirkhoffJames (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y) :
    IsBirkhoffJamesLifting (equivOfBirkhoffJames T hBJ) T :=
  ⟨fun U => image_birkhoffJamesKernel ℂ ℂ T hBJ (U : Set A), hBJ⟩

/-- For a Birkhoff-James equivalence, lifting the prescribed carriers is
equivalent to lifting their right kernels, also in the zero-space case. -/
theorem isFilterLifting_iff_isKernelLifting
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y) :
    IsFilterLifting h T ↔ IsKernelLifting h T := by
  constructor
  · intro hT U
    rw [image_birkhoffJamesKernel ℂ ℂ T hBJ, hT U]
  · intro hT U
    classical
    rcases subsingleton_or_nontrivial B with hB | hB
    · let : Subsingleton B := hB
      obtain ⟨a, ha⟩ := U.nonempty
      obtain ⟨b, hb⟩ := (h U).nonempty
      apply Set.ext
      intro x
      constructor
      · intro _
        exact (Subsingleton.elim b x) ▸ hb
      · intro _
        exact ⟨a, ha, Subsingleton.elim (T a) x⟩
    · let : Nontrivial B := hB
      let : NormedSpace ℝ B := .restrictScalars ℝ ℂ B
      apply (U.isMaximal.image_equiv ℂ ℂ T hBJ).eq_of_kernel_subset ℂ (h U).isMaximal
      rw [← image_birkhoffJamesKernel ℂ ℂ T hBJ]
      exact (hT U).subset

/-- A Birkhoff-James lifting lifts the same prescribed filter carriers. -/
theorem IsBirkhoffJamesLifting.isFilterLifting
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    {T : A ≃ B} (hT : IsBirkhoffJamesLifting h T) : IsFilterLifting h T :=
  (isFilterLifting_iff_isKernelLifting h T hT.2).2 hT.1

end Complex

end MaximalBirkhoffJamesFilter

end NormedSpace

namespace NormedSpace

section PolarTransport

variable (𝕜 : Type v) (𝕝 : Type z) [RCLike 𝕜] [RCLike 𝕝]
variable {E : Type u} {F : Type w}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕝 F]

/-- An orthogonality equivalence transports the left polar without exchanging
the two arguments of Birkhoff-James orthogonality. -/
theorem image_birkhoffJamesLeftPolar (T : E ≃ F)
    (hBJ : ∀ x y : E, BirkhoffJamesOrthogonal 𝕝 (T x) (T y) ↔
      BirkhoffJamesOrthogonal 𝕜 x y) (K : Set E) :
    T '' birkhoffJamesLeftPolar 𝕜 K = birkhoffJamesLeftPolar 𝕝 (T '' K) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩ a ⟨b, hb, rfl⟩
    exact (hBJ x b).mpr (hx b hb)
  · intro hy
    obtain ⟨x, rfl⟩ := T.surjective y
    exact ⟨x, fun a ha => (hBJ x a).mp (hy (T a) ⟨a, ha, rfl⟩), rfl⟩

/-- The BJ bipolar is transported as left polar after right polar for every
subset, including the empty subset; the scalar fields may differ. -/
theorem image_birkhoffJamesClosure (T : E ≃ F)
    (hBJ : ∀ x y : E, BirkhoffJamesOrthogonal 𝕝 (T x) (T y) ↔
      BirkhoffJamesOrthogonal 𝕜 x y) (S : Set E) :
    T '' birkhoffJamesClosure 𝕜 E S = birkhoffJamesClosure 𝕝 F (T '' S) := by
  simp only [birkhoffJamesClosure_apply,
    image_birkhoffJamesLeftPolar 𝕜 𝕝 T hBJ,
    image_birkhoffJamesKernel 𝕜 𝕝 T hBJ]

end PolarTransport

end NormedSpace

namespace NormedSpace.MaximalBirkhoffJamesFilter

/-- Exact images of an indexed family transport containment of its selected
intersection, including when no member is selected. -/
private theorem image_setOf_iInter_subset_of_image_eq
    {X : Type u} {Y : Type v} {ι : Type w} {κ : Type z}
    (T : X ≃ Y) (h : ι ≃ κ) (P : ι → Set X) (Q : κ → Set Y)
    (hP : ∀ U : ι, T '' P U = Q (h U)) (S : Set ι) :
    h '' {U : ι | (⋂ V ∈ S, P V) ⊆ P U} =
      {U : κ | (⋂ V ∈ h '' S, Q V) ⊆ Q U} := by
  have hmem (U : ι) (x : X) : T x ∈ Q (h U) ↔ x ∈ P U := by
    rw [← hP U]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (T.injective heq) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  apply Set.ext
  intro U
  constructor
  · rintro ⟨V, hV, rfl⟩
    intro y hy
    obtain ⟨x, rfl⟩ := T.surjective y
    apply (hmem V x).2
    apply hV
    apply Set.mem_iInter.2
    intro W
    apply Set.mem_iInter.2
    intro hW
    apply (hmem W x).1
    exact Set.mem_iInter.1 (Set.mem_iInter.1 hy (h W)) ⟨W, hW, rfl⟩
  · intro hU
    refine ⟨h.symm U, ?_, h.apply_symm_apply U⟩
    intro x hx
    apply (hmem (h.symm U) x).1
    rw [h.apply_symm_apply]
    apply hU
    apply Set.mem_iInter.2
    intro W
    apply Set.mem_iInter.2
    rintro ⟨V, hV, rfl⟩
    apply (hmem V x).2
    exact Set.mem_iInter.1 (Set.mem_iInter.1 hx V) hV

section ComplexTransport

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
variable {T : A ≃ B}

/-- A filter lifting preserves the raw meet closure of every family. -/
theorem IsFilterLifting.isClosureEquiv_meetClosure (hT : IsFilterLifting h T) :
    ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) h := by
  intro S
  rw [meetClosure_apply, meetClosure_apply]
  exact image_setOf_iInter_subset_of_image_eq T h
    (fun U : MaximalBirkhoffJamesFilter ℂ A => (U : Set A))
    (fun V : MaximalBirkhoffJamesFilter ℂ B => (V : Set B)) hT S

/-- A kernel lifting preserves the raw join closure of every family. -/
theorem IsKernelLifting.isClosureEquiv_joinClosure (hT : IsKernelLifting h T) :
    ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h := by
  have hA (S : Set (MaximalBirkhoffJamesFilter ℂ A)) :
      joinClosure ℂ A S =
        {U : MaximalBirkhoffJamesFilter ℂ A |
          (⋂ V ∈ S, birkhoffJamesKernel ℂ (V : Set A)) ⊆
            birkhoffJamesKernel ℂ (U : Set A)} := by
    apply Set.ext
    intro U
    rw [mem_joinClosure, birkhoffJamesClosure_apply,
      ← subset_birkhoffJamesKernel_iff]
    simp only [birkhoffJamesKernel_iUnion, Set.mem_ofPred_eq]
  have hB (S : Set (MaximalBirkhoffJamesFilter ℂ B)) :
      joinClosure ℂ B S =
        {U : MaximalBirkhoffJamesFilter ℂ B |
          (⋂ V ∈ S, birkhoffJamesKernel ℂ (V : Set B)) ⊆
            birkhoffJamesKernel ℂ (U : Set B)} := by
    apply Set.ext
    intro U
    rw [mem_joinClosure, birkhoffJamesClosure_apply,
      ← subset_birkhoffJamesKernel_iff]
    simp only [birkhoffJamesKernel_iUnion, Set.mem_ofPred_eq]
  intro S
  rw [hA, hB]
  exact image_setOf_iInter_subset_of_image_eq T h
    (fun U : MaximalBirkhoffJamesFilter ℂ A => birkhoffJamesKernel ℂ (U : Set A))
    (fun V : MaximalBirkhoffJamesFilter ℂ B => birkhoffJamesKernel ℂ (V : Set B)) hT S

/-- A BJ lifting preserves both raw closures for its same prescribed filter
equivalence. -/
theorem IsBirkhoffJamesLifting.preservesClosures (hT : IsBirkhoffJamesLifting h T) :
    PreservesClosures h :=
  ⟨hT.1.isClosureEquiv_joinClosure, hT.isFilterLifting.isClosureEquiv_meetClosure⟩

/-- The actual maximal-filter equivalence induced by a BJ equivalence
preserves both raw closures. -/
theorem preservesClosures_equivOfBirkhoffJames (T : A ≃ B)
    (hBJ : ∀ x y : A, BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
      BirkhoffJamesOrthogonal ℂ x y) :
    PreservesClosures (equivOfBirkhoffJames T hBJ) :=
  (isBirkhoffJamesLifting_equivOfBirkhoffJames T hBJ).preservesClosures

end ComplexTransport

end NormedSpace.MaximalBirkhoffJamesFilter

namespace NormedSpace.MaximalBirkhoffJamesFilter

section SeminormedExistence

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every vector belongs to an actual maximal Birkhoff-James filter. -/
theorem exists_mem (x : E) :
    ∃ U : MaximalBirkhoffJamesFilter 𝕜 E, x ∈ U := by
  have hdir : ∀ y ∈ ({x} : Set E), ∀ z ∈ ({x} : Set E),
      ∃ w ∈ ({x} : Set E),
        birkhoffJamesOrthogonalSet 𝕜 w ⊆ birkhoffJamesOrthogonalSet 𝕜 y ∧
        birkhoffJamesOrthogonalSet 𝕜 w ⊆ birkhoffJamesOrthogonalSet 𝕜 z := by
    intro y hy z hz
    have hy' : y = x := Set.mem_singleton_iff.mp hy
    have hz' : z = x := Set.mem_singleton_iff.mp hz
    subst y
    subst z
    exact ⟨x, Set.mem_singleton x, Set.Subset.rfl, Set.Subset.rfl⟩
  obtain ⟨U, hsub, hU⟩ := exists_isMaximalBirkhoffJamesFilter_of_directed 𝕜
    (Set.singleton_nonempty x) hdir
  exact ⟨⟨U, hU⟩, hsub (Set.mem_singleton x)⟩

end SeminormedExistence

section NormedKernel

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The intersection of all maximal-filter right kernels consists only of
zero, including in the zero space. -/
theorem iInter_birkhoffJamesKernel_eq_singleton_zero :
    (⋂ U : MaximalBirkhoffJamesFilter 𝕜 E, birkhoffJamesKernel 𝕜 (U : Set E)) =
      ({0} : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨U, hxU⟩ := exists_mem 𝕜 E x
    apply Set.mem_singleton_iff.mpr
    exact (birkhoffJamesOrthogonal_self_iff (𝕜 := 𝕜) x).mp
      ((Set.mem_iInter.mp hx U) x hxU)
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact Set.mem_iInter.mpr fun U => zero_mem_birkhoffJamesKernel 𝕜 (U : Set E)

end NormedKernel

section ComplexZero

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
variable {T : A ≃ B}

/-- A kernel lifting fixes zero because the prescribed filter equivalence
covers all target right kernels. -/
theorem IsKernelLifting.map_zero (hT : IsKernelLifting h T) : T (0 : A) = 0 := by
  have hzero : T (0 : A) ∈
      ⋂ V : MaximalBirkhoffJamesFilter ℂ B, birkhoffJamesKernel ℂ (V : Set B) := by
    apply Set.mem_iInter.mpr
    intro V
    obtain ⟨U, rfl⟩ := h.surjective V
    rw [← hT U]
    exact ⟨0, zero_mem_birkhoffJamesKernel ℂ (U : Set A), rfl⟩
  rw [iInter_birkhoffJamesKernel_eq_singleton_zero ℂ B] at hzero
  exact Set.mem_singleton_iff.mp hzero

/-- Birkhoff-James lifting fixes zero by the existing orthogonality
preserver theorem. -/
theorem IsBirkhoffJamesLifting.map_zero (hT : IsBirkhoffJamesLifting h T) :
    T (0 : A) = 0 :=
  map_zero_of_birkhoffJamesOrthogonal_iff ℂ ℂ T hT.2

end ComplexZero

end NormedSpace.MaximalBirkhoffJamesFilter
