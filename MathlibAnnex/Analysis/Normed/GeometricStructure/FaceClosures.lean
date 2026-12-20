/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Order.Closure.Induced
public import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFace
public import MathlibAnnex.Analysis.Normed.GeometricStructure.PhaseFilter

/-!
# Raw closures on literal maximal faces

Unit scalars act freely on literal maximal faces. The actual scalar-cone map
identifies each fiber with the unit scalars and gives chosen coordinates by a
maximal filter and a phase. Pulling back the two raw maximal-filter closures
gives the literal-face closures; singleton closures are phase orbits.

A specified maximal-filter equivalence lifts through these coordinates, and a
literal-face equivalence preserving both raw closures descends through the same
cone map. These constructions apply to nontrivial complex normed spaces and
preserve both closures with one map. The phase action itself also applies to
the zero space. No empty-set axiom is imposed on either raw closure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w z

namespace NormedSpace.MaximalUnitBallFace

section PhaseAction

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The actual scalar image of a maximal face is again a maximal face.  Real
convexity and maximality are transported by the scalar and its inverse. -/
private theorem isMaximalFace_unitScalarImage (a : 𝕜) (ha : ‖a‖ = 1)
    (F : MaximalUnitBallFace 𝕜 E) :
    letI : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
    IsMaximalFace ((fun x : E => a • x) '' F.val) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have haᵢ : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  have hconv (c : 𝕜) {S : Set E} (hS : Convex ℝ S) :
      Convex ℝ ((fun x : E => c • x) '' S) := by
    intro x hx y hy r s hr hs hrs
    rcases hx with ⟨x, hx, rfl⟩
    rcases hy with ⟨y, hy, rfl⟩
    refine ⟨r • x + s • y, hS hx hy hr hs hrs, ?_⟩
    change c • (r • x + s • y) = r • (c • x) + s • (c • y)
    rw [smul_add, smul_comm c r x, smul_comm c s y]
  have hsphere (c : 𝕜) (hc : ‖c‖ = 1) {S : Set E}
      (hS : S ⊆ Metric.sphere (0 : E) 1) :
      (fun x : E => c • x) '' S ⊆ Metric.sphere (0 : E) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [Metric.mem_sphere, dist_zero_right, norm_smul, hc, one_mul]
      using hS hx
  apply isMaximalFace_of_maximal_convex_subset_sphere
  · obtain ⟨x, hx⟩ := F.property.nonempty
    exact ⟨a • x, x, hx, rfl⟩
  · refine ⟨⟨hconv a F.property.convex, hsphere a ha F.property.subset_sphere⟩, ?_⟩
    intro G hG hFG
    have hFinv : F.val ⊆ (fun x : E => a⁻¹ • x) '' G := by
      intro x hx
      refine ⟨a • x, hFG ⟨x, hx, rfl⟩, ?_⟩
      simp only [smul_smul, inv_mul_cancel₀ ha₀, one_smul]
    have hinvF : (fun x : E => a⁻¹ • x) '' G ⊆ F.val :=
      F.property.maximal_convex_subset_sphere.2
        ⟨hconv a⁻¹ hG.1, hsphere a⁻¹ haᵢ hG.2⟩ hFinv
    intro y hy
    refine ⟨a⁻¹ • y, hinvF ⟨y, hy, rfl⟩, ?_⟩
    simp only [smul_smul, mul_inv_cancel₀ ha₀, one_smul]

/-- Unit-scalar multiplication on literal maximal faces, with actual inverse
given by multiplication by the inverse scalar.  This also applies to the zero
space, whose type of literal maximal faces is empty. -/
def unitScalarEquiv (a : 𝕜) (ha : ‖a‖ = 1) :
    MaximalUnitBallFace 𝕜 E ≃ MaximalUnitBallFace 𝕜 E := by
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have haᵢ : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  refine
    { toFun := fun F => ⟨(fun x : E => a • x) '' F.val,
        by exact isMaximalFace_unitScalarImage 𝕜 E a ha F⟩
      invFun := fun F => ⟨(fun x : E => a⁻¹ • x) '' F.val,
        by exact isMaximalFace_unitScalarImage 𝕜 E a⁻¹ haᵢ F⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro F
    apply Subtype.ext
    change (fun x : E => a⁻¹ • x) '' ((fun x : E => a • x) '' F.val) = F.val
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [smul_smul, inv_mul_cancel₀ ha₀, one_smul] using hz
    · intro hx
      refine ⟨a • x, ⟨x, hx, rfl⟩, ?_⟩
      simp only [smul_smul, inv_mul_cancel₀ ha₀, one_smul]
  · intro F
    apply Subtype.ext
    change (fun x : E => a • x) '' ((fun x : E => a⁻¹ • x) '' F.val) = F.val
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [smul_smul, mul_inv_cancel₀ ha₀, one_smul] using hz
    · intro hx
      refine ⟨a⁻¹ • x, ⟨x, hx, rfl⟩, ?_⟩
      simp only [smul_smul, mul_inv_cancel₀ ha₀, one_smul]

theorem coe_unitScalarEquiv_apply (a : 𝕜) (ha : ‖a‖ = 1)
    (F : MaximalUnitBallFace 𝕜 E) :
    (unitScalarEquiv 𝕜 E a ha F).val = (fun x : E => a • x) '' F.val := rfl

/-- A supporting functional, whose value is one on the nonempty face,
distinguishes the actual unit-scalar images of that face. -/
theorem unitScalarEquiv_apply_eq_iff (a b : 𝕜)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (F : MaximalUnitBallFace 𝕜 E) :
    unitScalarEquiv 𝕜 E a ha F = unitScalarEquiv 𝕜 E b hb F ↔ a = b := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  constructor
  · intro h
    obtain ⟨x, hx⟩ := F.property.nonempty
    obtain ⟨f, hf⟩ := F.property.nonempty_supportFunctionals 𝕜
    have hset := congrArg Subtype.val h
    change (fun x : E => a • x) '' F.val = (fun x : E => b • x) '' F.val at hset
    have hax : a • x ∈ (fun y : E => b • y) '' F.val := hset ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hax
    have hval := congrArg f hxy
    simpa only [map_smul, smul_eq_mul, hf.2 y hy, hf.2 x hx, mul_one]
      using hval.symm
  · rintro rfl
    rfl

end PhaseAction

section PhaseCoordinates

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- Surjectivity of the actual face-to-filter map, through the existing
face-to-GSS surjection and the existing maximal-filter/GSS equivalence. -/
theorem toMaximalBirkhoffJamesFilter_surjective :
    Function.Surjective (toMaximalBirkhoffJamesFilter 𝕜 E) := by
  intro U
  obtain ⟨F, hF⟩ := toGeometricStructureSpace_surjective 𝕜 E
    (MaximalBirkhoffJamesFilter.equivGeometricStructureSpace 𝕜 E U)
  refine ⟨F, ?_⟩
  change (MaximalBirkhoffJamesFilter.equivGeometricStructureSpace 𝕜 E).symm
    (toGeometricStructureSpace 𝕜 E F) = U
  rw [hF, Equiv.symm_apply_apply]

theorem toMaximalBirkhoffJamesFilter_unitScalarEquiv
    (a : 𝕜) (ha : ‖a‖ = 1) (F : MaximalUnitBallFace 𝕜 E) :
    toMaximalBirkhoffJamesFilter 𝕜 E (unitScalarEquiv 𝕜 E a ha F) =
      toMaximalBirkhoffJamesFilter 𝕜 E F := by
  exact ((toMaximalBirkhoffJamesFilter_eq_iff 𝕜 E F
    (unitScalarEquiv 𝕜 E a ha F)).2
      ⟨a, ha, (coe_unitScalarEquiv_apply 𝕜 E a ha F).symm⟩).symm

/-- A chosen literal maximal face in the actual fiber of a maximal filter.
This choice is not asserted to be canonical. -/
def ofMaximalBirkhoffJamesFilter (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    MaximalUnitBallFace 𝕜 E :=
  (toMaximalBirkhoffJamesFilter_surjective 𝕜 E U).choose

theorem toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter
    (U : MaximalBirkhoffJamesFilter 𝕜 E) :
    toMaximalBirkhoffJamesFilter 𝕜 E (ofMaximalBirkhoffJamesFilter 𝕜 E U) = U :=
  (toMaximalBirkhoffJamesFilter_surjective 𝕜 E U).choose_spec

/-- The old phase-orbit description of a fiber supplies an actual scalar
taking the reference face to each face in its fiber. -/
private theorem exists_unitScalarEquiv_eq (F : MaximalUnitBallFace 𝕜 E)
    (G : {G : MaximalUnitBallFace 𝕜 E //
      toMaximalBirkhoffJamesFilter 𝕜 E G = toMaximalBirkhoffJamesFilter 𝕜 E F}) :
    ∃ a : {a : 𝕜 // ‖a‖ = 1},
      unitScalarEquiv 𝕜 E a.val a.property F = G.val := by
  obtain ⟨a, ha, h⟩ := (toMaximalBirkhoffJamesFilter_eq_iff 𝕜 E F G.val).1
    G.property.symm
  refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
  exact (coe_unitScalarEquiv_apply 𝕜 E a ha F).trans h

/-- Actual phase coordinates on one fiber of the face-to-filter map.
The inverse selects a scalar supplied by the existing fiber theorem;
freeness proves that this scalar is unique. -/
def unitScalarEquivFiber (F : MaximalUnitBallFace 𝕜 E) :
    {a : 𝕜 // ‖a‖ = 1} ≃ {G : MaximalUnitBallFace 𝕜 E //
      toMaximalBirkhoffJamesFilter 𝕜 E G = toMaximalBirkhoffJamesFilter 𝕜 E F} where
  toFun a := ⟨unitScalarEquiv 𝕜 E a.val a.property F,
    toMaximalBirkhoffJamesFilter_unitScalarEquiv 𝕜 E a.val a.property F⟩
  invFun G := (show ∃ a : {a : 𝕜 // ‖a‖ = 1},
      unitScalarEquiv 𝕜 E a.val a.property F = G.val from
        by exact exists_unitScalarEquiv_eq 𝕜 E F G).choose
  left_inv a := by
    apply Subtype.ext
    exact (unitScalarEquiv_apply_eq_iff 𝕜 E _ _ _ _ F).1
      (exists_unitScalarEquiv_eq 𝕜 E F
        ⟨unitScalarEquiv 𝕜 E a.val a.property F,
          toMaximalBirkhoffJamesFilter_unitScalarEquiv 𝕜 E a.val a.property F⟩).choose_spec
  right_inv G := by
    apply Subtype.ext
    exact (exists_unitScalarEquiv_eq 𝕜 E F G).choose_spec

theorem unitScalarEquivFiber_apply (F : MaximalUnitBallFace 𝕜 E)
    (a : {a : 𝕜 // ‖a‖ = 1}) :
    (unitScalarEquivFiber 𝕜 E F a).val = unitScalarEquiv 𝕜 E a.val a.property F := rfl

/-- Literal maximal faces are maximal filters with an actual phase coordinate
relative to the chosen face in each filter fiber.  The inverse really takes
the unit-scalar image of that chosen face. -/
def equivMaximalBirkhoffJamesFilterProdUnitScalars :
    MaximalUnitBallFace 𝕜 E ≃
      (MaximalBirkhoffJamesFilter 𝕜 E × {a : 𝕜 // ‖a‖ = 1}) where
  toFun F :=
    (toMaximalBirkhoffJamesFilter 𝕜 E F,
      (unitScalarEquivFiber 𝕜 E
        (ofMaximalBirkhoffJamesFilter 𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F))).symm
          ⟨F, (toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter
            𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F)).symm⟩)
  invFun p := unitScalarEquiv 𝕜 E p.2.val p.2.property
    (ofMaximalBirkhoffJamesFilter 𝕜 E p.1)
  left_inv F := by
    exact congrArg Subtype.val
      ((unitScalarEquivFiber 𝕜 E
        (ofMaximalBirkhoffJamesFilter 𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F))).apply_symm_apply
          ⟨F, (toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter
            𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F)).symm⟩)
  right_inv p := by
    rcases p with ⟨U, a⟩
    let F : MaximalUnitBallFace 𝕜 E :=
      unitScalarEquiv 𝕜 E a.val a.property (ofMaximalBirkhoffJamesFilter 𝕜 E U)
    have hκ : toMaximalBirkhoffJamesFilter 𝕜 E F = U :=
      (toMaximalBirkhoffJamesFilter_unitScalarEquiv 𝕜 E a.val a.property
        (ofMaximalBirkhoffJamesFilter 𝕜 E U)).trans
          (toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter 𝕜 E U)
    apply Prod.ext
    · exact hκ
    · let G : {G : MaximalUnitBallFace 𝕜 E //
          toMaximalBirkhoffJamesFilter 𝕜 E G = toMaximalBirkhoffJamesFilter 𝕜 E
            (ofMaximalBirkhoffJamesFilter 𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F))} :=
        ⟨F, (toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter
          𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F)).symm⟩
      let b := (unitScalarEquivFiber 𝕜 E
        (ofMaximalBirkhoffJamesFilter 𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F))).symm G
      change b = a
      apply Subtype.ext
      have hb : unitScalarEquiv 𝕜 E b.val b.property
          (ofMaximalBirkhoffJamesFilter 𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F)) = F :=
        congrArg Subtype.val ((unitScalarEquivFiber 𝕜 E
          (ofMaximalBirkhoffJamesFilter 𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F))).apply_symm_apply G)
      have hrep : ofMaximalBirkhoffJamesFilter 𝕜 E (toMaximalBirkhoffJamesFilter 𝕜 E F) =
          ofMaximalBirkhoffJamesFilter 𝕜 E U :=
        congrArg (ofMaximalBirkhoffJamesFilter 𝕜 E) hκ
      rw [hrep] at hb
      exact (unitScalarEquiv_apply_eq_iff 𝕜 E b.val a.val b.property a.property
        (ofMaximalBirkhoffJamesFilter 𝕜 E U)).1 hb

theorem equivMaximalBirkhoffJamesFilterProdUnitScalars_fst
    (F : MaximalUnitBallFace 𝕜 E) :
    (equivMaximalBirkhoffJamesFilterProdUnitScalars 𝕜 E F).1 =
      toMaximalBirkhoffJamesFilter 𝕜 E F := rfl

theorem equivMaximalBirkhoffJamesFilterProdUnitScalars_symm_apply
    (U : MaximalBirkhoffJamesFilter 𝕜 E) (a : {a : 𝕜 // ‖a‖ = 1}) :
    (equivMaximalBirkhoffJamesFilterProdUnitScalars 𝕜 E).symm (U, a) =
      unitScalarEquiv 𝕜 E a.val a.property (ofMaximalBirkhoffJamesFilter 𝕜 E U) := rfl

end PhaseCoordinates

end NormedSpace.MaximalUnitBallFace

namespace NormedSpace

namespace MaximalUnitBallFace

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- The first raw closure of literal maximal faces is induced by their actual
scalar cones. No preservation of the empty set is built into this definition. -/
def joinClosure : ClosureOperator (Set (MaximalUnitBallFace 𝕜 E)) :=
  ClosureOperator.induced (MaximalBirkhoffJamesFilter.joinClosure 𝕜 E)
    (toMaximalBirkhoffJamesFilter 𝕜 E)

/-- The second raw closure of literal maximal faces is induced by their actual
scalar cones. In particular, its value on the empty family is not forced. -/
def meetClosure : ClosureOperator (Set (MaximalUnitBallFace 𝕜 E)) :=
  ClosureOperator.induced (MaximalBirkhoffJamesFilter.meetClosure 𝕜 E)
    (toMaximalBirkhoffJamesFilter 𝕜 E)

theorem joinClosure_apply (S : Set (MaximalUnitBallFace 𝕜 E)) :
    joinClosure 𝕜 E S = (toMaximalBirkhoffJamesFilter 𝕜 E) ⁻¹'
      (MaximalBirkhoffJamesFilter.joinClosure 𝕜 E
        ((toMaximalBirkhoffJamesFilter 𝕜 E) '' S)) :=
  rfl

theorem meetClosure_apply (S : Set (MaximalUnitBallFace 𝕜 E)) :
    meetClosure 𝕜 E S = (toMaximalBirkhoffJamesFilter 𝕜 E) ⁻¹'
      (MaximalBirkhoffJamesFilter.meetClosure 𝕜 E
        ((toMaximalBirkhoffJamesFilter 𝕜 E) '' S)) :=
  rfl

/-- Membership in the first closure has the union-of-scalar-cones formula. -/
theorem mem_joinClosure {S : Set (MaximalUnitBallFace 𝕜 E)}
    {F : MaximalUnitBallFace 𝕜 E} :
    F ∈ joinClosure 𝕜 E S ↔
      (toMaximalBirkhoffJamesFilter 𝕜 E F : Set E) ⊆
        birkhoffJamesClosure 𝕜 E
          (⋃ G ∈ S, (toMaximalBirkhoffJamesFilter 𝕜 E G : Set E)) := by
  have hUnion :
      (⋃ U ∈ (toMaximalBirkhoffJamesFilter 𝕜 E) '' S, (U : Set E)) =
        ⋃ G ∈ S, (toMaximalBirkhoffJamesFilter 𝕜 E G : Set E) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨U, ⟨G, hG, rfl⟩, hx⟩
      exact ⟨G, hG, hx⟩
    · rintro ⟨G, hG, hx⟩
      exact ⟨toMaximalBirkhoffJamesFilter 𝕜 E G, ⟨G, hG, rfl⟩, hx⟩
  change toMaximalBirkhoffJamesFilter 𝕜 E F ∈
    MaximalBirkhoffJamesFilter.joinClosure 𝕜 E
      ((toMaximalBirkhoffJamesFilter 𝕜 E) '' S) ↔ _
  rw [MaximalBirkhoffJamesFilter.mem_joinClosure, hUnion]

/-- Membership in the second closure has the intersection-of-scalar-cones
formula, including the empty family. -/
theorem mem_meetClosure {S : Set (MaximalUnitBallFace 𝕜 E)}
    {F : MaximalUnitBallFace 𝕜 E} :
    F ∈ meetClosure 𝕜 E S ↔
      (⋂ G ∈ S, (toMaximalBirkhoffJamesFilter 𝕜 E G : Set E)) ⊆
        (toMaximalBirkhoffJamesFilter 𝕜 E F : Set E) := by
  have hInter :
      (⋂ U ∈ (toMaximalBirkhoffJamesFilter 𝕜 E) '' S, (U : Set E)) =
        ⋂ G ∈ S, (toMaximalBirkhoffJamesFilter 𝕜 E G : Set E) := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iInter.2 fun G => Set.mem_iInter.2 fun hG => ?_
      exact Set.mem_iInter.1
        (Set.mem_iInter.1 hx (toMaximalBirkhoffJamesFilter 𝕜 E G))
        ⟨G, hG, rfl⟩
    · intro hx
      refine Set.mem_iInter.2 fun U => Set.mem_iInter.2 ?_
      rintro ⟨G, hG, rfl⟩
      exact Set.mem_iInter.1 (Set.mem_iInter.1 hx G) hG
  change toMaximalBirkhoffJamesFilter 𝕜 E F ∈
    MaximalBirkhoffJamesFilter.meetClosure 𝕜 E
      ((toMaximalBirkhoffJamesFilter 𝕜 E) '' S) ↔ _
  rw [MaximalBirkhoffJamesFilter.mem_meetClosure, hInter]

/-- A singleton closes to its actual unit-scalar orbit. -/
theorem joinClosure_singleton (F : MaximalUnitBallFace 𝕜 E) :
    joinClosure 𝕜 E {F} =
      {G : MaximalUnitBallFace 𝕜 E |
        ∃ a : 𝕜, ‖a‖ = 1 ∧ (fun x : E => a • x) '' F.val = G.val} := by
  change ClosureOperator.induced (MaximalBirkhoffJamesFilter.joinClosure 𝕜 E)
    (toMaximalBirkhoffJamesFilter 𝕜 E) {F} = _
  rw [ClosureOperator.induced_singleton _ _
    (MaximalBirkhoffJamesFilter.joinClosure_singleton 𝕜 E)]
  ext G
  change toMaximalBirkhoffJamesFilter 𝕜 E G =
    toMaximalBirkhoffJamesFilter 𝕜 E F ↔ _
  exact eq_comm.trans (toMaximalBirkhoffJamesFilter_eq_iff 𝕜 E F G)

/-- The second singleton closure is the same actual unit-scalar orbit. -/
theorem meetClosure_singleton (F : MaximalUnitBallFace 𝕜 E) :
    meetClosure 𝕜 E {F} =
      {G : MaximalUnitBallFace 𝕜 E |
        ∃ a : 𝕜, ‖a‖ = 1 ∧ (fun x : E => a • x) '' F.val = G.val} := by
  change ClosureOperator.induced (MaximalBirkhoffJamesFilter.meetClosure 𝕜 E)
    (toMaximalBirkhoffJamesFilter 𝕜 E) {F} = _
  rw [ClosureOperator.induced_singleton _ _
    (MaximalBirkhoffJamesFilter.meetClosure_singleton 𝕜 E)]
  ext G
  change toMaximalBirkhoffJamesFilter 𝕜 E G =
    toMaximalBirkhoffJamesFilter 𝕜 E F ↔ _
  exact eq_comm.trans (toMaximalBirkhoffJamesFilter_eq_iff 𝕜 E F G)

/-- The actual cone map sends first closure onto first closure. -/
theorem image_toMaximalBirkhoffJamesFilter_joinClosure
    (S : Set (MaximalUnitBallFace 𝕜 E)) :
    (toMaximalBirkhoffJamesFilter 𝕜 E) '' joinClosure 𝕜 E S =
      MaximalBirkhoffJamesFilter.joinClosure 𝕜 E
        ((toMaximalBirkhoffJamesFilter 𝕜 E) '' S) :=
  ClosureOperator.image_induced (MaximalBirkhoffJamesFilter.joinClosure 𝕜 E)
    (toMaximalBirkhoffJamesFilter 𝕜 E)
    (toMaximalBirkhoffJamesFilter_surjective 𝕜 E) S

/-- The actual cone map sends second closure onto second closure, also for the
empty family. -/
theorem image_toMaximalBirkhoffJamesFilter_meetClosure
    (S : Set (MaximalUnitBallFace 𝕜 E)) :
    (toMaximalBirkhoffJamesFilter 𝕜 E) '' meetClosure 𝕜 E S =
      MaximalBirkhoffJamesFilter.meetClosure 𝕜 E
        ((toMaximalBirkhoffJamesFilter 𝕜 E) '' S) :=
  ClosureOperator.image_induced (MaximalBirkhoffJamesFilter.meetClosure 𝕜 E)
    (toMaximalBirkhoffJamesFilter 𝕜 E)
    (toMaximalBirkhoffJamesFilter_surjective 𝕜 E) S

end MaximalUnitBallFace

end NormedSpace

namespace NormedSpace.MaximalUnitBallFace

section Complex

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [Nontrivial A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [Nontrivial B]

/-- One literal-face equivalence preserves both raw closure operators. -/
def PreservesClosures (e : MaximalUnitBallFace ℂ A ≃ MaximalUnitBallFace ℂ B) : Prop :=
  ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) e ∧
    ClosureOperator.IsClosureEquiv (meetClosure ℂ A) (meetClosure ℂ B) e

/-- Transport the filter coordinate by the specified equivalence and retain the
unit scalar coordinate. -/
def equivOfMaximalBirkhoffJamesFilterEquiv
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B) :
    MaximalUnitBallFace ℂ A ≃ MaximalUnitBallFace ℂ B :=
  (equivMaximalBirkhoffJamesFilterProdUnitScalars ℂ A).trans
    ((Equiv.prodCongr h (Equiv.refl {a : ℂ // ‖a‖ = 1})).trans
      (equivMaximalBirkhoffJamesFilterProdUnitScalars ℂ B).symm)

/-- The constructed literal-face equivalence lies over the original filter
equivalence. -/
theorem toMaximalBirkhoffJamesFilter_equivOfMaximalBirkhoffJamesFilterEquiv
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (F : MaximalUnitBallFace ℂ A) :
    toMaximalBirkhoffJamesFilter ℂ B (equivOfMaximalBirkhoffJamesFilterEquiv h F) =
      h (toMaximalBirkhoffJamesFilter ℂ A F) := by
  let cA := equivMaximalBirkhoffJamesFilterProdUnitScalars ℂ A
  let cB := equivMaximalBirkhoffJamesFilterProdUnitScalars ℂ B
  change toMaximalBirkhoffJamesFilter ℂ B
      (cB.symm (h (cA F).1, (cA F).2)) = h (toMaximalBirkhoffJamesFilter ℂ A F)
  calc
    toMaximalBirkhoffJamesFilter ℂ B (cB.symm (h (cA F).1, (cA F).2)) =
        (cB (cB.symm (h (cA F).1, (cA F).2))).1 :=
      (equivMaximalBirkhoffJamesFilterProdUnitScalars_fst ℂ B _).symm
    _ = h (cA F).1 := congrArg Prod.fst (cB.apply_symm_apply _)
    _ = h (toMaximalBirkhoffJamesFilter ℂ A F) :=
      congrArg h (equivMaximalBirkhoffJamesFilterProdUnitScalars_fst ℂ A F)

/-- Both raw closures are preserved by the same constructed literal-face map. -/
theorem preservesClosures_equivOfMaximalBirkhoffJamesFilterEquiv
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    (hh : MaximalBirkhoffJamesFilter.PreservesClosures h) :
    PreservesClosures (equivOfMaximalBirkhoffJamesFilterEquiv h) := by
  exact ⟨hh.1.induced
      (toMaximalBirkhoffJamesFilter_equivOfMaximalBirkhoffJamesFilterEquiv h),
    hh.2.induced
      (toMaximalBirkhoffJamesFilter_equivOfMaximalBirkhoffJamesFilterEquiv h)⟩

/-- Preservation of singleton join closures makes the image filter independent
of the literal face chosen in a fiber. -/
private theorem toMaximalBirkhoffJamesFilter_eq_of_joinClosureEquiv
    (e : MaximalUnitBallFace ℂ A ≃ MaximalUnitBallFace ℂ B)
    (he : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) e)
    {F G : MaximalUnitBallFace ℂ A}
    (hFG : toMaximalBirkhoffJamesFilter ℂ A F = toMaximalBirkhoffJamesFilter ℂ A G) :
    toMaximalBirkhoffJamesFilter ℂ B (e F) = toMaximalBirkhoffJamesFilter ℂ B (e G) := by
  have hF : F ∈ joinClosure ℂ A {G} := by
    rw [joinClosure_apply, Set.image_singleton,
      MaximalBirkhoffJamesFilter.joinClosure_singleton]
    exact hFG
  have hF' : e F ∈ joinClosure ℂ B {e G} := by
    rw [← Set.image_singleton, ← he {G}]
    exact ⟨F, hF, rfl⟩
  simpa only [joinClosure_apply, Set.image_singleton,
    MaximalBirkhoffJamesFilter.joinClosure_singleton,
    Set.mem_preimage, Set.mem_singleton_iff] using hF'

/-- Descend a literal-face equivalence by applying it to the chosen face in
each filter fiber. Its inverse uses the actual inverse literal-face map. -/
def maximalBirkhoffJamesFilterEquivOfEquiv
    (e : MaximalUnitBallFace ℂ A ≃ MaximalUnitBallFace ℂ B)
    (he : PreservesClosures e) :
    MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B where
  toFun U := toMaximalBirkhoffJamesFilter ℂ B
    (e (ofMaximalBirkhoffJamesFilter ℂ A U))
  invFun V := toMaximalBirkhoffJamesFilter ℂ A
    (e.symm (ofMaximalBirkhoffJamesFilter ℂ B V))
  left_inv U := by
    have h := toMaximalBirkhoffJamesFilter_eq_of_joinClosureEquiv e.symm he.1.symm
      (toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter ℂ B
        (toMaximalBirkhoffJamesFilter ℂ B (e (ofMaximalBirkhoffJamesFilter ℂ A U))))
    simpa only [e.symm_apply_apply,
      toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter] using h
  right_inv V := by
    have h := toMaximalBirkhoffJamesFilter_eq_of_joinClosureEquiv e he.1
      (toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter ℂ A
        (toMaximalBirkhoffJamesFilter ℂ A (e.symm (ofMaximalBirkhoffJamesFilter ℂ B V))))
    simpa only [e.apply_symm_apply,
      toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter] using h

/-- The descended map agrees with the literal-face map on every representative. -/
theorem maximalBirkhoffJamesFilterEquivOfEquiv_apply
    (e : MaximalUnitBallFace ℂ A ≃ MaximalUnitBallFace ℂ B)
    (he : PreservesClosures e) (F : MaximalUnitBallFace ℂ A) :
    maximalBirkhoffJamesFilterEquivOfEquiv e he (toMaximalBirkhoffJamesFilter ℂ A F) =
      toMaximalBirkhoffJamesFilter ℂ B (e F) := by
  exact toMaximalBirkhoffJamesFilter_eq_of_joinClosureEquiv e he.1
    (toMaximalBirkhoffJamesFilter_ofMaximalBirkhoffJamesFilter ℂ A
      (toMaximalBirkhoffJamesFilter ℂ A F))

/-- The same descended filter equivalence preserves both raw closures. -/
theorem preservesClosures_maximalBirkhoffJamesFilterEquivOfEquiv
    (e : MaximalUnitBallFace ℂ A ≃ MaximalUnitBallFace ℂ B)
    (he : PreservesClosures e) :
    MaximalBirkhoffJamesFilter.PreservesClosures
      (maximalBirkhoffJamesFilterEquivOfEquiv e he) := by
  have hcomm : ∀ F : MaximalUnitBallFace ℂ A,
      toMaximalBirkhoffJamesFilter ℂ B (e F) =
        maximalBirkhoffJamesFilterEquivOfEquiv e he
          (toMaximalBirkhoffJamesFilter ℂ A F) :=
    fun F => (maximalBirkhoffJamesFilterEquivOfEquiv_apply e he F).symm
  exact ⟨ClosureOperator.IsClosureEquiv.of_induced
      (toMaximalBirkhoffJamesFilter_surjective ℂ A)
      (toMaximalBirkhoffJamesFilter_surjective ℂ B) he.1 hcomm,
    ClosureOperator.IsClosureEquiv.of_induced
      (toMaximalBirkhoffJamesFilter_surjective ℂ A)
      (toMaximalBirkhoffJamesFilter_surjective ℂ B) he.2 hcomm⟩

/-- For nontrivial complex normed spaces, simultaneous equivalence of the two
raw literal-face closures is equivalent to simultaneous filter equivalence. -/
theorem exists_preservesClosures_iff :
    (∃ e : MaximalUnitBallFace ℂ A ≃ MaximalUnitBallFace ℂ B, PreservesClosures e) ↔
      ∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
        MaximalBirkhoffJamesFilter.PreservesClosures h := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨maximalBirkhoffJamesFilterEquivOfEquiv e he,
      preservesClosures_maximalBirkhoffJamesFilterEquivOfEquiv e he⟩
  · rintro ⟨h, hh⟩
    exact ⟨equivOfMaximalBirkhoffJamesFilterEquiv h,
      preservesClosures_equivOfMaximalBirkhoffJamesFilterEquiv hh⟩

end Complex

end NormedSpace.MaximalUnitBallFace
