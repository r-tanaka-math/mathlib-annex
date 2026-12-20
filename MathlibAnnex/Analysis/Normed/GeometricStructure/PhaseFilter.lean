/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterSpaceEquiv
public import MathlibAnnex.Analysis.Normed.GeometricStructure.UnitScalarFaces

/-!
# Maximal filters and unit-scalar classes of maximal faces

The existing phase quotient of maximal faces is equivalent to the carrier of
maximal Birkhoff-James filters through the geometric structure space. The
filter associated with a literal face consists exactly of the scalar
multiples of its members. Its right kernel is the original union of support
kernels of that face.

The scalar-multiple formula uses a nonempty supporting face. A contractive
functional need not attain its norm, so nonemptiness is kept explicit in the
general norm-attainment lemma.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

universe u v

namespace NormedSpace

variable (𝕜 : Type v) [RCLike 𝕜]

section Seminormed

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Taking scalar multiples does not change the right Birkhoff-James polar. -/
theorem birkhoffJamesKernel_scalarMultiples (S : Set E) :
    birkhoffJamesKernel 𝕜 {x : E | ∃ a : 𝕜, ∃ y ∈ S, a • y = x} =
      birkhoffJamesKernel 𝕜 S := by
  ext x
  constructor
  · intro hx y hy
    exact hx y ⟨1, y, hy, one_smul 𝕜 y⟩
  · rintro hx y ⟨a, z, hz, rfl⟩
    simpa only [one_smul] using (hx z hz).smul a 1

end Seminormed

section Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A contractive functional's absolute norm-attainment set consists of the
scalar multiples of its value-one face when that face is nonempty. -/
theorem absoluteNormAttainmentSet_eq_scalarMultiples_unitBallSupportFace
    {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1)
    (hne : (unitBallSupportFace 𝕜 f).Nonempty) :
    absoluteNormAttainmentSet 𝕜 f =
      {x : E | ∃ a : 𝕜, ∃ y ∈ unitBallSupportFace 𝕜 f, a • y = x} := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  ext x
  constructor
  · intro hx
    by_cases hx₀ : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact ⟨0, y, hy, by simp only [zero_smul, hx₀]⟩
    · have hfx : f x ≠ 0 := norm_ne_zero_iff.mp
        (hx.trans_ne (norm_ne_zero_iff.mpr hx₀))
      refine ⟨f x, (f x)⁻¹ • x,
        inv_apply_smul_mem_unitBallSupportFace 𝕜 ⟨hf, hx⟩ hx₀, ?_⟩
      simp only [smul_smul, mul_inv_cancel₀ hfx, one_smul]
  · rintro ⟨a, y, hy, rfl⟩
    have hynorm : ‖y‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        unitBallSupportFace_subset_sphere 𝕜 hf hy
    change ‖f (a • y)‖ = ‖a • y‖
    rw [map_smul, smul_eq_mul, hy.2, mul_one, norm_smul, hynorm, mul_one]

end Normed

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

namespace MaximalUnitBallFace

/-- The maximal filter determined by a literal maximal face, through the
original face-kernel map and the inverse maximal-filter presentation. -/
def toMaximalBirkhoffJamesFilter (F : MaximalUnitBallFace 𝕜 E) :
    MaximalBirkhoffJamesFilter 𝕜 E :=
  (MaximalBirkhoffJamesFilter.equivGeometricStructureSpace 𝕜 E).symm
    (toGeometricStructureSpace 𝕜 E F)

/-- The associated filter has exactly the original support-kernel union. -/
@[simp]
theorem birkhoffJamesKernel_toMaximalBirkhoffJamesFilter
    (F : MaximalUnitBallFace 𝕜 E) :
    birkhoffJamesKernel 𝕜 (toMaximalBirkhoffJamesFilter 𝕜 E F : Set E) =
      supportKernelUnion 𝕜 F.val :=
  MaximalBirkhoffJamesFilter.birkhoffJamesKernel_equivGeometricStructureSpace_symm
    𝕜 E (toGeometricStructureSpace 𝕜 E F)

/-- A supporting functional of the same face can be chosen to have norm one
and to absolutely norm every member of its associated maximal filter. -/
theorem exists_supportFunctionals_eq_absoluteNormAttainmentSet
    (F : MaximalUnitBallFace 𝕜 E) :
    ∃ f : StrongDual 𝕜 E, ‖f‖ = 1 ∧ f ∈ supportFunctionals 𝕜 F.val ∧
      (toMaximalBirkhoffJamesFilter 𝕜 E F : Set E) =
        absoluteNormAttainmentSet 𝕜 f := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨U, hFU, hU, hUI⟩ := F.property.exists_isMaximalBirkhoffJamesFilter 𝕜
  have hUV : U = (toMaximalBirkhoffJamesFilter 𝕜 E F : Set E) :=
    hU.eq_of_kernel_subset 𝕜 (toMaximalBirkhoffJamesFilter 𝕜 E F).isMaximal
      (by rw [hUI, birkhoffJamesKernel_toMaximalBirkhoffJamesFilter])
  obtain ⟨f, hf⟩ := hU.1.exists_common_absoluteNormingFunctional 𝕜
  obtain ⟨a, ha, haf⟩ := exists_norm_eq_one_smul_mem_supportFunctionals 𝕜
    F.property.nonempty F.property.convex F.property.subset_sphere
    (fun x hx => hf x (hFU hx))
  have hag : ∀ x ∈ U, a • f ∈ absoluteNormingFunctionals 𝕜 x := by
    intro x hx
    refine ⟨?_, ?_⟩
    · simpa only [norm_smul, ha, one_mul] using (hf x hx).1
    · change ‖a * f x‖ = ‖x‖
      rw [norm_mul, ha, one_mul, (hf x hx).2]
  exact ⟨a • f, hU.norm_eq_one 𝕜 hag, haf,
    hUV.symm.trans (hU.eq_absoluteNormAttainmentSet 𝕜 hag)⟩

/-- The actual carrier is the set of scalar multiples of the literal face. -/
theorem coe_toMaximalBirkhoffJamesFilter (F : MaximalUnitBallFace 𝕜 E) :
    (toMaximalBirkhoffJamesFilter 𝕜 E F : Set E) =
      {x : E | ∃ a : 𝕜, ∃ y ∈ F.val, a • y = x} := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨f, hfnorm, hf, hU⟩ :=
    exists_supportFunctionals_eq_absoluteNormAttainmentSet 𝕜 E F
  have hF : F.val = unitBallSupportFace 𝕜 f := F.property.eq_unitBallSupportFace 𝕜 hf
  have hne : (unitBallSupportFace 𝕜 f).Nonempty := hF ▸ F.property.nonempty
  rw [hU, hF]
  exact absoluteNormAttainmentSet_eq_scalarMultiples_unitBallSupportFace 𝕜 hfnorm.le hne

omit [Nontrivial E] in
/-- The scalar-multiple cone has the literal face's right kernel, which is
the union of its support kernels. -/
theorem birkhoffJamesKernel_scalarMultiples_eq_supportKernelUnion
    (F : MaximalUnitBallFace 𝕜 E) :
    birkhoffJamesKernel 𝕜 {x : E | ∃ a : 𝕜, ∃ y ∈ F.val, a • y = x} =
      supportKernelUnion 𝕜 F.val := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  rw [birkhoffJamesKernel_scalarMultiples]
  exact birkhoffJamesKernel_eq_supportKernelUnion 𝕜
    F.property.nonempty F.property.convex F.property.subset_sphere

/-- The existing unit-scalar quotient is equivalent to maximal filters. -/
def quotientEquivMaximalBirkhoffJamesFilter :
    Quotient (unitScalarSetoid 𝕜 E) ≃ MaximalBirkhoffJamesFilter 𝕜 E :=
  (quotientEquivGeometricStructureSpace 𝕜 E).trans
    (MaximalBirkhoffJamesFilter.equivGeometricStructureSpace 𝕜 E).symm

/-- Evaluating at a representative gives the literal face-to-filter map. -/
@[simp]
theorem quotientEquivMaximalBirkhoffJamesFilter_mk (F : MaximalUnitBallFace 𝕜 E) :
    quotientEquivMaximalBirkhoffJamesFilter 𝕜 E
        (Quotient.mk (unitScalarSetoid 𝕜 E) F) =
      toMaximalBirkhoffJamesFilter 𝕜 E F := rfl

/-- At a representative, the quotient equivalence has the actual scalar
cone as its carrier. -/
theorem coe_quotientEquivMaximalBirkhoffJamesFilter_mk (F : MaximalUnitBallFace 𝕜 E) :
    (quotientEquivMaximalBirkhoffJamesFilter 𝕜 E
        (Quotient.mk (unitScalarSetoid 𝕜 E) F) : Set E) =
      {x : E | ∃ a : 𝕜, ∃ y ∈ F.val, a • y = x} := by
  rw [quotientEquivMaximalBirkhoffJamesFilter_mk, coe_toMaximalBirkhoffJamesFilter]

/-- Two literal faces give the same maximal filter exactly when they belong
to the same existing unit-scalar orbit. -/
theorem toMaximalBirkhoffJamesFilter_eq_iff (F G : MaximalUnitBallFace 𝕜 E) :
    toMaximalBirkhoffJamesFilter 𝕜 E F = toMaximalBirkhoffJamesFilter 𝕜 E G ↔
      ∃ a : 𝕜, ‖a‖ = 1 ∧ (fun x : E => a • x) '' F.val = G.val := by
  constructor
  · intro h
    exact (toGeometricStructureSpace_eq_iff 𝕜 E F G).mp
      ((MaximalBirkhoffJamesFilter.equivGeometricStructureSpace 𝕜 E).symm.injective h)
  · intro h
    exact congrArg (MaximalBirkhoffJamesFilter.equivGeometricStructureSpace 𝕜 E).symm
      ((toGeometricStructureSpace_eq_iff 𝕜 E F G).mpr h)

end MaximalUnitBallFace

end NormedSpace
