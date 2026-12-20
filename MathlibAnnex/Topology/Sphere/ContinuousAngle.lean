/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Topology.Covering.TwoOpenSets
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

/-!
# Continuous angles on the actual three-sphere

Two stereographic punctures are contractible. Their overlap is the continuous
image of a punctured three-dimensional vector space and hence path connected.
The two lifts through the existing covering `Circle.exp` are prescribed the
same value at one overlap point. Covering-lift uniqueness, followed by gluing,
supplies the angle on the whole sphere. No simply-connected-sphere theorem is
assumed, and no angle-existence field is introduced.
-/

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Topology RealInnerProductSpace

universe u

namespace Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual punctured unit sphere is the orthogonal complement of its
deleted pole, using the fixed stereographic homeomorphism. -/
def unitSpherePunctureHomeomorph (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (v : E))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ ((ℝ ∙ (v : E))ᗮ))

@[simp] theorem unitSpherePunctureHomeomorph_apply (v : sphere (0 : E) 1)
    (x : ({v}ᶜ : Set (sphere (0 : E) 1))) :
    unitSpherePunctureHomeomorph v x = stereographic (norm_eq_of_mem_sphere v) x.val := rfl

theorem contractibleSpace_unitSphere_puncture (v : sphere (0 : E) 1) :
    ContractibleSpace ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (unitSpherePunctureHomeomorph v).contractibleSpace

theorem locallyPathConnectedSpace_unitSphere_puncture (v : sphere (0 : E) 1) :
    LocallyPathConnectedSpace ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (unitSpherePunctureHomeomorph v).symm.locallyPathConnectedSpace

/-- The overlap of the north and south punctures is path connected. The
dimension computation is internal and does not replace this set by a model. -/
theorem isPathConnected_unitSphere_compl_antipodes_of_finrank_eq_four
    (hdim : Module.finrank ℝ E = 4) (v : sphere (0 : E) 1) :
    IsPathConnected (({v}ᶜ ∩ {-v}ᶜ) : Set (sphere (0 : E) 1)) := by
  classical
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hdim]; norm_num)
  letI : Fact (Module.finrank ℝ E = 3 + 1) := ⟨hdim⟩
  let O := (ℝ ∙ (v : E))ᗮ
  have hv0 : (v : E) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [norm_eq_of_mem_sphere v]; exact one_ne_zero)
  have hdimO : Module.finrank ℝ O = 3 :=
    Submodule.finrank_orthogonal_span_singleton (n := 3) hv0
  have hRankO : 1 < Module.rank ℝ O := by
    rw [← Module.finrank_eq_rank, hdimO]
    norm_num
  let e := unitSpherePunctureHomeomorph v
  let w : ({v}ᶜ : Set (sphere (0 : E) 1)) :=
    ⟨-v, by simpa only [mem_compl_iff, mem_singleton_iff] using
      (ne_neg_of_mem_unit_sphere ℝ v).symm⟩
  have hw : e w = 0 := stereographic_apply_neg v
  let k : O → sphere (0 : E) 1 := fun z => (e.symm z).val
  have hk : Continuous k := continuous_subtype_val.comp e.symm.continuous
  have himage : k '' ({0}ᶜ : Set O) = ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(e.symm z).property, ?_⟩
      change k z ≠ -v
      intro h
      have he : e.symm z = w := Subtype.ext h
      have hz0 : z = 0 := by
        have hh := congrArg e he
        simpa only [e.apply_symm_apply, hw] using hh
      exact hz hz0
    · rintro ⟨hxv, hxw⟩
      let x' : ({v}ᶜ : Set (sphere (0 : E) 1)) := ⟨x, hxv⟩
      refine ⟨e x', ?_, ?_⟩
      · change e x' ≠ 0
        intro hx0
        have he : x' = w := e.injective (hx0.trans hw.symm)
        exact hxw (congrArg Subtype.val he)
      · exact congrArg Subtype.val (e.symm_apply_apply x')
  rw [← himage]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hRankO (0 : O)).image hk

/-- Any continuous circle-valued map on the literal four-dimensional unit
sphere lifts to a real angle. Both local lifts have one common prescribed
value, so their overlap agreement follows from covering uniqueness. -/
theorem exists_continuousMap_angle_unitSphere_of_finrank_eq_four
    (hdim : Module.finrank ℝ E = 4) (v : sphere (0 : E) 1)
    (f : C(sphere (0 : E) 1, Circle)) :
    ∃ θ : C(sphere (0 : E) 1, ℝ), Circle.exp ∘ θ = f := by
  let U : Set (sphere (0 : E) 1) := {v}ᶜ
  let V : Set (sphere (0 : E) 1) := {-v}ᶜ
  letI : ContractibleSpace U := contractibleSpace_unitSphere_puncture v
  letI : ContractibleSpace V := contractibleSpace_unitSphere_puncture (-v)
  letI : LocallyPathConnectedSpace U := locallyPathConnectedSpace_unitSphere_puncture v
  letI : LocallyPathConnectedSpace V := locallyPathConnectedSpace_unitSphere_puncture (-v)
  have hUV : IsPathConnected (U ∩ V) :=
    isPathConnected_unitSphere_compl_antipodes_of_finrank_eq_four hdim v
  obtain ⟨x₀, hx₀⟩ := hUV.nonempty
  have hcover : U ∪ V = univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x = v
    · right
      change x ≠ -v
      simpa only [hx] using ne_neg_of_mem_unit_sphere ℝ v
    · exact Or.inl hx
  obtain ⟨θ, -, hθ⟩ := Circle.isCoveringMap_exp.exists_continuousMap_lift_of_two_open_cover
    U V isOpen_compl_singleton isOpen_compl_singleton hcover hUV.isConnected.isPreconnected
    x₀ hx₀ f (Complex.arg (f x₀)) (Circle.exp_arg (f x₀))
  exact ⟨θ, hθ⟩

end Metric

namespace Complex

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The original complex-valued phase has a continuous real angle on the
actual sphere. Nontriviality and finite dimensionality are derived from the
stated numerical dimension, and no point or local lift is an input. -/
theorem exists_continuous_angle_unitSphere_of_finrank_eq_four
    (hdim : Module.finrank ℝ E = 4)
    (f : Metric.sphere (0 : E) 1 → ℂ) (hf : Continuous f)
    (hunit : ∀ x, ‖f x‖ = 1) :
    ∃ θ : Metric.sphere (0 : E) 1 → ℝ, Continuous θ ∧
      ∀ x, Complex.exp ((θ x : ℂ) * Complex.I) = f x := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let v₀ : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
    exact mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
  let fC : C(Metric.sphere (0 : E) 1, Circle) :=
    ⟨fun x => ⟨f x, by simpa [Submonoid.unitSphere] using hunit x⟩, hf.subtype_mk (fun x => by simpa [Submonoid.unitSphere] using hunit x)⟩
  obtain ⟨θ, hθ⟩ := Metric.exists_continuousMap_angle_unitSphere_of_finrank_eq_four hdim v₀ fC
  refine ⟨θ, θ.continuous, fun x => ?_⟩
  exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hθ x)

/-- The concrete three-sphere bridge used by the PU(2) obstruction. -/
theorem exists_continuous_angle_sphere_three
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ) (hf : Continuous f)
    (hunit : ∀ x, ‖f x‖ = 1) :
    ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ, Continuous θ ∧
      ∀ x, Complex.exp ((θ x : ℂ) * Complex.I) = f x :=
  exists_continuous_angle_unitSphere_of_finrank_eq_four
    (by simp only [finrank_euclideanSpace, Fintype.card_fin]) f hf hunit

end Complex
