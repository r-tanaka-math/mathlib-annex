/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.LeftSupport
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Open full-bidual projections and closed left ideals

The actual inverse image of the right principal operator ideal is a
closed left ideal of the original algebra. For open projections, its
specified support is proved to be the same projection. Together with
the support reconstruction theorem this gives an actual equivalence,
including both inverse equations and the zero/whole boundaries.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open Filter Set Topology CFC
open scoped CStarAlgebra InnerProduct ComplexOrder
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The original elements fixed by right multiplication by the displayed
literal-bidual element, expressed in the faithful actual envelope. -/
def projectionLeftIdeal (p : StrongDual ℂ (StrongDual ℂ A)) : ClosedLeftIdeal A :=
  let make (B : Type u) [CStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (q : B) : ClosedLeftIdeal A :=
    { toSubmodule :=
        { carrier := {a | f a * q = f a}
          zero_mem' := by
            change f 0 * q = f 0
            rw [map_zero, zero_mul]
          add_mem' := by
            intro a b ha hb
            change f a * q = f a at ha
            change f b * q = f b at hb
            change f (a + b) * q = f (a + b)
            rw [map_add, add_mul, ha, hb]
          smul_mem' := by
            intro c a ha
            change f a * q = f a at ha
            change f (c • a) * q = f (c • a)
            rw [map_smul, smul_mul_assoc, ha] }
      mul_mem_left' := by
        intro a b hb
        change f b * q = f b at hb
        change f (a * b) * q = f (a * b)
        rw [map_mul, mul_assoc, hb]
      isClosed' := isClosed_eq ((map_continuous f).mul continuous_const) (map_continuous f) }
  make (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra
    (envelopingInclusion (A := A)) (bidualEnvelopingEquiv (A := A) p)

@[simp]
theorem mem_projectionLeftIdeal (p : StrongDual ℂ (StrongDual ℂ A)) (a : A) :
    a ∈ projectionLeftIdeal p ↔
      envelopingInclusion (A := A) a * bidualEnvelopingEquiv (A := A) p = envelopingInclusion (A := A) a := Iff.rfl

theorem mem_projectionLeftIdeal_iff_arensProduct
    (p : StrongDual ℂ (StrongDual ℂ A)) (a : A) :
    a ∈ projectionLeftIdeal p ↔
      arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a) p =
        NormedSpace.inclusionInDoubleDual ℂ A a := by
  rw [mem_projectionLeftIdeal]
  constructor
  · intro h
    apply (bidualEnvelopingEquiv (A := A)).injective
    simpa only [bidualEnvelopingEquiv_arensProduct, bidualEnvelopingEquiv_canonical] using h
  · intro h
    simpa only [bidualEnvelopingEquiv_arensProduct, bidualEnvelopingEquiv_canonical] using
      congrArg (bidualEnvelopingEquiv (A := A)) h

/-- Recovery retains the original carrier rather than only its pure-state hull. -/
@[simp]
theorem projectionLeftIdeal_support (L : ClosedLeftIdeal A) :
    projectionLeftIdeal L.support = L := by
  apply ClosedLeftIdeal.ext
  intro a
  refine (mem_projectionLeftIdeal L.support a).trans ?_
  refine Iff.trans ?_ (L.mem_iff_envelopingInclusion_mul_support a).symm
  exact Iff.of_eq (congrArg (fun x => envelopingInclusion (A := A) a * x =
    envelopingInclusion (A := A) a) L.bidualEnvelopingEquiv_support)

/-- A positive open-projection approximant is fixed on both sides by the
same open projection and lies in its actual original-algebra left ideal. -/
theorem mem_projectionLeftIdeal_of_open_term
    (p : StrongDual ℂ (StrongDual ℂ A)) (hp : IsStarProjection p)
    (s : Set A) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (hpos : ∀ a ∈ s, 0 ≤ a)
    (hlim : Tendsto (fun a : s => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A a.val)) atTop
      (𝓝 (StrongDual.toWeakDual p))) (a : s) : a.val ∈ projectionLeftIdeal p := by
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (pi : NonUnitalCStarRepresentation A H)
      (hproj : _root_.IsStarProjection (extension pi p)) :
      pi a.val * extension pi p = pi a.val := by
    have hmono : Monotone (fun b : s => pi b.val) :=
      fun _ _ h => (OrderHomClass.mono pi) h
    have hwot : Tendsto (fun b : s => ContinuousLinearMapWOT.ofCLM (pi b.val)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi p))) := by
      simpa only [Function.comp_def, StrongDual.toStrongDual_toWeakDual, extension_canonical] using!
        ((extension_weakStar_wotContinuous pi).continuousAt.tendsto.comp hlim)
    have hle : pi a.val ≤ extension pi p :=
      (ContinuousLinearMap.isLUB_of_tendsto_wot_of_monotone hmono hwot).1 (Set.mem_range_self a)
    have hpositive : 0 ≤ pi a.val := by
      simpa only [map_zero] using (OrderHomClass.mono pi) (hpos a.val a.property)
    exact (hproj.mul_right_and_mul_left_of_nonneg_of_le hpositive hle).1
  have hP : _root_.IsStarProjection (bidualEnvelopingEquiv (A := A) p) := hp
  have hproj := hP.map (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra.subtype
  have h := bridge (UniversalHilbertSpace A) (universalRepresentation (A := A)) hproj
  exact (mem_projectionLeftIdeal p a.val).mpr (Subtype.ext h)

/-- Every actual open projection is the specified support of its original
closed left ideal. The proof retains the given weak-star net and projection. -/
theorem support_projectionLeftIdeal {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannOpen p) : (projectionLeftIdeal p).support = p := by
  obtain ⟨hp, s, hne, hdir, hpos, hlim⟩ := hp
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  let L := projectionLeftIdeal p
  let P := bidualEnvelopingEquiv (A := A) p
  have hP : _root_.IsStarProjection P := hp
  have hL : _root_.IsStarProjection L.envelopingSupport := L.isStarProjection_envelopingSupport
  apply (bidualEnvelopingEquiv (A := A)).injective
  refine L.bidualEnvelopingEquiv_support.trans ?_
  refine le_antisymm ?_ ?_
  · let M := envelopingVonNeumannAlgebra (A := A)
    refine M.iSupProjection_le
      (fun a : L.starSubalgebra => M.leftSupport (envelopingInclusion (A := A) a.val))
      (fun a => M.isStarProjection_leftSupport (envelopingInclusion (A := A) a.val)) hP ?_
    intro a
    refine (M.leftSupport_le_iff (envelopingInclusion (A := A) a.val) hP).mpr ?_
    have hstar := (mem_projectionLeftIdeal p (star a.val)).mp a.property.2
    have flip (B : Type u) [CStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (x : B)
        (hx : _root_.IsStarProjection x) (b : A) (h : f (star b) * x = f (star b)) :
        x * f b = f b := by
      simpa only [star_mul, hx.isSelfAdjoint.star_eq, ← map_star, star_star] using congrArg star h
    exact flip M.toStarSubalgebra (envelopingInclusion (A := A)) P hP a.val hstar
  · have toLe (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) (r t : M.toStarSubalgebra)
        (hr : _root_.IsStarProjection r) (ht : _root_.IsStarProjection t)
        (he : t * r = r) : r ≤ t := by
      letI : StarOrderedRing M.toStarSubalgebra := Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
      exact (hr.le_iff_mul_eq_right ht).mpr he
    refine toLe (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
      P L.envelopingSupport hP hL ?_
    have absorb (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (pi : NonUnitalCStarRepresentation A H) (Q : H →L[ℂ] H)
        (hfix : ∀ a : s, Q * pi a.val = pi a.val) : Q * extension pi p = extension pi p := by
      have hwot : Tendsto (fun a : s => ContinuousLinearMapWOT.ofCLM (pi a.val)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi p))) := by
        simpa only [Function.comp_def, StrongDual.toStrongDual_toWeakDual, extension_canonical] using!
          ((extension_weakStar_wotContinuous pi).continuousAt.tendsto.comp hlim)
      have hm : Monotone (fun a : s => pi a.val) := fun _ _ h => (OrderHomClass.mono pi) h
      have hpositive : ∀ a : s, 0 ≤ pi a.val := by
        intro a
        simpa only [map_zero] using (OrderHomClass.mono pi) (hpos a.val a.property)
      have hs := ContinuousLinearMap.stronglyConverges_of_monotone_of_tendsto_wot hm hpositive hwot
      apply ContinuousLinearMap.ext
      intro xi
      apply tendsto_nhds_unique_of_eventuallyEq
        (Q.continuous.continuousAt.tendsto.comp (hs xi)) (hs xi)
      exact Eventually.of_forall fun a => congrArg (fun T : H →L[ℂ] H => T xi) (hfix a)
    have hfix : ∀ a : s, (L.envelopingSupport : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A) *
        universalRepresentation (A := A) a.val = universalRepresentation (A := A) a.val := by
      intro a
      have haL : a.val ∈ L := mem_projectionLeftIdeal_of_open_term p hp s hne hdir hpos hlim a
      have hstar : star a.val ∈ L := by simpa only [(hpos a.val a.property).star_eq] using haL
      exact congrArg Subtype.val (subalgebraEnvelopingSupport_mul L.starSubalgebra ⟨a.val, haL, hstar⟩)
    have result := absorb (UniversalHilbertSpace A) (universalRepresentation (A := A))
      L.envelopingSupport hfix
    exact Subtype.ext result

/-- Actual support/left-ideal equivalence, with the same two inverse maps. -/
def openProjectionEquivClosedLeftIdeal :
    {p : StrongDual ℂ (StrongDual ℂ A) // IsAkemannOpen p} ≃ ClosedLeftIdeal A where
  toFun p := projectionLeftIdeal p.val
  invFun L := ⟨L.support, L.isAkemannOpen_support⟩
  left_inv p := Subtype.ext (support_projectionLeftIdeal p.property)
  right_inv L := projectionLeftIdeal_support L

@[simp]
theorem openProjectionEquivClosedLeftIdeal_apply
    (p : {p : StrongDual ℂ (StrongDual ℂ A) // IsAkemannOpen p}) :
    openProjectionEquivClosedLeftIdeal p = projectionLeftIdeal p.val := rfl

@[simp]
theorem openProjectionEquivClosedLeftIdeal_symm_apply (L : ClosedLeftIdeal A) :
    (openProjectionEquivClosedLeftIdeal.symm L).val = L.support := rfl

/-- The original unbundled map is injective on actual open projections. -/
theorem injOn_projectionLeftIdeal_openProjections :
    Set.InjOn (projectionLeftIdeal (A := A)) {p | IsAkemannOpen p} := by
  intro p hp q hq h
  rw [← support_projectionLeftIdeal hp, ← support_projectionLeftIdeal hq, h]

/-- Its actual image contains every original closed left ideal. -/
theorem image_projectionLeftIdeal_openProjections :
    projectionLeftIdeal '' {p : StrongDual ℂ (StrongDual ℂ A) | IsAkemannOpen p} =
      Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro L
  exact ⟨L.support, L.isAkemannOpen_support, projectionLeftIdeal_support L⟩

/-- Complement gives the corresponding actual closed full-bidual support
equivalence. The inverse remains the complement of the specified support. -/
def closedProjectionEquivClosedLeftIdeal :
    {p : StrongDual ℂ (StrongDual ℂ A) // IsAkemannClosed p} ≃ ClosedLeftIdeal A where
  toFun p := projectionLeftIdeal (complement p.val)
  invFun L := ⟨complement L.support,
    (isAkemannClosed_complement_iff L.support).mpr L.isAkemannOpen_support⟩
  left_inv p := Subtype.ext ((congrArg complement (support_projectionLeftIdeal
    (p := complement p.val) p.property)).trans (complement_complement p.val))
  right_inv L := (congrArg projectionLeftIdeal (complement_complement L.support)).trans
    (projectionLeftIdeal_support L)

@[simp]
theorem closedProjectionEquivClosedLeftIdeal_apply
    (p : {p : StrongDual ℂ (StrongDual ℂ A) // IsAkemannClosed p}) :
    closedProjectionEquivClosedLeftIdeal p = projectionLeftIdeal (complement p.val) := rfl

@[simp]
theorem closedProjectionEquivClosedLeftIdeal_symm_apply (L : ClosedLeftIdeal A) :
    (closedProjectionEquivClosedLeftIdeal.symm L).val = complement L.support := rfl

/-- The closed-projection convention is exactly the right annihilator,
whereas the open support convention is the right fixed-point space. -/
theorem mem_closedProjectionEquivClosedLeftIdeal
    (p : {p : StrongDual ℂ (StrongDual ℂ A) // IsAkemannClosed p}) (a : A) :
    a ∈ closedProjectionEquivClosedLeftIdeal p ↔
      envelopingInclusion (A := A) a * bidualEnvelopingEquiv (A := A) p.val = 0 := by
  refine (mem_projectionLeftIdeal (complement p.val) a).trans ?_
  have calcEq (B : Type u) [CStarAlgebra B] (x y z : B) (hz : z = 1 - y) :
      x * z = x ↔ x * y = 0 := by
    rw [hz, mul_sub, mul_one]
    exact sub_eq_self
  exact calcEq (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra
    (envelopingInclusion (A := A) a) (bidualEnvelopingEquiv (A := A) p.val)
    _ (bidualEnvelopingEquiv_complement p.val)

@[simp]
theorem projectionLeftIdeal_zero :
    projectionLeftIdeal (0 : StrongDual ℂ (StrongDual ℂ A)) = ⊥ := by
  apply ClosedLeftIdeal.ext
  intro a
  refine (mem_projectionLeftIdeal 0 a).trans ?_
  have hzero := LinearIsometryEquiv.map_zero (bidualEnvelopingEquiv (A := A))
  simp only [hzero, mul_zero, ClosedLeftIdeal.mem_bot]
  constructor
  · intro h
    exact envelopingInclusion_injective (A := A)
      (h.symm.trans (map_zero (envelopingInclusion (A := A))).symm)
  · rintro rfl
    exact (map_zero (envelopingInclusion (A := A))).symm

@[simp]
theorem projectionLeftIdeal_bidualUnit : projectionLeftIdeal (bidualUnit (A := A)) = ⊤ := by
  apply ClosedLeftIdeal.ext
  intro a
  simp only [mem_projectionLeftIdeal, bidualEnvelopingEquiv_bidualUnit, mul_one,
    ClosedLeftIdeal.mem_top]

@[simp]
theorem support_bot : (⊥ : ClosedLeftIdeal A).support = 0 := by
  rw [← projectionLeftIdeal_zero]
  exact support_projectionLeftIdeal isAkemannOpen_zero

@[simp]
theorem support_top : (⊤ : ClosedLeftIdeal A).support = bidualUnit := by
  rw [← projectionLeftIdeal_bidualUnit]
  exact support_projectionLeftIdeal isAkemannOpen_bidualUnit

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
