/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.ClosedProjectionOrder
import MathlibAnnex.Analysis.VonNeumannAlgebra.Projection.Basic

/-!
# Suprema of actual Akemann open projections

The complete lattice of original norm-closed left ideals supplies the
support of an arbitrary supremum. Its equality with the actual projection
supremum in the faithful all-state envelope is proved against every
projection upper bound, with no openness assumption on that upper bound.
Thus arbitrary suprema of open projections are open, and arbitrary infima
of closed projections are closed. Literal orthogonal sums and products of
commuting closed projections are retained as actual bidual values.

The index need not be finite, countable, nonempty, or directed. The original
algebra may be zero or nonunital.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open MathlibAnnex.RepresentedBidual
open scoped CStarAlgebra InnerProduct

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ClosedLeftIdeal

/-- A support lies below an arbitrary actual projection precisely when the
whole original ideal is fixed by that projection on the right. The target
projection is not required to be open. -/
theorem envelopingSupport_le_iff_projectionLeftIdeal
    (L : ClosedLeftIdeal A) {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : Bidual.IsStarProjection p) :
    L.envelopingSupport ≤ bidualEnvelopingEquiv (A := A) p ↔ L ≤ Bidual.projectionLeftIdeal p := by
  constructor
  · intro h a ha
    refine (Bidual.mem_projectionLeftIdeal p a).mpr ?_
    have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) (x r t : M.toStarSubalgebra)
        (hr : _root_.IsStarProjection r) (ht : _root_.IsStarProjection t) (hlt : r ≤ t)
        (hx : x * r = x) : x * t = x := by
      letI : StarOrderedRing M.toStarSubalgebra := Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
      have hp := (hr.le_iff_mul_eq_left ht).mp hlt
      calc
        x * t = (x * r) * t := by rw [hx]
        _ = x * (r * t) := mul_assoc _ _ _
        _ = x * r := by rw [hp]
        _ = x := hx
    exact bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
      (envelopingInclusion (A := A) a) L.envelopingSupport (bidualEnvelopingEquiv (A := A) p)
      L.isStarProjection_envelopingSupport hp h (L.envelopingInclusion_mul_support_of_mem ha)
  · intro h
    let M := (envelopingVonNeumannAlgebra (A := A))
    refine M.iSupProjection_le
      (fun a : L.starSubalgebra => M.leftSupport (envelopingInclusion (A := A) a.val))
      (fun a => M.isStarProjection_leftSupport (envelopingInclusion (A := A) a.val)) hp ?_
    intro a
    refine (M.leftSupport_le_iff (envelopingInclusion (A := A) a.val) hp).mpr ?_
    have hstar := (Bidual.mem_projectionLeftIdeal p (star a.val)).mp (h a.property.2)
    have flip (B : Type u) [CStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (x : B)
        (hx : _root_.IsStarProjection x) (b : A) (hz : f (star b) * x = f (star b)) :
        x * f b = f b := by
      simpa only [star_mul, hx.isSelfAdjoint.star_eq, ← map_star, star_star] using congrArg star hz
    exact flip M.toStarSubalgebra (envelopingInclusion (A := A))
      (bidualEnvelopingEquiv (A := A) p) hp a.val hstar

/-- The support of the actual supremum of closed left ideals is the actual
projection supremum of their supports in the faithful envelope. -/
theorem envelopingSupport_iSup {ι : Type v} (L : ι → ClosedLeftIdeal A) :
    (⨆ i, L i).envelopingSupport =
      (envelopingVonNeumannAlgebra (A := A)).iSupProjection
        (fun i => (L i).envelopingSupport)
        (fun i => (L i).isStarProjection_envelopingSupport) := by
  refine (envelopingVonNeumannAlgebra (A := A)).iSupProjection_unique
    (fun i => (L i).envelopingSupport) (fun i => (L i).isStarProjection_envelopingSupport)
    (⨆ i, L i).isStarProjection_envelopingSupport ?_ ?_
  · intro i
    exact envelopingSupport_mono (le_iSup L i)
  · intro P hP hbound
    have he := (bidualEnvelopingEquiv (A := A)).apply_symm_apply P
    have hp : Bidual.IsStarProjection ((bidualEnvelopingEquiv (A := A)).symm P) :=
      Eq.mpr (congrArg (fun x => _root_.IsStarProjection x) he) hP
    have hL : (⨆ i, L i) ≤
        Bidual.projectionLeftIdeal ((bidualEnvelopingEquiv (A := A)).symm P) := by
      apply iSup_le
      intro i
      apply ((L i).envelopingSupport_le_iff_projectionLeftIdeal hp).mp
      exact (hbound i).trans_eq he.symm
    exact (((⨆ i, L i).envelopingSupport_le_iff_projectionLeftIdeal hp).mpr hL).trans_eq he

end ClosedLeftIdeal

namespace Bidual

/-- The actual envelope projection supremum, on the literal Banach bidual. -/
def iSupProjection {ι : Type v} (p : ι → StrongDual ℂ (StrongDual ℂ A))
    (hp : ∀ i, IsStarProjection (p i)) : StrongDual ℂ (StrongDual ℂ A) :=
  (bidualEnvelopingEquiv (A := A)).symm
    ((envelopingVonNeumannAlgebra (A := A)).iSupProjection
      (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp)

set_option maxHeartbeats 11000000 in
@[simp]
theorem bidualEnvelopingEquiv_iSupProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) :
    bidualEnvelopingEquiv (A := A) (iSupProjection p hp) =
      (envelopingVonNeumannAlgebra (A := A)).iSupProjection
        (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp := by
  delta iSupProjection
  exact (bidualEnvelopingEquiv (A := A)).apply_symm_apply
    ((envelopingVonNeumannAlgebra (A := A)).iSupProjection
      (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp)

theorem isStarProjection_iSupProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) :
    IsStarProjection (iSupProjection p hp) := by
  change _root_.IsStarProjection (bidualEnvelopingEquiv (A := A) (iSupProjection p hp))
  exact Eq.mpr (congrArg (fun x => _root_.IsStarProjection x)
    (bidualEnvelopingEquiv_iSupProjection p hp))
    ((envelopingVonNeumannAlgebra (A := A)).isStarProjection_iSupProjection (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp)

theorem le_iSupProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) (i : ι) :
    bidualEnvelopingEquiv (A := A) (p i) ≤ bidualEnvelopingEquiv (A := A) (iSupProjection p hp) := by
  exact ((envelopingVonNeumannAlgebra (A := A)).le_iSupProjection
    (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp i).trans_eq
    (bidualEnvelopingEquiv_iSupProjection p hp).symm

theorem iSupProjection_le {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i))
    {q : StrongDual ℂ (StrongDual ℂ A)} (hq : IsStarProjection q)
    (hle : ∀ i, bidualEnvelopingEquiv (A := A) (p i) ≤ bidualEnvelopingEquiv (A := A) q) :
    bidualEnvelopingEquiv (A := A) (iSupProjection p hp) ≤ bidualEnvelopingEquiv (A := A) q := by
  exact (bidualEnvelopingEquiv_iSupProjection p hp).trans_le
    ((envelopingVonNeumannAlgebra (A := A)).iSupProjection_le (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp hq hle)

/-- The actual value of an arbitrary open supremum is the support of the
supremum of its original fixed-point ideals. -/
theorem iSupProjection_eq_support_iSup {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsAkemannOpen (p i)) :
    iSupProjection p (fun i => (hp i).isStarProjection) =
      (⨆ i, projectionLeftIdeal (p i)).support := by
  apply (bidualEnvelopingEquiv (A := A)).injective
  have same (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (f g : ι → M.toStarSubalgebra)
      (hf : ∀ i, _root_.IsStarProjection (f i)) (hg : ∀ i, _root_.IsStarProjection (g i))
      (e : f = g) : M.iSupProjection f hf = M.iSupProjection g hg := by
    subst g
    rfl
  have hval : (fun i => (projectionLeftIdeal (p i)).envelopingSupport) =
      (fun i => bidualEnvelopingEquiv (A := A) (p i)) := by
    funext i
    exact (projectionLeftIdeal (p i)).bidualEnvelopingEquiv_support.symm.trans
      (congrArg (bidualEnvelopingEquiv (A := A)) (support_projectionLeftIdeal (hp i)))
  refine (bidualEnvelopingEquiv_iSupProjection p (fun i => (hp i).isStarProjection)).trans ?_
  refine Eq.symm ?_
  refine (ClosedLeftIdeal.bidualEnvelopingEquiv_support _).trans ?_
  refine (ClosedLeftIdeal.envelopingSupport_iSup (fun i => projectionLeftIdeal (p i))).trans ?_
  exact same (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    _ _ (fun i => (projectionLeftIdeal (p i)).isStarProjection_envelopingSupport)
    (fun i => (hp i).isStarProjection) hval

/-- Arbitrary suprema of Akemann open projections are open. -/
theorem isAkemannOpen_iSupProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsAkemannOpen (p i)) :
    IsAkemannOpen (iSupProjection p (fun i => (hp i).isStarProjection)) := by
  rw [iSupProjection_eq_support_iSup p hp]
  exact ClosedLeftIdeal.isAkemannOpen_support _

/-- The actual projection infimum is the complement of the complementary
supremum, on the same literal bidual carrier. -/
def iInfProjection {ι : Type v} (p : ι → StrongDual ℂ (StrongDual ℂ A))
    (hp : ∀ i, IsStarProjection (p i)) : StrongDual ℂ (StrongDual ℂ A) :=
  complement (iSupProjection (fun i => complement (p i)) (fun i => (hp i).complement))

@[simp]
theorem bidualEnvelopingEquiv_iInfProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) :
    bidualEnvelopingEquiv (A := A) (iInfProjection p hp) =
      (envelopingVonNeumannAlgebra (A := A)).iInfProjection
        (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp := by
  have same (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (f g : ι → M.toStarSubalgebra)
      (hf : ∀ i, _root_.IsStarProjection (f i)) (hg : ∀ i, _root_.IsStarProjection (g i))
      (e : f = g) : M.iSupProjection f hf = M.iSupProjection g hg := by
    subst g
    rfl
  have hv : (fun i => bidualEnvelopingEquiv (A := A) (complement (p i))) =
      (fun i => 1 - bidualEnvelopingEquiv (A := A) (p i)) :=
    funext fun i => bidualEnvelopingEquiv_complement (p i)
  have hs := same (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (fun i => bidualEnvelopingEquiv (A := A) (complement (p i)))
    (fun i => 1 - bidualEnvelopingEquiv (A := A) (p i))
    (fun i => (hp i).complement)
    (fun i => (_root_.IsStarProjection.one_sub
      (show _root_.IsStarProjection (bidualEnvelopingEquiv (A := A) (p i)) from hp i))) hv
  exact (bidualEnvelopingEquiv_complement _).trans
    (congrArg (fun z : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra => 1 - z)
      ((bidualEnvelopingEquiv_iSupProjection (fun i => complement (p i))
        (fun i => (hp i).complement)).trans hs))

theorem isStarProjection_iInfProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) :
    IsStarProjection (iInfProjection p hp) :=
  (isStarProjection_iSupProjection (fun i => complement (p i))
    (fun i => (hp i).complement)).complement

theorem iInfProjection_le {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) (i : ι) :
    bidualEnvelopingEquiv (A := A) (iInfProjection p hp) ≤ bidualEnvelopingEquiv (A := A) (p i) := by
  exact (bidualEnvelopingEquiv_iInfProjection p hp).trans_le
    ((envelopingVonNeumannAlgebra (A := A)).iInfProjection_le (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp i)

theorem le_iInfProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i))
    {q : StrongDual ℂ (StrongDual ℂ A)} (hq : IsStarProjection q)
    (hle : ∀ i, bidualEnvelopingEquiv (A := A) q ≤ bidualEnvelopingEquiv (A := A) (p i)) :
    bidualEnvelopingEquiv (A := A) q ≤ bidualEnvelopingEquiv (A := A) (iInfProjection p hp) := by
  exact ((envelopingVonNeumannAlgebra (A := A)).le_iInfProjection
    (fun i => bidualEnvelopingEquiv (A := A) (p i)) hp hq hle).trans_eq
    (bidualEnvelopingEquiv_iInfProjection p hp).symm

/-- Arbitrary infima of Akemann closed projections are closed. -/
theorem isAkemannClosed_iInfProjection {ι : Type v}
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsAkemannClosed (p i)) :
    IsAkemannClosed (iInfProjection p (fun i => (hp i).isStarProjection)) := by
  unfold iInfProjection
  rw [isAkemannClosed_complement_iff]
  exact isAkemannOpen_iSupProjection (fun i => complement (p i)) hp

/-- An empty supremum is literally zero; no nonzero algebra assumption is
used to identify the actual envelope projection. -/
theorem iSupProjection_of_isEmpty {ι : Type v} [IsEmpty ι]
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) :
    iSupProjection p hp = 0 := by
  apply (bidualEnvelopingEquiv (A := A)).injective
  have hz := LinearIsometryEquiv.map_zero (bidualEnvelopingEquiv (A := A))
  refine le_antisymm ?_ ?_
  · exact iSupProjection_le p hp (isStarProjection_zero (A := A)) (fun i => isEmptyElim i)
  · have pos (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) (x : M.toStarSubalgebra)
        (hx : _root_.IsStarProjection x) : 0 ≤ x := by
      letI : StarOrderedRing M.toStarSubalgebra := Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
      exact hx.nonneg
    exact hz.trans_le (pos (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
      (bidualEnvelopingEquiv (A := A) (iSupProjection p hp)) (isStarProjection_iSupProjection p hp))

theorem iInfProjection_of_isEmpty {ι : Type v} [IsEmpty ι]
    (p : ι → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ i, IsStarProjection (p i)) :
    iInfProjection p hp = bidualUnit := by
  rw [iInfProjection, iSupProjection_of_isEmpty, complement_zero]

/-- The literal sum of two orthogonal open projections is open. -/
theorem isAkemannOpen_add_of_arensProduct_eq_zero
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannOpen p) (hq : IsAkemannOpen q) (hpq : arensProduct p q = 0) :
    IsAkemannOpen (p + q) := by
  let r : Bool → StrongDual ℂ (StrongDual ℂ A) := fun b => if b then q else p
  have hr : ∀ b, IsAkemannOpen (r b) := by intro b; cases b <;> assumption
  have pair (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (x y : M.toStarSubalgebra) (u : Bool → M.toStarSubalgebra)
      (hx : _root_.IsStarProjection x) (hy : _root_.IsStarProjection y)
      (hu : ∀ i, _root_.IsStarProjection (u i))
      (hfalse : u false = x) (htrue : u true = y) (hz : x * y = 0) :
      x + y = M.iSupProjection u hu := by
    letI : StarOrderedRing M.toStarSubalgebra := Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
    have hsum := hx.add hy hz
    refine M.iSupProjection_unique u hu hsum ?_ ?_
    · intro b
      cases b
      · exact hfalse.trans_le (le_add_of_nonneg_right hy.nonneg)
      · exact htrue.trans_le (le_add_of_nonneg_left hx.nonneg)
    · intro P hP hle
      apply (hsum.le_iff_mul_eq_left hP).mpr
      rw [add_mul, (hx.le_iff_mul_eq_left hP).mp (hfalse.symm.trans_le (hle false)),
        (hy.le_iff_mul_eq_left hP).mp (htrue.symm.trans_le (hle true))]
  have hzero := (bidualEnvelopingEquiv_arensProduct (A := A) p q).symm.trans
    ((congrArg (bidualEnvelopingEquiv (A := A)) hpq).trans (LinearIsometryEquiv.map_zero (bidualEnvelopingEquiv (A := A))))
  have heq : p + q = iSupProjection r (fun b => (hr b).isStarProjection) := by
    apply (bidualEnvelopingEquiv (A := A)).injective
    have hpair := pair (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
      (bidualEnvelopingEquiv (A := A) p) (bidualEnvelopingEquiv (A := A) q)
      (fun i => bidualEnvelopingEquiv (A := A) (r i))
      hp.isStarProjection hq.isStarProjection (fun i => (hr i).isStarProjection) rfl rfl hzero
    exact (LinearIsometryEquiv.map_add (bidualEnvelopingEquiv (A := A)) p q).trans
      (hpair.trans (bidualEnvelopingEquiv_iSupProjection r (fun b => (hr b).isStarProjection)).symm)
  rw [heq]
  exact isAkemannOpen_iSupProjection r hr

/-- For commuting closed projections the literal Arens product is the
actual infimum, hence is closed. The commutation equation is on the
original literal bidual, not just its atomic quotient. -/
theorem isAkemannClosed_arensProduct_of_commute
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannClosed p) (hq : IsAkemannClosed q)
    (hpq : arensProduct p q = arensProduct q p) :
    IsAkemannClosed (arensProduct p q) := by
  let r : Bool → StrongDual ℂ (StrongDual ℂ A) := fun b => if b then q else p
  have hr : ∀ b, IsAkemannClosed (r b) := by intro b; cases b <;> assumption
  have pair (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (x y : M.toStarSubalgebra) (u : Bool → M.toStarSubalgebra)
      (hx : _root_.IsStarProjection x) (hy : _root_.IsStarProjection y)
      (hu : ∀ i, _root_.IsStarProjection (u i))
      (hfalse : u false = x) (htrue : u true = y) (hcomm : Commute x y) :
      x * y = M.iInfProjection u hu := by
    letI : StarOrderedRing M.toStarSubalgebra := Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
    have hprod := hx.mul hy hcomm
    refine M.iInfProjection_unique u hu hprod ?_ ?_
    · intro b
      cases b
      · rw [hfalse]
        apply (hprod.le_iff_mul_eq_right hx).mpr
        rw [← mul_assoc, hx.isIdempotentElem.eq]
      · rw [htrue]
        apply (hprod.le_iff_mul_eq_left hy).mpr
        rw [mul_assoc, hy.isIdempotentElem.eq]
    · intro P hP hle
      apply (hP.le_iff_mul_eq_left hprod).mpr
      rw [← mul_assoc, (hP.le_iff_mul_eq_left hx).mp ((hle false).trans_eq hfalse),
        (hP.le_iff_mul_eq_left hy).mp ((hle true).trans_eq htrue)]
  have hcomm : Commute (bidualEnvelopingEquiv (A := A) p) (bidualEnvelopingEquiv (A := A) q) :=
    (bidualEnvelopingEquiv_arensProduct (A := A) p q).symm.trans
      ((congrArg (bidualEnvelopingEquiv (A := A)) hpq).trans (bidualEnvelopingEquiv_arensProduct (A := A) q p))
  have heq : arensProduct p q = iInfProjection r (fun b => (hr b).isStarProjection) := by
    apply (bidualEnvelopingEquiv (A := A)).injective
    have hpair := pair (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
      (bidualEnvelopingEquiv (A := A) p) (bidualEnvelopingEquiv (A := A) q)
      (fun i => bidualEnvelopingEquiv (A := A) (r i))
      hp.isStarProjection hq.isStarProjection (fun i => (hr i).isStarProjection) rfl rfl hcomm
    exact (bidualEnvelopingEquiv_arensProduct (A := A) p q).trans
      (hpair.trans (bidualEnvelopingEquiv_iInfProjection r (fun b => (hr b).isStarProjection)).symm)
  rw [heq]
  exact isAkemannClosed_iInfProjection r hr

end Bidual

end MathlibAnnex.Analysis.CStarAlgebra
