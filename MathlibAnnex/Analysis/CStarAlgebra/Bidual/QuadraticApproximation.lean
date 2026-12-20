/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.StateEvaluation
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.MonotoneSandwich
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.AtTopBot.Prod

/-!
# Original-algebra nets for finite quadratic spectral sums

Each open projection is used with its actual positive directed net in the
original algebra. Finite families use the product of those actual index
sets. Closed projections use the complementary open net and subtract it
from the actual element `a* a`.

These are approximation lemmas for finite step sums. They do not identify
an arbitrary spectral operator with a multiplier and do not replace the
general spectral recognition obligation by a finite-spectrum hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]
variable {κ : Type v} [Fintype κ]

/-- Finite nonnegative combinations of open-projection quadratic values
have actual increasing positive original-algebra nets. The indices may
be uncountable; they are the finite product of the supplied directed
positive subsets of the original algebra. -/
theorem exists_monotone_net_quadratic_sum_of_isAkemannOpen
    (p : κ → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ j, IsAkemannOpen (p j))
    (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (a : A) :
    ∃ (ι : Type (max u v)) (ord : Preorder ι),
      letI : Preorder ι := ord
      Nonempty ι ∧ IsDirected ι (· ≤ ·) ∧ ∃ n : ι → A,
        Monotone n ∧ (∀ i, 0 ≤ n i) ∧
        Tendsto (fun i => StrongDual.toWeakDual
          (NormedSpace.inclusionInDoubleDual ℂ A (n i))) atTop
          (𝓝 (StrongDual.toWeakDual (∑ j, w j • quadraticBidual a (p j)))) := by
  classical
  choose s hne hdir hpos hlim using fun j => (hp j).2
  letI : ∀ j, Nonempty (s j) := fun j => (hne j).to_subtype
  letI : ∀ j, IsDirected (s j) (· ≤ ·) := fun j => (hdir j).isDirectedOrder
  let ι := (j : κ) → s j
  letI : IsDirected ι (· ≤ ·) := ⟨fun x y =>
    (Classical.axiomOfChoice fun j => exists_ge_ge (x j) (y j)).imp
      (fun _ h => forall_and.mp h)⟩
  let n : ι → A := fun i => ∑ j, w j • (star a * (i j).val * a)
  have hproj : ∀ j : κ, Tendsto (fun i : ι => i j) atTop atTop := by
    intro j
    apply tendsto_atTop.mpr
    intro b
    let q : ι := Function.update (fun k => Classical.choice (inferInstance : Nonempty (s k))) j b
    filter_upwards [eventually_ge_atTop q] with i hi
    have h := hi j
    simpa only [q, Function.update_self] using h
  refine ⟨ι, inferInstance, inferInstance, inferInstance, n, ?_, ?_, ?_⟩
  · intro i k hik
    exact Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_left
      (star_left_conjugate_le_conjugate (show (i j).val ≤ (k j).val from hik j) a) (hw j)
  · intro i
    exact Finset.sum_nonneg fun j _ => smul_nonneg (hw j)
      (star_left_conjugate_nonneg (hpos j (i j).val (i j).property) a)
  · apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
    intro f
    have hj : ∀ j : κ,
        Tendsto (fun i : ι => f (star a * (i j).val * a)) atTop
          (𝓝 (quadraticBidual a (p j) f)) := by
      intro j
      let g : StrongDual ℂ A := f.comp
        ((ContinuousLinearMap.mul ℂ A (star a)).comp
          ((ContinuousLinearMap.mul ℂ A).flip a))
      have h := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp
        ((hlim j).comp (hproj j))) g
      change Tendsto (fun i : ι => g (i j).val) atTop (𝓝 (p j g)) at h
      simpa only [g, quadraticBidual_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.flip_apply, mul_assoc] using! h
    have hsum := tendsto_finsetSum Finset.univ (fun j _ => (hj j).const_smul (w j))
    change Tendsto (fun i : ι => f (n i)) atTop
      (𝓝 ((∑ j, w j • quadraticBidual a (p j)) f))
    simpa only [n, map_sum, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] using! hsum

/-- Finite nonnegative combinations of closed-projection quadratic values
have actual decreasing original-algebra nets. The constant upper term is
an element of the original algebra, even when the algebra has no unit. -/
theorem exists_antitone_net_quadratic_sum_of_isAkemannClosed
    (p : κ → StrongDual ℂ (StrongDual ℂ A)) (hp : ∀ j, IsAkemannClosed (p j))
    (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (a : A) :
    ∃ (ι : Type (max u v)) (ord : Preorder ι),
      letI : Preorder ι := ord
      Nonempty ι ∧ IsDirected ι (· ≤ ·) ∧ ∃ n : ι → A,
        Antitone n ∧
        Tendsto (fun i => StrongDual.toWeakDual
          (NormedSpace.inclusionInDoubleDual ℂ A (n i))) atTop
          (𝓝 (StrongDual.toWeakDual (∑ j, w j • quadraticBidual a (p j)))) := by
  obtain ⟨ι, ord, hne, hdir, n, hn, _, hlim⟩ :=
    exists_monotone_net_quadratic_sum_of_isAkemannOpen
      (fun j => complement (p j)) hp w hw a
  letI : Preorder ι := ord
  letI : Nonempty ι := hne
  letI : IsDirected ι (· ≤ ·) := hdir
  let c : A := (∑ j, w j) • (star a * a)
  have htarget : NormedSpace.inclusionInDoubleDual ℂ A c -
      (∑ j, w j • quadraticBidual a (complement (p j))) =
      ∑ j, w j • quadraticBidual a (p j) := by
    dsimp only [c]
    rw [ContinuousLinearMap.map_smul_of_tower]
    simp only [complement, quadraticBidual_sub, quadraticBidual_bidualUnit]
    let e := NormedSpace.inclusionInDoubleDual ℂ A (star a * a)
    have scale (j : κ) : w j • (e - quadraticBidual a (p j)) =
        w j • e - w j • quadraticBidual a (p j) :=
      smul_sub (w j) e (quadraticBidual a (p j))
    change (∑ j, w j) • e - (∑ j, w j • (e - quadraticBidual a (p j))) =
      ∑ j, w j • quadraticBidual a (p j)
    simp only [scale]
    have hd : (∑ j, (w j • e - w j • quadraticBidual a (p j))) =
        (∑ j, w j • e) - ∑ j, w j • quadraticBidual a (p j) :=
      Finset.sum_sub_distrib (s := Finset.univ) (fun j => w j • e)
        (fun j => w j • quadraticBidual a (p j))
    have hs : (∑ j, w j) • e = ∑ j, w j • e :=
      Finset.sum_smul (s := Finset.univ) (f := w) (x := e)
    rw [hd, hs]
    abel
  refine ⟨ι, ord, hne, hdir, (fun i => c - n i), ?_, ?_⟩
  · exact fun i j hij => sub_le_sub_left (hn hij) c
  · have h := (show Tendsto (fun _ : ι => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A c)) atTop
        (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A c))) from
        tendsto_const_nhds).sub hlim
    simpa only [map_sub, ← htarget] using! h

/-- Finite open/closed quadratic step bounds give actual original-algebra
norm approximants to the specified operator. The original constant
terms may be arbitrary; in spectral applications they are real scalar
translates of `a* a`. No finite-spectrum hypothesis is imposed on `X`.

The actual gap bound is an input about the two explicitly displayed step
sums. Constructing arbitrarily fine such bounds remains a separate
spectral proof obligation. -/
theorem exists_original_norm_sub_lt_of_open_closed_quadratic_sums
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (p q : κ → StrongDual ℂ (StrongDual ℂ A))
    (hp : ∀ j, IsAkemannOpen (p j)) (hq : ∀ j, IsAkemannClosed (q j))
    (w v : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (hv : ∀ j, 0 ≤ v j)
    (a cLower cUpper : A)
    (hlo : bidualEnvelopingEquiv (A := A)
      (NormedSpace.inclusionInDoubleDual ℂ A cLower +
        ∑ j, w j • quadraticBidual a (p j)) ≤ X)
    (hup : X ≤ bidualEnvelopingEquiv (A := A)
      (NormedSpace.inclusionInDoubleDual ℂ A cUpper +
        ∑ j, v j • quadraticBidual a (q j)))
    {r : ℝ}
    (hgap : ‖(NormedSpace.inclusionInDoubleDual ℂ A cUpper +
        ∑ j, v j • quadraticBidual a (q j)) -
      (NormedSpace.inclusionInDoubleDual ℂ A cLower +
        ∑ j, w j • quadraticBidual a (p j))‖ < r) :
    ∃ b c : A, envelopingInclusion (A := A) b ≤ X ∧
      X ≤ envelopingInclusion (A := A) c ∧
      ‖X - envelopingInclusion (A := A) b‖ < r ∧
      ‖envelopingInclusion (A := A) c - X‖ < r := by
  refine Exists.elim (exists_monotone_net_quadratic_sum_of_isAkemannOpen p hp w hw a) ?_
  intro ι hi
  refine Exists.elim hi ?_
  intro ordI hi'
  rcases hi' with ⟨hneI, hdirI, lower, hmono, _, hL⟩
  refine Exists.elim (exists_antitone_net_quadratic_sum_of_isAkemannClosed q hq v hv a) ?_
  intro η hj
  refine Exists.elim hj ?_
  intro ordJ hj'
  rcases hj' with ⟨hneJ, hdirJ, upper, hanti, hU⟩
  letI : Preorder ι := ordI
  letI : Preorder η := ordJ
  letI : Nonempty ι := hneI
  letI : Nonempty η := hneJ
  letI : IsDirected ι (· ≤ ·) := hdirI
  letI : IsDirected η (· ≤ ·) := hdirJ
  letI : IsDirectedOrder (ι × η) := ⟨fun x y =>
    (hdirI.directed x.1 y.1).elim fun i hi =>
      (hdirJ.directed x.2 y.2).elim fun j hj =>
        ⟨(i, j), ⟨hi.1, hj.1⟩, ⟨hi.2, hj.2⟩⟩⟩
  let L : StrongDual ℂ (StrongDual ℂ A) :=
    NormedSpace.inclusionInDoubleDual ℂ A cLower + ∑ j, w j • quadraticBidual a (p j)
  let U : StrongDual ℂ (StrongDual ℂ A) :=
    NormedSpace.inclusionInDoubleDual ℂ A cUpper + ∑ j, v j • quadraticBidual a (q j)
  let l : ι × η → A := fun i => cLower + lower i.1
  let u : ι × η → A := fun i => cUpper + upper i.2
  have hfst : Tendsto (Prod.fst : ι × η → ι) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ι × η → η) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hlmono : Monotone l := fun _ _ h => add_le_add (le_refl cLower) (hmono h.1)
  have huanti : Antitone u := fun _ _ h => add_le_add (le_refl cUpper) (hanti h.2)
  have hlweak : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (l i))) atTop
      (𝓝 (StrongDual.toWeakDual L)) := by
    have h := (show Tendsto (fun _ : ι × η => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A cLower)) atTop
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A cLower))) from
      tendsto_const_nhds).add (hL.comp hfst)
    simpa only [l, L, map_add, Function.comp_def] using! h
  have huweak : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (u i))) atTop
      (𝓝 (StrongDual.toWeakDual U)) := by
    have h := (show Tendsto (fun _ : ι × η => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A cUpper)) atTop
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A cUpper))) from
      tendsto_const_nhds).add (hU.comp hsnd)
    simpa only [u, U, map_add, Function.comp_def] using! h
  exact exists_original_norm_sub_lt_of_monotone_sandwich (A := A) (ι := ι × η)
    X l u hlmono huanti
    (fun i => (envelopingInclusion_le_of_monotone_weakStarCanonical l hlmono L hlweak i).trans hlo)
    (fun i => hup.trans (le_envelopingInclusion_of_antitone_weakStarCanonical u huanti U huweak i))
    L U hlweak huweak hgap

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
