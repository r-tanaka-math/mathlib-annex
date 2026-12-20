/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.AtomicMonotoneOrder
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.QuadraticApproximation
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.MonotoneSandwich
import MathlibAnnex.Analysis.CStarAlgebra.Enveloping.Basic

/-!
# Direct original-algebra approximation in the atomic product

The target operator is only in the atomic product. Its specified upper
and lower full-bidual bounds need not bound a separately chosen full
lift of that target. Their actual original nets and an atomic gap bound
are sufficient: upper semicontinuity reflects the gap bound to the full
bidual, and quantitative monotone weak convergence supplies an actual
original approximation of the same atomic operator.
-/

set_option autoImplicit false
set_option maxHeartbeats 3950000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal CStarAlgebra
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- A coordinate sandwich between two actual original elements controls
the bounded-product norm by the actual original gap. -/
theorem norm_sub_coefficientProductEmbedding_le_of_sandwich
    (X : CoefficientOperatorProduct A) (a b : A)
    (ha : ∀ i : CoefficientComponentIndex A, (coefficientProductEmbedding (A := A)) a i ≤ X i)
    (hb : ∀ i : CoefficientComponentIndex A, X i ≤ (coefficientProductEmbedding (A := A)) b i) :
    ‖X - (coefficientProductEmbedding (A := A)) a‖ ≤ ‖b - a‖ := by
  apply (OperatorBoundedProduct.norm_le_iff _ (norm_nonneg (b - a))).mpr
  intro i
  change ‖X i - (coefficientProductEmbedding (A := A)) a i‖ ≤ ‖b - a‖
  calc
    ‖X i - (coefficientProductEmbedding (A := A)) a i‖ ≤
        ‖(coefficientProductEmbedding (A := A)) b i - (coefficientProductEmbedding (A := A)) a i‖ :=
      _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg
        (sub_le_sub_right (hb i) _) (sub_nonneg.mpr (ha i))
    _ ≤ ‖(coefficientProductEmbedding (A := A)) b - (coefficientProductEmbedding (A := A)) a‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero
        ((coefficientProductEmbedding (A := A)) b - (coefficientProductEmbedding (A := A)) a) i
    _ = ‖b - a‖ := by rw [← map_sub, norm_coefficientProductEmbedding]

/-- An actual decreasing gap and an atomic upper bound by an original
element give a small original approximation to the specified atomic X.
The two actual nets retain one common directed index and literal limits. -/
theorem exists_atomic_norm_sub_lt_of_monotone_sandwich_of_gap_le
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (X : CoefficientOperatorProduct A) (lower upper : ι → A)
    (hlower : Monotone lower) (hupper : Antitone upper)
    (L U : StrongDual ℂ (StrongDual ℂ A))
    (hL : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (lower i))) atTop
      (𝓝 (StrongDual.toWeakDual L)))
    (hU : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (upper i))) atTop
      (𝓝 (StrongDual.toWeakDual U)))
    (hLU : (bidualEnvelopingEquiv (A := A)) L ≤ (bidualEnvelopingEquiv (A := A)) U)
    (hlo : ∀ i : CoefficientComponentIndex A, (coefficientProductBidualExtension (A := A)) L i ≤ X i)
    (hup : ∀ i : CoefficientComponentIndex A, X i ≤ (coefficientProductBidualExtension (A := A)) U i)
    (b : A) (hb : IsSelfAdjoint b)
    (hgap : ∀ i : CoefficientComponentIndex A,
      (coefficientProductBidualExtension (A := A)) (U - L) i ≤ (coefficientProductEmbedding (A := A)) b i)
    {r : ℝ} (hr : ‖b‖ < r) :
    ∃ a : A, ‖X - (coefficientProductEmbedding (A := A)) a‖ < r := by
  -- Both order reflection and the coordinate homomorphisms use this
  -- particular envelope order. Supply it before constructing either map.
  let M := envelopingVonNeumannAlgebra (A := A)
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  let f : A →⋆ₙₐ[ℂ] M.toStarSubalgebra := envelopingInclusion (A := A)
  have hf : Function.Injective f := envelopingInclusion_injective (A := A)
  let d : ι → A := fun i => upper i - lower i
  have hdanti : Antitone d := fun _ _ hij => sub_le_sub (hupper hij) (hlower hij)
  have hlow (i : ι) : f (lower i) ≤ (bidualEnvelopingEquiv (A := A)) L :=
    Bidual.envelopingInclusion_le_of_monotone_weakStarCanonical lower hlower L hL i
  have hupp (i : ι) : (bidualEnvelopingEquiv (A := A)) U ≤ f (upper i) :=
    Bidual.le_envelopingInclusion_of_antitone_weakStarCanonical upper hupper U hU i
  have hdpos : ∀ i, 0 ≤ d i := by
    intro i
    apply sub_nonneg.mpr
    exact (NonUnitalStarAlgHom.map_le_map_iff f hf).mp
      ((hlow i).trans (hLU.trans (hupp i)))
  have hdweak : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (d i))) atTop
      (𝓝 (StrongDual.toWeakDual (U - L))) := by
    simpa only [d, map_sub] using! hU.sub hL
  have hGnonneg : 0 ≤ (bidualEnvelopingEquiv (A := A)) (U - L) := by
    rw [LinearIsometryEquiv.map_sub]
    exact sub_nonneg.mpr hLU
  have hGle := bidualEnvelopingEquiv_le_canonical_of_antitone_of_atomic_le
    d hdanti (U - L) hGnonneg.isSelfAdjoint hdweak b hb hgap
  have hnorm : ‖U - L‖ < r := by
    calc
      ‖U - L‖ = ‖(bidualEnvelopingEquiv (A := A)) (U - L)‖ :=
        ((bidualEnvelopingEquiv (A := A)).norm_map (U - L)).symm
      _ ≤ ‖envelopingInclusion (A := A) b‖ :=
        _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg hGle hGnonneg
      _ = ‖b‖ := norm_envelopingInclusion b
      _ < r := hr
  obtain ⟨k, hk⟩ :=
    (_root_.CStarAlgebra.eventually_norm_lt_of_antitone_of_nonneg_of_weakStarCanonical
      d hdanti hdpos (U - L) hdweak hnorm).exists
  have hlo' : ∀ i : CoefficientComponentIndex A, (coefficientProductEmbedding (A := A)) (lower k) i ≤ X i := by
    intro i
    have h := (OrderHomClass.mono
      ((OperatorBoundedProduct.coordinateEvaluation i).comp
        (coefficientEnvelopingToProduct (A := A)))) (hlow k)
    have h' : (coefficientProductEmbedding (A := A)) (lower k) i ≤
        (coefficientProductBidualExtension (A := A)) L i := by
      let ev := fun Z : CoefficientOperatorProduct A => Z i
      exact (congrArg ev (coefficientEnvelopingToProduct_inclusion (lower k))).symm.trans_le
        (h.trans_eq (congrArg ev (coefficientEnvelopingToProduct_bidual L)))
    exact h'.trans (hlo i)
  have hup' : ∀ i : CoefficientComponentIndex A, X i ≤ (coefficientProductEmbedding (A := A)) (upper k) i := by
    intro i
    have h := (OrderHomClass.mono
      ((OperatorBoundedProduct.coordinateEvaluation i).comp
        (coefficientEnvelopingToProduct (A := A)))) (hupp k)
    have h' : (coefficientProductBidualExtension (A := A)) U i ≤
        (coefficientProductEmbedding (A := A)) (upper k) i := by
      let ev := fun Z : CoefficientOperatorProduct A => Z i
      exact (congrArg ev (coefficientEnvelopingToProduct_bidual U)).symm.trans_le
        (h.trans_eq (congrArg ev (coefficientEnvelopingToProduct_inclusion (upper k))))
    exact (hup i).trans h'
  exact ⟨lower k, (norm_sub_coefficientProductEmbedding_le_of_sandwich
    X (lower k) (upper k) hlo' hup').trans_lt hk⟩

/-- Finite open/closed quadratic sums provide the actual nets used by the
direct atomic approximation theorem. The additive constants are actual
original elements, so negative spectral shifts are also allowed. -/
theorem exists_atomic_norm_sub_lt_of_open_closed_quadratic_sums
    {κ : Type w} [Fintype κ]
    (X : CoefficientOperatorProduct A)
    (p q : κ → StrongDual ℂ (StrongDual ℂ A))
    (hp : ∀ j, Bidual.IsAkemannOpen (p j))
    (hq : ∀ j, Bidual.IsAkemannClosed (q j))
    (w v : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (hv : ∀ j, 0 ≤ v j)
    (a cLower cUpper : A)
    (hLU : (bidualEnvelopingEquiv (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A cLower +
          ∑ j, w j • Bidual.quadraticBidual a (p j)) ≤
      (bidualEnvelopingEquiv (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A cUpper +
          ∑ j, v j • Bidual.quadraticBidual a (q j)))
    (hlo : ∀ i : CoefficientComponentIndex A,
      (coefficientProductBidualExtension (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A cLower +
          ∑ j, w j • Bidual.quadraticBidual a (p j)) i ≤ X i)
    (hup : ∀ i : CoefficientComponentIndex A, X i ≤
      (coefficientProductBidualExtension (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A cUpper +
          ∑ j, v j • Bidual.quadraticBidual a (q j)) i)
    (b : A) (hb : IsSelfAdjoint b)
    (hgap : ∀ i : CoefficientComponentIndex A,
      (coefficientProductBidualExtension (A := A))
        ((NormedSpace.inclusionInDoubleDual ℂ A cUpper +
            ∑ j, v j • Bidual.quadraticBidual a (q j)) -
          (NormedSpace.inclusionInDoubleDual ℂ A cLower +
            ∑ j, w j • Bidual.quadraticBidual a (p j))) i ≤
        (coefficientProductEmbedding (A := A)) b i)
    {r : ℝ} (hr : ‖b‖ < r) :
    ∃ b : A, ‖X - (coefficientProductEmbedding (A := A)) b‖ < r := by
  obtain ⟨ι, ordI, hneI, hdirI, lower, hmono, _, hL⟩ :=
    Bidual.exists_monotone_net_quadratic_sum_of_isAkemannOpen p hp w hw a
  obtain ⟨η, ordJ, hneJ, hdirJ, upper, hanti, hU⟩ :=
    Bidual.exists_antitone_net_quadratic_sum_of_isAkemannClosed q hq v hv a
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
    NormedSpace.inclusionInDoubleDual ℂ A cLower + ∑ j, w j • Bidual.quadraticBidual a (p j)
  let U : StrongDual ℂ (StrongDual ℂ A) :=
    NormedSpace.inclusionInDoubleDual ℂ A cUpper + ∑ j, v j • Bidual.quadraticBidual a (q j)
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
    simpa only [l, L, Function.comp_def, map_add] using! h
  have huweak : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (u i))) atTop
      (𝓝 (StrongDual.toWeakDual U)) := by
    have h := (show Tendsto (fun _ : ι × η => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A cUpper)) atTop
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A cUpper))) from
      tendsto_const_nhds).add (hU.comp hsnd)
    simpa only [u, U, Function.comp_def, map_add] using! h
  exact exists_atomic_norm_sub_lt_of_monotone_sandwich_of_gap_le
    X l u hlmono huanti L U hlweak huweak hLU hlo hup b hb hgap hr

/-- Arbitrarily accurate approximations by actual original values give
membership in the actual original range, which is closed by isometry. -/
theorem mem_range_coefficientProductEmbedding_of_forall_exists_norm_sub_lt
    (X : CoefficientOperatorProduct A)
    (h : ∀ r : ℝ, 0 < r → ∃ a : A, ‖X - (coefficientProductEmbedding (A := A)) a‖ < r) :
    X ∈ Set.range (coefficientProductEmbedding (A := A)) := by
  have hclosed : IsClosed (Set.range (coefficientProductEmbedding (A := A))) :=
    (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) coefficientProductEmbedding_injective).isClosedEmbedding.isClosed_range
  apply hclosed.closure_eq.subset
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨a, ha⟩ := h r hr
  exact ⟨(coefficientProductEmbedding (A := A)) a, Set.mem_range_self a,
    by simpa only [dist_eq_norm] using! ha⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
