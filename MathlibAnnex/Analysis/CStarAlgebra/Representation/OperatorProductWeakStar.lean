/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductPredual
import MathlibAnnex.Analysis.Normed.Operator.WeakStarInverse
import MathlibAnnex.Analysis.LocallyConvex.FiniteApproximation

/-!
# The actual weak-star topology on a bounded operator product

The topology is the weak dual of the independently constructed concrete
predual. A uniform norm bound and convergence of all coordinate matrix
coefficients imply convergence in this actual weak-star topology. The bound
belongs to this approximation lemma, not to the definition of normality.

Normality of an arbitrary bounded linear map is its continuity after the
proved full-dual identifications. The inverse theorem uses the same literal
inverse and the general Banach-predual argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false
set_option backward.synthInstance.canonInstances false
noncomputable section
open Filter Topology

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe uι uκ uH uK uτ
variable {ι : Type uι} {κ : Type uκ} {H : ι → Type uH} {K : κ → Type uK}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
variable [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
  [∀ j, CompleteSpace (K j)]

/-- Uniformly bounded coordinate-weak convergence is convergence on the
whole concrete predual, not merely on its generating vector functionals. -/
theorem tendsto_predualEquiv_of_bounded_of_coordinate
    {τ : Type uτ} {l : Filter τ} (X : τ → OperatorBoundedProduct H)
    (Y : OperatorBoundedProduct H) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t, ‖X t‖ ≤ C)
    (hcoord : ∀ (i : ι) (xi eta : H i),
      Tendsto (fun t => inner ℂ eta (X t i xi)) l (𝓝 (inner ℂ eta (Y i xi)))) :
    Tendsto (fun t => StrongDual.toWeakDual (predualEquiv (X t))) l
      (𝓝 (StrongDual.toWeakDual (predualEquiv Y))) := by
  have hspan : ∀ g ∈ Submodule.span ℂ (coordinateFunctionals H),
      Tendsto (fun t => g (X t)) l (𝓝 (g Y)) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro g ⟨i, xi, eta, rfl⟩
      exact hcoord i xi eta
    · simpa only [ContinuousLinearMap.zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : τ => (0 : ℂ)) l (𝓝 0))
    · intro g k _ _ hg hk
      simpa only [ContinuousLinearMap.add_apply] using hg.add hk
    · intro c g _ hg
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
        (tendsto_const_nhds.mul hg)
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  intro f
  change Tendsto (fun t => f.val (X t)) l (𝓝 (f.val Y))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D : ℝ := C + ‖Y‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hfclosure : f.val ∈ closure (Submodule.span ℂ (coordinateFunctionals H) :
      Set (StrongDual ℂ (OperatorBoundedProduct H))) := f.property
  obtain ⟨g, hg, hgf⟩ := (Metric.mem_closure_iff
    (s := (Submodule.span ℂ (coordinateFunctionals H) : Set (StrongDual ℂ (OperatorBoundedProduct H))))
    (a := f.val)).mp hfclosure ((ε / 3) / D)
    (div_pos (div_pos hε (by norm_num)) hD)
  have hsmall : ‖f.val - g‖ * D < ε / 3 := by
    apply (lt_div_iff₀ hD).mp
    rw [← dist_eq_norm f.val g]
    exact hgf
  have hevent := Metric.tendsto_nhds.mp (hspan g hg) (ε / 3) (by positivity)
  filter_upwards [hevent] with t ht
  rw [dist_eq_norm] at ht ⊢
  have h₁ : ‖(f.val - g) (X t)‖ ≤ ‖f.val - g‖ * C :=
    ((f.val - g).le_opNorm (X t)).trans
      (mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg _))
  have h₂ : ‖(g - f.val) Y‖ ≤ ‖f.val - g‖ * ‖Y‖ := by
    rw [norm_sub_rev f.val g]
    exact (g - f.val).le_opNorm Y
  have hsplit : f.val (X t) - f.val Y =
      (f.val - g) (X t) + (g (X t) - g Y) + (g - f.val) Y := by
    simp only [ContinuousLinearMap.sub_apply]
    abel
  have hest : ‖f.val (X t) - f.val Y‖ ≤
      ‖f.val - g‖ * C + ‖g (X t) - g Y‖ + ‖f.val - g‖ * ‖Y‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ le_rfl)) h₂)
  have hfn := norm_nonneg (f.val - g)
  dsimp [D] at hsmall
  nlinarith

/-- Conjugation by the actual full-predual identifications. -/
def predualLinearMap (T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K) :
    (letI : NormedSpace ℂ (predual H) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
     letI : NormedSpace ℂ (predual K) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
     StrongDual ℂ (predual H) →L[ℂ] StrongDual ℂ (predual K)) :=
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  letI : NormedSpace ℂ (predual K) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
  (predualEquiv (H := K)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (predualEquiv (H := H)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem predualLinearMap_apply_predualEquiv
    (T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K)
    (X : OperatorBoundedProduct H) :
    (letI : NormedSpace ℂ (predual H) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
     letI : NormedSpace ℂ (predual K) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
     predualLinearMap T (predualEquiv X) = predualEquiv (T X)) := by
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  letI : NormedSpace ℂ (predual K) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
  simp only [predualLinearMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply]

/-- The map on actual weak duals, with exactly the original values. -/
def weakDualMap (T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K) :
    WeakDual ℂ (predual H) →ₗ[ℂ] WeakDual ℂ (predual K) :=
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  letI : NormedSpace ℂ (predual K) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
  ContinuousLinearMap.weakStarLinearMap (E := predual H) (F := predual K) (predualLinearMap T)

@[simp]
theorem weakDualMap_apply_predualEquiv
    (T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K)
    (X : OperatorBoundedProduct H) :
    (letI : NormedSpace ℂ (predual H) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
     letI : NormedSpace ℂ (predual K) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
     weakDualMap T (StrongDual.toWeakDual (predualEquiv X)) =
      StrongDual.toWeakDual (predualEquiv (T X))) := by
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  letI : NormedSpace ℂ (predual K) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
  change StrongDual.toWeakDual (predualLinearMap T (predualEquiv X)) = _
  rw [predualLinearMap_apply_predualEquiv]

/-- Actual weak-star continuity. No restriction to bounded nets is made. -/
def IsNormalMap (T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K) : Prop :=
  Continuous (weakDualMap T)

/-- Pullback preservation of the actual predual proves normality of the
given map. Only the existing composition on the full norm dual is used. -/
theorem isNormalMap_of_predual_pullback
    (T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K)
    (hT : ∀ f ∈ predual K, MathlibAnnex.FiniteApproximation.dualMap T f ∈ predual H) :
    IsNormalMap T := by
  apply WeakDual.continuous_of_continuous_eval
  intro f
  let g : predual H :=
    ⟨MathlibAnnex.FiniteApproximation.dualMap T f.val, hT f.val f.property⟩
  have heq : (fun psi : WeakDual ℂ (predual H) => weakDualMap T psi f) =
      fun psi => psi g := by
    funext psi
    letI : NormedSpace ℂ (predual H) := inferInstance
    letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
        (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
    letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
        (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
    letI : NormedSpace ℂ (predual K) := inferInstance
    letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
        (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
    letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
        (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
    change f.val (T ((predualEquiv (H := H)).symm (WeakDual.toStrongDual psi))) = psi g
    exact predualEquiv_symm_pairing (WeakDual.toStrongDual psi) g
  rw [heq]
  exact WeakDual.eval_continuous g

/-- It suffices to verify pullback membership on the coordinate vector
functionals: norm continuity extends it to their entire closed span. -/
theorem isNormalMap_of_coordinate_pullback
    (T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K)
    (hT : ∀ (j : κ) (xi eta : K j),
      MathlibAnnex.FiniteApproximation.dualMap T (coordinateFunctional j xi eta) ∈ predual H) :
    IsNormalMap T := by
  apply isNormalMap_of_predual_pullback T
  let Q := (predual H).comap (MathlibAnnex.FiniteApproximation.dualMap T).toLinearMap
  have hQclosed : IsClosed (Q : Set (StrongDual ℂ (OperatorBoundedProduct K))) :=
    isClosed_predual.preimage (MathlibAnnex.FiniteApproximation.dualMap T).continuous
  have hgen : coordinateFunctionals K ⊆ Q := by
    rintro f ⟨j, xi, eta, rfl⟩
    exact hT j xi eta
  intro f hf
  exact ((Submodule.span ℂ (coordinateFunctionals K)).topologicalClosure_minimal
    (Submodule.span_le.mpr hgen) hQclosed) hf

theorem IsNormalMap.tendsto
    {T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K}
    (hT : IsNormalMap T) {τ : Type uτ} {l : Filter τ}
    {X : τ → OperatorBoundedProduct H} {Y : OperatorBoundedProduct H}
    (hX : Tendsto (fun t => StrongDual.toWeakDual (predualEquiv (X t))) l
      (𝓝 (StrongDual.toWeakDual (predualEquiv Y)))) :
    Tendsto (fun t => StrongDual.toWeakDual (predualEquiv (T (X t)))) l
      (𝓝 (StrongDual.toWeakDual (predualEquiv (T Y)))) := by
  simpa only [Function.comp_def, weakDualMap_apply_predualEquiv] using
    hT.continuousAt.tendsto.comp hX

set_option maxHeartbeats 6000000 in
/-- Normality of the literal inverse of a bijective continuous linear map. -/
theorem IsNormalMap.inverse
    {T : OperatorBoundedProduct H →L[ℂ] OperatorBoundedProduct K}
    (hT : IsNormalMap T) (hbij : Function.Bijective T) :
    IsNormalMap (ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)).symm.toContinuousLinearMap := by
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  letI : NormedSpace ℂ (predual K) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual K)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual K)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : CompleteSpace (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : CompleteSpace (StrongDual ℂ V))) (V := predual K)
  let E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)
  have hb : Function.Bijective (predualLinearMap T) :=
    (predualEquiv (H := K)).bijective.comp
      (hbij.comp (predualEquiv (H := H)).symm.bijective)
  have hT' : Continuous (ContinuousLinearMap.weakStarLinearMap
      (E := predual H) (F := predual K) (predualLinearMap T)) := hT
  have hi := ContinuousLinearMap.continuous_weakStar_symm_of_bijective (E := predual H)
    (F := predual K) (T := predualLinearMap T) hT' hb
  let G := ContinuousLinearEquiv.ofBijective (predualLinearMap T)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have heq : weakDualMap E.symm.toContinuousLinearMap =
      ContinuousLinearMap.weakStarLinearMap (E := predual K) (F := predual H)
        G.symm.toContinuousLinearMap := by
    apply LinearMap.ext
    intro f
    apply WeakDual.toStrongDual.injective
    apply hb.injective
    change predualLinearMap T
      (predualLinearMap E.symm.toContinuousLinearMap (WeakDual.toStrongDual f)) =
        G (G.symm (WeakDual.toStrongDual f))
    rw [G.apply_symm_apply]
    simp only [predualLinearMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
    change predualEquiv (E (E.symm
      ((predualEquiv (H := K)).symm (WeakDual.toStrongDual f)))) = WeakDual.toStrongDual f
    rw [E.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  change Continuous (weakDualMap E.symm.toContinuousLinearMap)
  rw [heq]
  exact hi

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
