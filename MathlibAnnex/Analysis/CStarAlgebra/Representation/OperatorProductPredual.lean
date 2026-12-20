/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.BidualProduct
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Ring

/-! # The concrete predual of a bounded operator product

The predual is the norm-closed span of the actual coordinate vector
functionals inside the norm dual.  This construction does not refer to a
Jordan map.  Evaluation is proved to be an isometric equivalence from the
existing bounded operator product onto the whole dual of this Banach space.
Surjectivity uses Hahn--Banach followed by the existing actual represented
bidual extension, and equality on the closed span.  Empty index types and
zero Hilbert fibers are included.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
noncomputable section
open scoped ENNReal
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe uι uH
variable {ι : Type uι} {H : ι → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- An actual coordinate matrix coefficient, in the norm dual. -/
def coordinateFunctional (i : ι) (xi eta : H i) : StrongDual ℂ (OperatorBoundedProduct H) :=
  coefficient (coordinateEvaluation i) xi (innerSL ℂ eta)

@[simp]
theorem coordinateFunctional_apply (i : ι) (xi eta : H i)
    (X : OperatorBoundedProduct H) :
    coordinateFunctional i xi eta X = inner ℂ eta (X i xi) := rfl

/-- The bound is valid without unit vectors or nonzero-fiber assumptions. -/
theorem norm_coordinateFunctional_le (i : ι) (xi eta : H i) :
    ‖coordinateFunctional i xi eta‖ ≤ ‖eta‖ * ‖xi‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro X
  calc
    ‖coordinateFunctional i xi eta X‖ ≤ ‖eta‖ * ‖X i xi‖ := norm_inner_le_norm _ _
    _ ≤ ‖eta‖ * (‖X i‖ * ‖xi‖) :=
      mul_le_mul_of_nonneg_left ((X i).le_opNorm xi) (norm_nonneg eta)
    _ ≤ ‖eta‖ * (‖X‖ * ‖xi‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero X i)
          (norm_nonneg xi)) (norm_nonneg eta)
    _ = (‖eta‖ * ‖xi‖) * ‖X‖ := by ring

/-- The canonical coefficient generating set, independent of any later map. -/
def coordinateFunctionals (H : ι → Type uH)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] : Set (StrongDual ℂ (OperatorBoundedProduct H)) :=
  {f | ∃ (i : ι) (xi eta : H i), f = coordinateFunctional i xi eta}

/-- The concrete normal-functionals subspace of the actual norm dual. -/
def predual (H : ι → Type uH)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] : Submodule ℂ (StrongDual ℂ (OperatorBoundedProduct H)) :=
  (Submodule.span ℂ (coordinateFunctionals H)).topologicalClosure

theorem isClosed_predual :
    IsClosed (predual H : Set (StrongDual ℂ (OperatorBoundedProduct H))) :=
  Submodule.isClosed_topologicalClosure _

instance predualCompleteSpace : CompleteSpace (predual H) :=
  (isClosed_predual (H := H)).isComplete.completeSpace_coe

theorem coordinateFunctional_mem_predual (i : ι) (xi eta : H i) :
    coordinateFunctional i xi eta ∈ predual H :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span (show coordinateFunctional i xi eta ∈ coordinateFunctionals H from
      ⟨i, xi, eta, rfl⟩))

/-- Evaluation by an actual operator family on the concrete predual. -/
def predualEvaluation (X : OperatorBoundedProduct H) : StrongDual ℂ (predual H) :=
  LinearMap.mkContinuous
    ({ toFun := fun f : predual H => f.val X
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : predual H →ₗ[ℂ] ℂ)
    ‖X‖ (fun (f : predual H) => by
      change ‖f.val X‖ ≤ ‖X‖ * ‖f.val‖
      simpa only [mul_comm] using f.val.le_opNorm X)

@[simp]
theorem predualEvaluation_apply (X : OperatorBoundedProduct H) (f : predual H) :
    predualEvaluation X f = f.val X := rfl

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false
set_option backward.synthInstance.canonInstances false

/-- Evaluation is norming on the whole bounded product. -/
theorem norm_predualEvaluation (X : OperatorBoundedProduct H) :
    (letI : NormedSpace ℂ (predual H) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
     ‖predualEvaluation X‖ = ‖X‖) := by
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
    intro f
    simpa only [predualEvaluation_apply, mul_comm] using! f.val.le_opNorm X
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro xi
    let eta := X i xi
    let f : predual H :=
      ⟨coordinateFunctional i xi eta, coordinateFunctional_mem_predual i xi eta⟩
    have hle := (predualEvaluation X).le_opNorm f
    have hn : ‖f‖ ≤ ‖eta‖ * ‖xi‖ := norm_coordinateFunctional_le i xi eta
    have heval : ‖predualEvaluation X f‖ = ‖eta‖ ^ 2 := by
      change ‖inner ℂ eta eta‖ = ‖eta‖ ^ 2
      rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    rw [heval] at hle
    have hle' := hle.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    have hx := norm_nonneg eta
    have hc := norm_nonneg (predualEvaluation X)
    have hxi := norm_nonneg xi
    change ‖eta‖ ≤ ‖predualEvaluation X‖ * ‖xi‖
    nlinarith [mul_nonneg hc hxi]

/-- Every bounded functional on the concrete predual is evaluation by an
actual bounded operator family.  No surjectivity field is postulated. -/
theorem predualEvaluation_surjective :
    Function.Surjective (predualEvaluation (H := H)) := by
  intro psi
  obtain ⟨F, hF, _hFnorm⟩ := exists_extension_norm_eq (𝕜 := ℂ) (E := StrongDual ℂ (OperatorBoundedProduct H))
    (predual H) psi
  let X : OperatorBoundedProduct H := bidualExtension (fun i => coordinateEvaluation i) F
  refine ⟨X, ?_⟩
  let Q : Submodule ℂ (StrongDual ℂ (OperatorBoundedProduct H)) :=
    (NormedSpace.inclusionInDoubleDual ℂ (OperatorBoundedProduct H) X - F).ker
  have hQclosed : IsClosed (Q : Set (StrongDual ℂ (OperatorBoundedProduct H))) := by
    change IsClosed {f | (NormedSpace.inclusionInDoubleDual ℂ
      (OperatorBoundedProduct H) X - F) f = 0}
    exact isClosed_eq
      (NormedSpace.inclusionInDoubleDual ℂ (OperatorBoundedProduct H) X - F).continuous
      continuous_const
  have hgen : coordinateFunctionals H ⊆ Q := by
    rintro f ⟨i, xi, eta, rfl⟩
    change coordinateFunctional i xi eta X - F (coordinateFunctional i xi eta) = 0
    apply sub_eq_zero.mpr
    have heq := coefficient_bidualExtension (A := OperatorBoundedProduct H) (H := H)
      (fun i => coordinateEvaluation i) F i xi (innerSL ℂ eta)
    exact heq
  have hspan : predual H ≤ Q :=
    (Submodule.span ℂ (coordinateFunctionals H)).topologicalClosure_minimal
      (Submodule.span_le.mpr hgen) hQclosed
  ext f
  change f.val X = psi f
  have hzero := hspan f.property
  change f.val X - F f.val = 0 at hzero
  exact (sub_eq_zero.mp hzero).trans (hF f)

/-- The actual dual realization of the bounded product.  The predual is
constructed before the map and the whole dual range is proved. -/
def predualEquiv :
    (letI : NormedSpace ℂ (predual H) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
     OperatorBoundedProduct H ≃ₗᵢ[ℂ] StrongDual ℂ (predual H)) :=
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := predualEvaluation (H := H)
          map_add' := by intro X Y; ext f; exact map_add f.val X Y
          map_smul' := by intro c X; ext f; exact map_smul f.val c X }
      norm_map' := norm_predualEvaluation (H := H) }
    (predualEvaluation_surjective (H := H))

@[simp]
theorem predualEquiv_apply (X : OperatorBoundedProduct H) (f : predual H) :
    predualEquiv X f = f.val X := rfl

/-- The same inverse is characterized by every predual pairing. -/
theorem predualEquiv_symm_pairing (psi : StrongDual ℂ (predual H)) (f : predual H) :
    (letI : NormedSpace ℂ (predual H) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
     f.val (predualEquiv.symm psi) = psi f) :=
  letI : NormedSpace ℂ (predual H) := inferInstance
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
  letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
      (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
  congrArg (fun g : StrongDual ℂ (predual H) => g f) (predualEquiv.apply_symm_apply psi)

theorem predualEquiv_symm_coordinate (psi : StrongDual ℂ (predual H))
    (i : ι) (xi eta : H i) :
    (letI : NormedSpace ℂ (predual H) := inferInstance
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedAddCommGroup (StrongDual ℂ V))) (V := predual H)
     letI := (fun {V : Type _} [NormedAddCommGroup V] [NormedSpace ℂ V] =>
         (inferInstance : NormedSpace ℂ (StrongDual ℂ V))) (V := predual H)
     inner ℂ eta (predualEquiv.symm psi i xi) =
       psi ⟨coordinateFunctional i xi eta, coordinateFunctional_mem_predual i xi eta⟩) :=
  predualEquiv_symm_pairing psi
    ⟨coordinateFunctional i xi eta, coordinateFunctional_mem_predual i xi eta⟩

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
