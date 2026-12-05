import MathlibAnnex.Analysis.Normed.Module.EquivalentSeminorm.Transport
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Body transport for an equivalent seminorm

The reference and model norms live on separate types.  Continuity of the
identity on the underlying carrier is proved in both directions from the
stored bounds, without identifying the two topologies definitionally.

This module depends only on the pinned baseline.  It is a source candidate;
elaboration, compilation and the compiled axiom audit have not been run.
-/

open Set

universe u v

namespace MathlibAnnex.EquivalentSeminorm

noncomputable def toSpaceContinuousLinearEquiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : EquivalentSeminorm E) : E ≃L[ℝ] Space M := by
  let e : E ≃ₗ[ℝ] Space M :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine e.toContinuousLinearEquivOfBounds M.upper M.lower⁻¹ ?_ ?_
  · intro x
    exact M.le_upper x
  · intro x
    change ‖(show E from x)‖ ≤ M.lower⁻¹ * M.p (show E from x)
    calc
      ‖(show E from x)‖ = M.lower⁻¹ * (M.lower * ‖(show E from x)‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ M.lower_pos.ne', one_mul]
      _ ≤ M.lower⁻¹ * M.p (show E from x) :=
        mul_le_mul_of_nonneg_left (M.lower_le _) (inv_nonneg.mpr M.lower_pos.le)

@[simp] theorem toSpaceContinuousLinearEquiv_apply
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : EquivalentSeminorm E) (x : E) :
    toSpaceContinuousLinearEquiv M x = (show Space M from x) := rfl

@[simp] theorem toSpaceContinuousLinearEquiv_symm_apply
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : EquivalentSeminorm E) (x : Space M) :
    (toSpaceContinuousLinearEquiv M).symm x = (show E from x) := rfl

instance finiteDimensionalSpace
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : EquivalentSeminorm E) [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (Space M) :=
  (toSpaceContinuousLinearEquiv M).toLinearEquiv.finiteDimensional

noncomputable def linearIsometryEquivOfContinuousLinearEquiv
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X) :
    Space (ofContinuousLinearEquiv e) ≃ₗᵢ[ℝ] X where
  toLinearEquiv :=
    (toSpaceContinuousLinearEquiv (ofContinuousLinearEquiv e)).symm.toLinearEquiv.trans
      e.toLinearEquiv
  norm_map' x := by
    change ‖e (show E from x)‖ = (ofContinuousLinearEquiv e).p (show E from x)
    exact (ofContinuousLinearEquiv_p_apply e _).symm

@[simp] theorem linearIsometryEquivOfContinuousLinearEquiv_apply
    {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : E ≃L[ℝ] X)
    (x : Space (ofContinuousLinearEquiv e)) :
    linearIsometryEquivOfContinuousLinearEquiv e x = e (show E from x) := rfl

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem toSpaceContinuousLinearEquiv_image_interior
    (M : EquivalentSeminorm E) (C : Set E) :
    toSpaceContinuousLinearEquiv M '' interior C =
      interior (toSpaceContinuousLinearEquiv M '' C) :=
  (toSpaceContinuousLinearEquiv M).toHomeomorph.image_interior C

theorem toSpaceContinuousLinearEquiv_image_frontier
    (M : EquivalentSeminorm E) (C : Set E) :
    toSpaceContinuousLinearEquiv M '' frontier C =
      frontier (toSpaceContinuousLinearEquiv M '' C) :=
  (toSpaceContinuousLinearEquiv M).toHomeomorph.image_frontier C

theorem isCompact_image_toSpaceContinuousLinearEquiv
    (M : EquivalentSeminorm E) {C : Set E} (hC : IsCompact C) :
    IsCompact (toSpaceContinuousLinearEquiv M '' C) :=
  hC.image (toSpaceContinuousLinearEquiv M).continuous

theorem convex_image_toSpaceContinuousLinearEquiv
    (M : EquivalentSeminorm E) {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ (toSpaceContinuousLinearEquiv M '' C) :=
  hC.linear_image (toSpaceContinuousLinearEquiv M).toLinearMap

theorem zero_mem_interior_image_toSpaceContinuousLinearEquiv
    (M : EquivalentSeminorm E) {C : Set E} (hC : (0 : E) ∈ interior C) :
    (0 : Space M) ∈ interior (toSpaceContinuousLinearEquiv M '' C) := by
  rw [← toSpaceContinuousLinearEquiv_image_interior]
  exact ⟨0, hC, map_zero _⟩

theorem interior_image_toSpaceContinuousLinearEquiv_nonempty
    (M : EquivalentSeminorm E) {C : Set E} (hC : (interior C).Nonempty) :
    (interior (toSpaceContinuousLinearEquiv M '' C)).Nonempty := by
  rw [← toSpaceContinuousLinearEquiv_image_interior]
  exact hC.image _

/-- The frontier subtype is transported by the proved homeomorphism. -/
noncomputable def frontierEquivToSpace (M : EquivalentSeminorm E) (C : Set E) :
    frontier C ≃ frontier (toSpaceContinuousLinearEquiv M '' C) where
  toFun a := ⟨toSpaceContinuousLinearEquiv M a,
    (toSpaceContinuousLinearEquiv_image_frontier M C) ▸ ⟨a, a.property, rfl⟩⟩
  invFun a := ⟨(toSpaceContinuousLinearEquiv M).symm a, by
    have ha : (a : Space M) ∈ toSpaceContinuousLinearEquiv M '' frontier C := by
      rw [toSpaceContinuousLinearEquiv_image_frontier]
      exact a.property
    rcases ha with ⟨x, hx, hxa⟩
    rw [← hxa, ContinuousLinearEquiv.symm_apply_apply]
    exact hx⟩
  left_inv a := by
    apply Subtype.ext
    exact (toSpaceContinuousLinearEquiv M).symm_apply_apply _
  right_inv a := by
    apply Subtype.ext
    exact (toSpaceContinuousLinearEquiv M).apply_symm_apply _

@[simp] theorem frontierEquivToSpace_apply (M : EquivalentSeminorm E) (C : Set E)
    (a : frontier C) :
    (frontierEquivToSpace M C a : Space M) = toSpaceContinuousLinearEquiv M (a : E) := rfl

@[simp] theorem frontierEquivToSpace_symm_apply (M : EquivalentSeminorm E) (C : Set E)
    (a : frontier (toSpaceContinuousLinearEquiv M '' C)) :
    ((frontierEquivToSpace M C).symm a : E) =
      (toSpaceContinuousLinearEquiv M).symm (a : Space M) := rfl

end MathlibAnnex.EquivalentSeminorm
