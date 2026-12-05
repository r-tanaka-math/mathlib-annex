import MathlibAnnex.Analysis.Normed.Affine.IsometryExtension.ConvexBoundary
import MathlibAnnex.Analysis.Normed.Sphere.Basic
import MathlibAnnex.Analysis.Normed.Affine.IsometryExtension.ConvexBoundaryCenters
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

/-!
# Recovering a prescribed unit-sphere isometry from an affine extension

The independent results below handle zero-dimensional spaces, uniqueness from
unit-sphere values, and removal of the translation from an affine extension of
the same sphere map. The last two results consume the full convex-boundary
extension assertion as an ordinary explicit argument. The concrete sphere
endpoints below instantiate this assertion with the received unconditional
convex-boundary extension source.

No object-only sphere-rigidity result is used to replace the prescribed map.
Elaboration and compilation have not been run.
-/

noncomputable section

open Set Metric
open scoped Topology

universe u v

namespace MathlibAnnex.Sphere

/-- If the source unit sphere is empty because its ambient space is a
subsingleton, a sphere equivalence forces the target ambient space to be a
subsingleton as well. -/
theorem subsingleton_codomain_of_isometryEquiv_of_subsingleton
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Subsingleton X]
    (Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1) :
    Subsingleton Y := by
  have hempty (a : Metric.sphere (0 : X) 1) : False := by
    have ha : (a : X) = 0 := Subsingleton.elim _ _
    have hnorm : ‖(a : X)‖ = 1 := norm_eq_of_mem_sphere a
    simpa only [ha, norm_zero, zero_ne_one] using hnorm
  have hzero (y : Y) : y = 0 := by
    by_contra hy
    exact hempty (Δ.symm (normalizeToSphere y hy))
  exact ⟨fun y z => (hzero y).trans (hzero z).symm⟩

/-- The prescribed map has its unique linear extension in the zero-dimensional
case, without invoking any positive-dimensional boundary theorem. -/
theorem existsUnique_linearIsometryEquiv_extension_of_subsingleton
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Subsingleton X]
    (Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1) :
    ∃! U : X ≃ₗᵢ[ℝ] Y,
      ∀ a : Metric.sphere (0 : X) 1, U (a : X) = (Δ a : Y) := by
  letI : Subsingleton Y := subsingleton_codomain_of_isometryEquiv_of_subsingleton Δ
  let U : X ≃ₗᵢ[ℝ] Y :=
    { toLinearEquiv := LinearEquiv.ofSubsingleton X Y
      norm_map' := by
        intro x
        have hx : x = 0 := Subsingleton.elim _ _
        subst x
        simp }
  refine ⟨U, fun _ => Subsingleton.elim _ _, ?_⟩
  intro V _
  ext x
  exact Subsingleton.elim _ _

/-- A real-linear isometry equivalence is determined by its values on the unit
sphere. The proof also covers the case of an empty sphere. -/
theorem linearIsometryEquiv_ext_sphere_zero_one
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U V : X ≃ₗᵢ[ℝ] Y)
    (h : ∀ a : Metric.sphere (0 : X) 1, U (a : X) = V (a : X)) : U = V := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · have hscale : ‖x‖ • (normalizeToSphere x hx : X) = x :=
      NormedSpace.norm_smul_normalize x
    calc
      U x = U (‖x‖ • (normalizeToSphere x hx : X)) := congrArg U hscale.symm
      _ = ‖x‖ • U (normalizeToSphere x hx : X) :=
        LinearIsometryEquiv.map_smul (e := U) _ _
      _ = ‖x‖ • V (normalizeToSphere x hx : X) :=
        congrArg (fun y : Y => ‖x‖ • y) (h (normalizeToSphere x hx))
      _ = V (‖x‖ • (normalizeToSphere x hx : X)) :=
        (LinearIsometryEquiv.map_smul (e := V) _ _).symm
      _ = V x := congrArg V hscale

private theorem image_reflection_zero_closedBall_zero_one
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (fun x : E => (2 : ℝ) • (0 : E) - x) '' Metric.closedBall (0 : E) 1 =
      Metric.closedBall (0 : E) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [Metric.mem_closedBall, dist_eq_norm, smul_zero, zero_sub, sub_zero,
      norm_neg] using hy
  · intro hx
    refine ⟨-x, ?_, by simp⟩
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_neg] using hx

/-- An affine extension of the prescribed sphere map which maps the unit ball
onto the unit ball has zero translation and gives the unique linear extension.
This lemma consumes the actual T, not an abstract existence of some isometry. -/
theorem existsUnique_linearIsometryEquiv_extension_of_affineIsometryEquiv
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1)
    (T : X ≃ᵃⁱ[ℝ] Y)
    (hboundary : ∀ a : Metric.sphere (0 : X) 1, T (a : X) = (Δ a : Y))
    (himage : T '' Metric.closedBall (0 : X) 1 = Metric.closedBall (0 : Y) 1) :
    ∃! U : X ≃ₗᵢ[ℝ] Y,
      ∀ a : Metric.sphere (0 : X) 1, U (a : X) = (Δ a : Y) := by
  have hT0 : T 0 = 0 := MathlibAnnex.AffineIsometryEquiv.map_center_of_image_eq
    T ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ Metric.isBounded_closedBall
    (image_reflection_zero_closedBall_zero_one X) (image_reflection_zero_closedBall_zero_one Y)
    himage
  obtain ⟨U, hU⟩ :=
    MathlibAnnex.AffineIsometryEquiv.exists_linearIsometryEquiv_eq_of_map_zero T hT0
  have hUboundary : ∀ a : Metric.sphere (0 : X) 1, U (a : X) = (Δ a : Y) :=
    fun a => (hU a).trans (hboundary a)
  refine ⟨U, hUboundary, ?_⟩
  intro V hV
  exact linearIsometryEquiv_ext_sphere_zero_one V U
    (fun a => (hV a).trans (hUboundary a).symm)

private theorem frontier_closedBall_zero_one
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    frontier (Metric.closedBall (0 : E) 1) = Metric.sphere (0 : E) 1 := by
  rw [frontier, isClosed_closedBall.closure_eq,
    interior_closedBall (0 : E) (one_ne_zero : (1 : ℝ) ≠ 0)]
  ext x
  simp only [Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere]
  constructor
  · rintro ⟨hle, hnotlt⟩
    exact le_antisymm hle (le_of_not_gt hnotlt)
  · intro heq
    exact ⟨heq.le, by rw [heq]; exact lt_irrefl _⟩

private def unitBallFrontierEquiv
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    frontier (Metric.closedBall (0 : E) 1) ≃ᵢ Metric.sphere (0 : E) 1 where
  toFun a := ⟨a.val, frontier_closedBall_zero_one E ▸ a.property⟩
  invFun a := ⟨a.val, (frontier_closedBall_zero_one E).symm ▸ a.property⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; rfl
  isometry_toFun := fun _ _ => rfl

/-- A fully quantified convex-boundary extension theorem implies the prescribed
unit-sphere extension theorem in every finite dimension. The quantified premise
is an ordinary argument instantiated by the concrete endpoint below. -/
theorem existsUnique_linearIsometryEquiv_extension_of_convex_frontier_extension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hboundaryExtension :
      ∀ (hX : Nontrivial X) (hY : Nontrivial Y)
        {C : Set X} {D : Set Y},
        IsCompact C → Convex ℝ C → (interior C).Nonempty →
        IsCompact D → Convex ℝ D → (interior D).Nonempty →
        ∀ δ : frontier C ≃ᵢ frontier D,
          ∃ T : X ≃ᵃⁱ[ℝ] Y,
            (∀ a : frontier C, T (a : X) = (δ a : Y)) ∧ T '' C = D ∧
            ∀ S : X ≃ᵃⁱ[ℝ] Y,
              (∀ a : frontier C, S (a : X) = (δ a : Y)) → S = T)
    (Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1) :
    ∃! U : X ≃ₗᵢ[ℝ] Y,
      ∀ a : Metric.sphere (0 : X) 1, U (a : X) = (Δ a : Y) := by
  classical
  rcases subsingleton_or_nontrivial X with hX | hX
  · letI : Subsingleton X := hX
    exact existsUnique_linearIsometryEquiv_extension_of_subsingleton Δ
  · letI : Nontrivial X := hX
    rcases subsingleton_or_nontrivial Y with hY | hY
    · letI : Subsingleton Y := hY
      letI : Subsingleton X :=
        subsingleton_codomain_of_isometryEquiv_of_subsingleton Δ.symm
      exact existsUnique_linearIsometryEquiv_extension_of_subsingleton Δ
    · letI : Nontrivial Y := hY
      letI : ProperSpace X := FiniteDimensional.proper_real X
      letI : ProperSpace Y := FiniteDimensional.proper_real Y
      have hCX : (interior (Metric.closedBall (0 : X) 1)).Nonempty := by
        rw [interior_closedBall (0 : X) (one_ne_zero : (1 : ℝ) ≠ 0)]
        exact ⟨0, Metric.mem_ball_self (by norm_num)⟩
      have hDY : (interior (Metric.closedBall (0 : Y) 1)).Nonempty := by
        rw [interior_closedBall (0 : Y) (one_ne_zero : (1 : ℝ) ≠ 0)]
        exact ⟨0, Metric.mem_ball_self (by norm_num)⟩
      let δ : frontier (Metric.closedBall (0 : X) 1) ≃ᵢ
          frontier (Metric.closedBall (0 : Y) 1) :=
        (unitBallFrontierEquiv X).trans (Δ.trans (unitBallFrontierEquiv Y).symm)
      obtain ⟨T, hT, himage, _⟩ := hboundaryExtension hX hY
        (isCompact_closedBall (0 : X) 1) (convex_closedBall (0 : X) 1) hCX
        (isCompact_closedBall (0 : Y) 1) (convex_closedBall (0 : Y) 1) hDY δ
      apply existsUnique_linearIsometryEquiv_extension_of_affineIsometryEquiv Δ T
        (fun a => ?_) himage
      have hTa := hT ((unitBallFrontierEquiv X).symm a)
      change T (a : X) = (Δ ((unitBallFrontierEquiv X) ((unitBallFrontierEquiv X).symm a)) : Y) at hTa
      rw [IsometryEquiv.apply_symm_apply] at hTa
      exact hTa

/-- Function-form wrapper for the same explicit boundary-extension premise. -/
theorem existsUnique_linearIsometryEquiv_extension_of_isometry_surjective_of_convex_frontier_extension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hboundaryExtension :
      ∀ (hX : Nontrivial X) (hY : Nontrivial Y)
        {C : Set X} {D : Set Y},
        IsCompact C → Convex ℝ C → (interior C).Nonempty →
        IsCompact D → Convex ℝ D → (interior D).Nonempty →
        ∀ δ : frontier C ≃ᵢ frontier D,
          ∃ T : X ≃ᵃⁱ[ℝ] Y,
            (∀ a : frontier C, T (a : X) = (δ a : Y)) ∧ T '' C = D ∧
            ∀ S : X ≃ᵃⁱ[ℝ] Y,
              (∀ a : frontier C, S (a : X) = (δ a : Y)) → S = T)
    (f : Metric.sphere (0 : X) 1 → Metric.sphere (0 : Y) 1)
    (hf : Isometry f) (hfs : Function.Surjective f) :
    ∃! U : X ≃ₗᵢ[ℝ] Y,
      ∀ a : Metric.sphere (0 : X) 1, U (a : X) = (f a : Y) := by
  let Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1 :=
    { toEquiv := Equiv.ofBijective f ⟨hf.injective, hfs⟩
      isometry_toFun := hf }
  exact existsUnique_linearIsometryEquiv_extension_of_convex_frontier_extension
    hboundaryExtension Δ

end MathlibAnnex.Sphere

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.Sphere.existsUnique_linearIsometryEquiv_extension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1) :
    ∃! U : X ≃ₗᵢ[ℝ] Y,
      ∀ a : Metric.sphere (0 : X) 1, U (a : X) = (Δ a : Y) := by
  apply MathlibAnnex.Sphere.existsUnique_linearIsometryEquiv_extension_of_convex_frontier_extension
    (fun hX hY {C} {D} hCc hCv hCi hDc hDv hDi δ => ?_) Δ
  letI : Nontrivial X := hX
  letI : Nontrivial Y := hY
  exact MathlibAnnex.IsometryEquiv.exists_affine_extension_of_convex_frontier
    hCc hCv hCi hDc hDv hDi δ

theorem MathlibAnnex.Sphere.existsUnique_linearIsometryEquiv_extension_of_isometry_surjective
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (f : Metric.sphere (0 : X) 1 → Metric.sphere (0 : Y) 1)
    (hf : Isometry f) (hfs : Function.Surjective f) :
    ∃! U : X ≃ₗᵢ[ℝ] Y,
      ∀ a : Metric.sphere (0 : X) 1, U (a : X) = (f a : Y) := by
  let Δ : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1 :=
    { toEquiv := Equiv.ofBijective f ⟨hf.injective, hfs⟩
      isometry_toFun := hf }
  exact MathlibAnnex.Sphere.existsUnique_linearIsometryEquiv_extension Δ
