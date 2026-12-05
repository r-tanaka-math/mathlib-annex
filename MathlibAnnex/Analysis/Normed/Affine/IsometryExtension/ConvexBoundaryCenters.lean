import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Centers of symmetry and affine isometry equivalences

The two public results in this file are independent of the existence theorem
for a boundary extension: they concern the same explicitly supplied affine
isometry equivalence. A bounded nonempty set cannot be invariant under a
nonzero translation; composing its two reflections therefore proves uniqueness
of a center, without assuming that the center belongs to the set.

Source candidate only; elaboration and compilation have not been run.
-/

open Set

universe u v

namespace MathlibAnnex.AffineIsometryEquiv

private theorem eq_zero_of_mapsTo_add_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {v : E}
    (hne : s.Nonempty) (hbdd : Bornology.IsBounded s)
    (hadd : ∀ x ∈ s, x + v ∈ s) : v = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hbdd
  have hmem (n : ℕ) : x + (n : ℝ) • v ∈ s := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_smul, add_zero] using hx
    | succ n ih =>
        simpa only [Nat.cast_succ, add_smul, one_smul, add_assoc]
          using hadd (x + (n : ℝ) • v) ih
  have hbound (n : ℕ) : (n : ℝ) * ‖v‖ ≤ R := by
    calc
      (n : ℝ) * ‖v‖ = ‖(n : ℝ) • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      _ = dist (x + (n : ℝ) • v) x := by
        rw [dist_eq_norm]
        congr 1
        abel
      _ ≤ R := hR (hmem n) hx
  by_contra hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖v‖)
  have hlt : R < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hvpos).mp hn
  exact (not_lt_of_ge (hbound n)) hlt

private theorem center_eq_of_mapsTo_reflections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {a b : E}
    (hne : s.Nonempty) (hbdd : Bornology.IsBounded s)
    (ha : ∀ x ∈ s, (2 : ℝ) • a - x ∈ s)
    (hb : ∀ x ∈ s, (2 : ℝ) • b - x ∈ s) : a = b := by
  have htranslation : ∀ x ∈ s, x + (2 : ℝ) • (a - b) ∈ s := by
    intro x hx
    have hmem := ha ((2 : ℝ) • b - x) (hb x hx)
    have heq : (2 : ℝ) • a - ((2 : ℝ) • b - x) =
        x + (2 : ℝ) • (a - b) := by
      rw [smul_sub]
      abel
    exact heq ▸ hmem
  have hzero : (2 : ℝ) • (a - b) = 0 :=
    eq_zero_of_mapsTo_add_right hne hbdd htranslation
  have hab : a - b = 0 :=
    (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  exact sub_eq_zero.mp hab

end MathlibAnnex.AffineIsometryEquiv

/-- An affine isometry carrying one centrally symmetric set onto a bounded
nonempty centrally symmetric set carries its specified center to the specified
target center. No membership of either center in its set is required. -/
theorem MathlibAnnex.AffineIsometryEquiv.map_center_of_image_eq
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set X} {D : Set Y} {c : X} {d : Y}
    (T : X ≃ᵃⁱ[ℝ] Y)
    (hCnonempty : C.Nonempty) (hDbounded : Bornology.IsBounded D)
    (hCcenter : (fun x : X => (2 : ℝ) • c - x) '' C = C)
    (hDcenter : (fun y : Y => (2 : ℝ) • d - y) '' D = D)
    (himage : T '' C = D) :
    T c = d := by
  have hmap (x : X) : T ((2 : ℝ) • c - x) = (2 : ℝ) • T c - T x := by
    have hlin : T.linearIsometryEquiv (c - x) = T c - T x :=
      T.map_vsub c x
    calc
      T ((2 : ℝ) • c - x) = T ((c - x) + c) := by
        congr 1
        rw [two_smul]
        abel
      _ = T.linearIsometryEquiv (c - x) + T c := T.map_vadd c (c - x)
      _ = (T c - T x) + T c := by rw [hlin]
      _ = (2 : ℝ) • T c - T x := by rw [two_smul]; abel
  have hDnonempty : D.Nonempty := by
    rw [← himage]
    exact hCnonempty.image T
  have hreflect : ∀ y ∈ D, (2 : ℝ) • T c - y ∈ D := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (show y ∈ T '' C by simpa only [himage] using hy)
    have hxreflect : (2 : ℝ) • c - x ∈ C := by
      rw [← hCcenter]
      exact mem_image_of_mem _ hx
    have hTx : T ((2 : ℝ) • c - x) ∈ D := by
      rw [← himage]
      exact mem_image_of_mem T hxreflect
    simpa only [hmap] using hTx
  have hreflect' : ∀ y ∈ D, (2 : ℝ) • d - y ∈ D := by
    intro y hy
    rw [← hDcenter]
    exact mem_image_of_mem _ hy
  exact MathlibAnnex.AffineIsometryEquiv.center_eq_of_mapsTo_reflections
    hDnonempty hDbounded hreflect hreflect'

/-- The linear part of the same affine isometry is the required linear
isometry equivalence when the affine map fixes zero. -/
theorem MathlibAnnex.AffineIsometryEquiv.exists_linearIsometryEquiv_eq_of_map_zero
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X ≃ᵃⁱ[ℝ] Y) (hT0 : T 0 = 0) :
    ∃ U : X ≃ₗᵢ[ℝ] Y, ∀ x : X, U x = T x := by
  refine ⟨T.linearIsometryEquiv, ?_⟩
  intro x
  simpa only [vsub_eq_sub, hT0, sub_zero] using T.map_vsub x 0
