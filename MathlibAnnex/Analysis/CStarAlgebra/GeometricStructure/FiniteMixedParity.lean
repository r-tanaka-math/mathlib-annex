/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PartialAdjointObstruction

/-!
# Mixed parity cannot have an arbitrary forward BJ kernel lifting

Complex-linear post-normalization reduces each local action to identity or
adjoint. Coefficient-zero profiles force every other block of a supported
vector to remain zero. Consequently the four-witness obstruction applies to
two blocks of any sizes at least two, even inside a larger finite product and
with arbitrary point-dependent scalar corrections.
-/

set_option autoImplicit false
noncomputable section

universe i j

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {ι : Type i} [Fintype ι] (n : ι → ℕ)

/-- A normalized complete coefficient-zero action on the same block index. -/
def HasBlockAdjointZeroProfile (ε : ι → Bool)
    (T : ProductAlgebra n → ProductAlgebra n) : Prop :=
  ∀ (z : ProductAlgebra n) (a : ι) (x y : Hilbert (n a)),
    inner ℂ y (z a x) = 0 ↔
      if ε a then inner ℂ x (T z a y) = 0 else inner ℂ y (T z a x) = 0

/-- Complete zero profiles preserve the zero/nonzero status of each block.
This is what prevents unsupported target components from masking a decrease. -/
theorem block_eq_zero_iff_of_blockAdjointZeroProfile (ε : ι → Bool)
    (T : ProductAlgebra n → ProductAlgebra n)
    (hT : HasBlockAdjointZeroProfile n ε T) (z : ProductAlgebra n) (a : ι) :
    z a = 0 ↔ T z a = 0 := by
  constructor
  · intro hz
    ext x : 1
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    cases hε : ε a
    · have h' := hT z a x (T z a x)
      simp only [hε, Bool.false_eq_true, if_false] at h'
      exact h'.1 (by simp [hz])
    · have h' := hT z a (T z a x) x
      simp only [hε, if_true] at h'
      exact h'.1 (by simp [hz])
  · intro hz
    ext x : 1
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    apply (hT z a x (z a x)).2
    cases hε : ε a <;> simp [hε, hz]

set_option maxHeartbeats 1200000 in
/-- Inclusion of two distinct full operator blocks into the finite product. -/
def twoBlockInclusion (a b : ι) (hab : a ≠ b) :
    (Algebra (n a) × Algebra (n b)) →ₗᵢ[ℂ] ProductAlgebra n := by
  classical
  exact
    { toFun z := Pi.single a z.1 + Pi.single b z.2
      map_add' z w := by
        classical
        simp only [Prod.fst_add, Prod.snd_add, Pi.single_add]
        abel
      map_smul' c z := by
        classical
        change (Pi.single a (c • z.1) + Pi.single b (c • z.2) : ProductAlgebra n) =
          c • (Pi.single a z.1 + Pi.single b z.2)
        rw [smul_add]
        exact congrArg₂ (· + ·)
          (Pi.single_smul (f := fun i => Algebra (n i)) a c z.1)
          (Pi.single_smul (f := fun i => Algebra (n i)) b c z.2)
      norm_map' z := by
        classical
        rw [Prod.norm_def]
        apply le_antisymm
        · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
          intro k
          by_cases hka : k = a
          · subst k
            simpa [hab, hab.symm] using le_max_left ‖z.1‖ ‖z.2‖
          by_cases hkb : k = b
          · subst k
            simpa [hab, hab.symm] using le_max_right ‖z.1‖ ‖z.2‖
          · simp [Pi.single_eq_of_ne hka, Pi.single_eq_of_ne hkb,
              le_max_of_le_left (norm_nonneg z.1)]
        · apply max_le
          · have hle := norm_le_pi_norm (Pi.single a z.1 + Pi.single b z.2 : ProductAlgebra n) a
            simpa [hab, hab.symm] using! hle
          · have hle := norm_le_pi_norm (Pi.single a z.1 + Pi.single b z.2 : ProductAlgebra n) b
            simpa [hab, hab.symm] using! hle }

@[simp] theorem twoBlockInclusion_apply_left (a b : ι) (hab : a ≠ b)
    (z : Algebra (n a) × Algebra (n b)) :
    twoBlockInclusion n a b hab z a = z.1 := by
  classical
  simp [twoBlockInclusion, hab, hab.symm]

@[simp] theorem twoBlockInclusion_apply_right (a b : ι) (hab : a ≠ b)
    (z : Algebra (n a) × Algebra (n b)) :
    twoBlockInclusion n a b hab z b = z.2 := by
  classical
  simp [twoBlockInclusion, hab, hab.symm]

theorem twoBlockInclusion_apply_other (a b : ι) (hab : a ≠ b)
    (z : Algebra (n a) × Algebra (n b)) (k : ι) (hka : k ≠ a) (hkb : k ≠ b) :
    twoBlockInclusion n a b hab z k = 0 := by
  classical
  simp [twoBlockInclusion, Pi.single_eq_of_ne hka, Pi.single_eq_of_ne hkb]

/-- The unequal-size two-corner obstruction survives every additional block.
No bijectivity assumption on `T` is needed at this normalized stage. -/
theorem not_preserves_birkhoffJamesOrthogonal_of_mixed_blockAdjointZeroProfile
    (ε : ι → Bool) (T : ProductAlgebra n → ProductAlgebra n)
    (hT : HasBlockAdjointZeroProfile n ε T)
    (a b : ι) (ha : 2 ≤ n a) (hb : 2 ≤ n b)
    (hεa : ε a = true) (hεb : ε b = false) :
    ¬ (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
      BirkhoffJamesOrthogonal ℂ (T x) (T y)) := by
  intro hBJ
  have hab : a ≠ b := by intro h; subst b; simp_all
  let L := twoBlockInclusion n a b hab
  let S : Algebra (n a) × Algebra (n b) → Algebra (n a) × Algebra (n b) :=
    fun z => (T (L z) a, T (L z) b)
  have hsupport (z) : T (L z) = L (S z) := by
    funext k
    by_cases hka : k = a
    · subst k
      simp [L, S]
    by_cases hkb : k = b
    · subst k
      simp [L, S]
    have hz : T (L z) k = 0 :=
      (block_eq_zero_iff_of_blockAdjointZeroProfile n ε T hT (L z) k).1
        (twoBlockInclusion_apply_other n a b hab z k hka hkb)
    rw [hz]
    exact (twoBlockInclusion_apply_other n a b hab (S z) k hka hkb).symm
  have hS : HasPartialAdjointZeroProfile (n a) (n b) S := by
    intro z
    constructor
    · intro x y
      simpa only [hεa, if_true, L, twoBlockInclusion_apply_left, S] using hT (L z) a x y
    · intro x y
      simpa only [hεb, Bool.false_eq_true, if_false, L,
        twoBlockInclusion_apply_right, S] using hT (L z) b x y
  apply not_preserves_birkhoffJamesOrthogonal_of_partialAdjointZeroProfile (n a) (n b) ha hb S hS
  intro x y hxy
  apply (L.birkhoffJamesOrthogonal_map_iff _ _).1
  rw [← hsupport x, ← hsupport y]
  exact hBJ _ _ ((L.birkhoffJamesOrthogonal_map_iff x y).2 hxy)

section Implemented

variable {κ : Type j} [Fintype κ] [Nonempty ι] [Nonempty κ]
  (m : ι → ℕ) (k : κ → ℕ) [∀ a, NeZero (m a)] [∀ b, NeZero (k b)]
  (s : ι ≃ κ)
  (d : ∀ a, LocalOperatorImplementation (Hilbert (m a)) (Hilbert (k (s a))))

/-- The post-normalization also undoes the specified component permutation.
It is complex-linear, irrespective of the individual local parities. -/
def productNormalization : ProductAlgebra k ≃ₗᵢ[ℂ] ProductAlgebra m :=
  (LinearIsometryEquiv.piCongrFinite s (fun a => (d a).normalization.symm)).symm

@[simp] theorem productNormalization_apply (y : ProductAlgebra k) (a : ι) :
    productNormalization m k s d y a = (d a).normalization (y (s a)) := by
  simp only [productNormalization, LinearIsometryEquiv.piCongrFinite_symm_apply,
    LinearIsometryEquiv.symm_symm]

/-- A kernel lifting becomes the exact identity/adjoint block zero action
under complex-linear post-normalization. -/
theorem normalized_kernelLifting_hasBlockAdjointZeroProfile
    (T : ProductAlgebra m ≃ ProductAlgebra k)
    (hT : IsKernelLifting (productFilterAction m k s d) T) :
    HasBlockAdjointZeroProfile m (fun a => (d a).parity)
      (fun x => productNormalization m k s d (T x)) := by
  intro z a x y
  let Z := (d a).realIsometry.symm (T z (s a))
  have hcoef : inner ℂ y (z a x) = 0 ↔ inner ℂ y (Z x) = 0 := by
    apply (coefficientZeroAction_of_isKernelLifting m k s d T hT z a x y).trans
    simpa only [Z, LinearIsometryEquiv.apply_symm_apply] using
      (d a).coefficient_eq_zero_realIsometry_iff Z x y
  have hn : (d a).normalization (T z (s a)) =
      if (d a).parity then Z.adjoint else Z := by
    simpa only [Z, LinearIsometryEquiv.apply_symm_apply] using
      (d a).normalization_realIsometry Z
  dsimp only
  rw [productNormalization_apply, hn]
  by_cases hε : (d a).parity = true
  · simp only [hε, if_true, ContinuousLinearMap.adjoint_inner_right]
    exact hcoef.trans inner_eq_zero_symm
  · simpa only [hε, if_false] using! hcoef

/-- Opposite parities on any two noncommutative blocks forbid every arbitrary
forward-BJ kernel lifting of the same actual filter equivalence. -/
theorem mixed_parities_exclude_forward_kernel_lifting
    (a b : ι) (ha : 2 ≤ m a) (hb : 2 ≤ m b)
    (hεa : (d a).parity = true) (hεb : (d b).parity = false)
    (T : ProductAlgebra m ≃ ProductAlgebra k)
    (hT : IsKernelLifting (productFilterAction m k s d) T) :
    ¬ (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
      BirkhoffJamesOrthogonal ℂ (T x) (T y)) := by
  intro hBJ
  apply not_preserves_birkhoffJamesOrthogonal_of_mixed_blockAdjointZeroProfile m (fun a => (d a).parity)
    (fun x => productNormalization m k s d (T x))
    (normalized_kernelLifting_hasBlockAdjointZeroProfile m k s d T hT)
    a b ha hb hεa hεb
  intro x y hxy
  exact ((productNormalization m k s d).birkhoffJamesOrthogonal_map_iff _ _).2
    (hBJ x y hxy)

/-- Necessity refers only to the parities of blocks of size at least two;
scalar blocks impose no intrinsic parity constraint. -/
theorem noncommutative_parities_equal_of_forward_kernel_lifting
    (T : ProductAlgebra m ≃ ProductAlgebra k)
    (hT : IsKernelLifting (productFilterAction m k s d) T)
    (hBJ : ∀ x y, BirkhoffJamesOrthogonal ℂ x y →
      BirkhoffJamesOrthogonal ℂ (T x) (T y)) :
    ∀ a b, 2 ≤ m a → 2 ≤ m b → (d a).parity = (d b).parity := by
  intro a b ha hb
  cases hεa : (d a).parity <;> cases hεb : (d b).parity
  · rfl
  · exact False.elim (mixed_parities_exclude_forward_kernel_lifting m k s d
      b a hb ha hεb hεa T hT hBJ)
  · exact False.elim (mixed_parities_exclude_forward_kernel_lifting m k s d
      a b ha hb hεa hεb T hT hBJ)
  · rfl

end Implemented
end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
