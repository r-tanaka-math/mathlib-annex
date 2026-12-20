/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorCoordinates
import MathlibAnnex.Analysis.InnerProductSpace.OperatorZeroProfileRigidity
import MathlibAnnex.Analysis.Normed.GeometricStructure.FiniteSupPhase
import MathlibAnnex.Analysis.Normed.GeometricStructure.SemilinearOrthogonality

/-!
# The partial-adjoint obstruction on actual operator blocks

The carrier is the product of two full bounded-operator C⋆-algebras with its
actual maximum operator norm. The two block sizes may differ. The scalar
corner is connected to this carrier by an explicit complex-linear isometry.

The negative result allows an arbitrary function whose complete coefficient
zero profiles perform first-block adjoint and second-block identity. Thus it
applies, in particular, to every set-theoretic bijective kernel lifting with
these prescribed coefficient-kernel images. It assumes neither continuity nor
linearity nor any global compatibility among its point-dependent scalars.
-/

set_option autoImplicit false
noncomputable section

open scoped ComplexConjugate

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.FiniteSupPhase

/-- The two actual coefficient kernels in the product algebra. -/
def firstCoefficientKernel (m n : ℕ) (ξ η : Hilbert m) : Set (Algebra m × Algebra n) :=
  {z | inner ℂ η (z.1 ξ) = 0}

def secondCoefficientKernel (m n : ℕ) (ξ η : Hilbert n) : Set (Algebra m × Algebra n) :=
  {z | inner ℂ η (z.2 ξ) = 0}

/-- No surjectivity, continuity, or linearity is built into this zero-profile
condition. It is a necessary condition for the prescribed kernel action. -/
def HasPartialAdjointZeroProfile (m n : ℕ)
    (T : Algebra m × Algebra n → Algebra m × Algebra n) : Prop :=
  ∀ z,
    (∀ ξ η : Hilbert m,
      inner ℂ η (z.1 ξ) = 0 ↔ inner ℂ ξ ((T z).1 η) = 0) ∧
    (∀ ξ η : Hilbert n,
      inner ℂ η (z.2 ξ) = 0 ↔ inner ℂ η ((T z).2 ξ) = 0)

/-- Literal kernel images for a bijection give the required coefficient
membership equivalences. No closure or BJ property is used here. -/
theorem hasPartialAdjointZeroProfile_of_kernel_images (m n : ℕ)
    (T : (Algebra m × Algebra n) ≃ (Algebra m × Algebra n))
    (hfirst : ∀ ξ η : Hilbert m,
      T '' firstCoefficientKernel m n ξ η = firstCoefficientKernel m n η ξ)
    (hsecond : ∀ ξ η : Hilbert n,
      T '' secondCoefficientKernel m n ξ η = secondCoefficientKernel m n ξ η) :
    HasPartialAdjointZeroProfile m n T := by
  have hmem (S R : Set (Algebra m × Algebra n)) (hSR : T '' S = R) (z) :
      z ∈ S ↔ T z ∈ R := by
    rw [← hSR]
    constructor
    · exact fun hz => ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      exact T.injective hwz ▸ hw
  intro z
  exact ⟨fun ξ η => hmem _ _ (hfirst ξ η) z,
    fun ξ η => hmem _ _ (hsecond ξ η) z⟩

/-- The fixed nonzero scalar on each component is forced by all vector
coefficient tests, and may vary with `z`. -/
theorem scalarForm_of_partialAdjointZeroProfile (m n : ℕ)
    (T : Algebra m × Algebra n → Algebra m × Algebra n)
    (hT : HasPartialAdjointZeroProfile m n T)
    (z : Algebra m × Algebra n) (hz₁ : z.1 ≠ 0) (hz₂ : z.2 ≠ 0) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ T z = (a • z.1.adjoint, b • z.2) := by
  have hzadj : z.1.adjoint ≠ 0 := by
    intro hz
    have h := congrArg (fun X : Algebra m => X.adjoint) hz
    exact hz₁ (by simpa using h)
  have hfirst : ∀ ξ η : Hilbert m,
      inner ℂ η (z.1.adjoint ξ) = 0 ↔ inner ℂ η ((T z).1 ξ) = 0 := by
    intro ξ η
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_eq_zero_symm.trans ((hT z).1 η ξ)
  obtain ⟨a, ha, h₁⟩ :=
    ContinuousLinearMap.exists_ne_zero_eq_smul_of_forall_inner_eq_zero_iff
      z.1.adjoint (T z).1 hzadj hfirst
  obtain ⟨b, hb, h₂⟩ :=
    ContinuousLinearMap.exists_ne_zero_eq_smul_of_forall_inner_eq_zero_iff
      z.2 (T z).2 hz₂ (hT z).2
  exact ⟨a, b, ha, hb, Prod.ext h₁ h₂⟩

/-- The partial adjoint itself is a surjective real-linear isometry. This
positive statement is independent of the later complex-BJ obstruction. -/
def partialAdjoint (m n : ℕ) :
    (Algebra m × Algebra n) ≃ₗᵢ[ℝ] (Algebra m × Algebra n) where
  toFun z := (z.1.adjoint, z.2)
  invFun z := (z.1.adjoint, z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by simp
  map_smul' r z := by
    apply Prod.ext
    · change (r • z.1).adjoint = r • z.1.adjoint
      erw [RCLike.real_smul_eq_coe_smul (K := ℂ) r z.1,
        RCLike.real_smul_eq_coe_smul (K := ℂ) r z.1.adjoint,
        ContinuousLinearMap.adjoint.map_smulₛₗ]
      simp
    · rfl
  norm_map' z := by
    change ‖(z.1.adjoint, z.2)‖ = ‖z‖
    simp only [Prod.norm_def, ContinuousLinearMap.adjoint.norm_map]

@[simp] theorem partialAdjoint_apply (m n : ℕ) (z : Algebra m × Algebra n) :
    partialAdjoint m n z = (z.1.adjoint, z.2) := rfl

theorem partialAdjoint_hasZeroProfile (m n : ℕ) :
    HasPartialAdjointZeroProfile m n (partialAdjoint m n) := by
  intro z
  constructor
  · intro ξ η
    simp only [partialAdjoint_apply, ContinuousLinearMap.adjoint_inner_right]
    exact inner_eq_zero_symm
  · intro ξ η
    rfl

/-- A genuine maximum-norm embedding into two operator blocks, padded by zero
outside their first two basis coordinates. -/
def twoBlockCorner (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Coordinate → ℂ) →ₗᵢ[ℂ] (Algebra m × Algebra n) where
  toFun z := (twoCornerDiagonal m hm (fun k => z (0, k)),
    twoCornerDiagonal n hn (fun k => z (1, k)))
  map_add' z w := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
      Pi.add_apply, ← map_add] <;> rfl
  map_smul' c z := by
    apply Prod.ext
    · exact (twoCornerDiagonal m hm).map_smul c (fun k => z (0, k))
    · exact (twoCornerDiagonal n hn).map_smul c (fun k => z (1, k))
  norm_map' z := by
    change ‖(twoCornerDiagonal m hm (fun k => z (0, k)),
      twoCornerDiagonal n hn (fun k => z (1, k)))‖ = ‖z‖
    simp only [Prod.norm_def, norm_twoCornerDiagonal]
    apply le_antisymm
    · apply max_le
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
          (fun k => norm_le_pi_norm z (0, k))
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
          (fun k => norm_le_pi_norm z (1, k))
    · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
      rintro ⟨i, k⟩
      fin_cases i
      · exact (norm_le_pi_norm (fun k => z (0, k)) k).trans (le_max_left _ _)
      · exact (norm_le_pi_norm (fun k => z (1, k)) k).trans (le_max_right _ _)

@[simp] theorem twoBlockCorner_apply (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (z : Coordinate → ℂ) :
    twoBlockCorner m n hm hn z =
      (twoCornerDiagonal m hm (fun k => z (0, k)),
       twoCornerDiagonal n hn (fun k => z (1, k))) := rfl

private theorem twoBlockCorner_fst_ne_zero (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (z : Coordinate → ℂ) (k : Fin 2) (hk : z (0, k) ≠ 0) :
    (twoBlockCorner m n hm hn z).1 ≠ 0 := by
  intro h
  have hz := (twoCornerDiagonal_eq_zero_iff m hm (fun k => z (0, k))).1 h
  exact hk (congrFun hz k)

private theorem twoBlockCorner_snd_ne_zero (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (z : Coordinate → ℂ) (k : Fin 2) (hk : z (1, k) ≠ 0) :
    (twoBlockCorner m n hm hn z).2 ≠ 0 := by
  intro h
  have hz := (twoCornerDiagonal_eq_zero_iff n hn (fun k => z (1, k))).1 h
  exact hk (congrFun hz k)

theorem twoBlockCorner_scaled_corner (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (j : Fin 2) (a b : ℂ) :
    twoBlockCorner m n hm hn (corner j a b) =
      (a • (twoBlockCorner m n hm hn (corner j 1 1)).1.adjoint,
       b • (twoBlockCorner m n hm hn (corner j 1 1)).2) := by
  apply Prod.ext
  · change twoCornerDiagonal m hm _ = a • (twoCornerDiagonal m hm _).adjoint
    rw [adjoint_twoCornerDiagonal, ← (twoCornerDiagonal m hm).map_smul]
    congr 1
    funext k
    by_cases hk : k = j <;> simp [corner, hk]
  · change twoCornerDiagonal n hn _ = b • twoCornerDiagonal n hn _
    rw [← (twoCornerDiagonal n hn).map_smul]
    congr 1
    funext k
    by_cases hk : k = j <;> simp [corner, hk]

theorem twoBlockCorner_scaled_realWitness (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (a b : ℂ) :
    twoBlockCorner m n hm hn (realWitness a b) =
      (a • (twoBlockCorner m n hm hn (realWitness 1 1)).1.adjoint,
       b • (twoBlockCorner m n hm hn (realWitness 1 1)).2) := by
  apply Prod.ext
  · change twoCornerDiagonal m hm _ = a • (twoCornerDiagonal m hm _).adjoint
    rw [adjoint_twoCornerDiagonal, ← (twoCornerDiagonal m hm).map_smul]
    congr 1
    funext k
    simp [realWitness]
  · change twoCornerDiagonal n hn _ = b • twoCornerDiagonal n hn _
    rw [← (twoCornerDiagonal n hn).map_smul]
    congr 1
    funext k
    simp [realWitness]

theorem twoBlockCorner_scaled_imaginaryWitness (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c d : ℂ) :
    twoBlockCorner m n hm hn (mixedImaginaryWitness c d) =
      (c • (twoBlockCorner m n hm hn imaginaryWitness).1.adjoint,
       d • (twoBlockCorner m n hm hn imaginaryWitness).2) := by
  apply Prod.ext
  · change twoCornerDiagonal m hm _ = c • (twoCornerDiagonal m hm _).adjoint
    rw [adjoint_twoCornerDiagonal, ← (twoCornerDiagonal m hm).map_smul]
    congr 1
    funext k
    fin_cases k <;> simp [mixedImaginaryWitness, imaginaryWitness, mul_comm]
  · change twoCornerDiagonal n hn _ = d • twoCornerDiagonal n hn _
    rw [← (twoCornerDiagonal n hn).map_smul]
    congr 1
    funext k
    fin_cases k <;> simp [mixedImaginaryWitness, imaginaryWitness, mul_comm]

/-- No function with the mixed identity/adjoint zero-profile action can
preserve all complex BJ relations forward. The blocks may have unequal size. -/
theorem not_preserves_birkhoffJamesOrthogonal_of_partialAdjointZeroProfile
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (T : Algebra m × Algebra n → Algebra m × Algebra n)
    (hT : HasPartialAdjointZeroProfile m n T) :
    ¬ (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
      BirkhoffJamesOrthogonal ℂ (T x) (T y)) := by
  intro hBJ
  let L := twoBlockCorner m n hm hn
  have hex (j : Fin 2) := scalarForm_of_partialAdjointZeroProfile m n T hT
    (L (corner j 1 1))
    (twoBlockCorner_fst_ne_zero m n hm hn (corner j 1 1) j (by simp))
    (twoBlockCorner_snd_ne_zero m n hm hn (corner j 1 1) j (by simp))
  choose α β hα hβ hX using hex
  obtain ⟨a, b, ha, hb, hY₀⟩ := scalarForm_of_partialAdjointZeroProfile m n T hT
    (L (realWitness 1 1))
    (twoBlockCorner_fst_ne_zero m n hm hn (realWitness 1 1) 0 (by simp [realWitness]))
    (twoBlockCorner_snd_ne_zero m n hm hn (realWitness 1 1) 0 (by simp [realWitness]))
  obtain ⟨c, d, hc, hd, hY⟩ := scalarForm_of_partialAdjointZeroProfile m n T hT
    (L imaginaryWitness)
    (twoBlockCorner_fst_ne_zero m n hm hn imaginaryWitness 0 (by simp [imaginaryWitness]))
    (twoBlockCorner_snd_ne_zero m n hm hn imaginaryWitness 0 (by simp [imaginaryWitness]))
  have hX' (j) : T (L (corner j 1 1)) = L (corner j (α j) (β j)) :=
    (hX j).trans (twoBlockCorner_scaled_corner m n hm hn j (α j) (β j)).symm
  have hY₀' : T (L (realWitness 1 1)) = L (realWitness a b) :=
    hY₀.trans (twoBlockCorner_scaled_realWitness m n hm hn a b).symm
  have hY' : T (L imaginaryWitness) = L (mixedImaginaryWitness c d) :=
    hY.trans (twoBlockCorner_scaled_imaginaryWitness m n hm hn c d).symm
  apply four_witness_contradiction α β a b c d hα hβ ha hb hc hd
  · intro j
    apply (L.birkhoffJamesOrthogonal_map_iff _ _).1
    rw [← hX' j, ← hY₀']
    apply hBJ
    exact (L.birkhoffJamesOrthogonal_map_iff _ _).2 (corner_birkhoffJames_realWitness j)
  · intro j
    apply (L.birkhoffJamesOrthogonal_map_iff _ _).1
    rw [← hX' j, ← hY']
    apply hBJ
    exact (L.birkhoffJamesOrthogonal_map_iff _ _).2 (corner_birkhoffJames_imaginaryWitness j)

/-- The universal bijective-kernel-lift obstruction follows without any
additional regularity assumptions on the bijection. -/
theorem not_preserves_birkhoffJamesOrthogonal_of_partialAdjoint_kernel_images
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (T : (Algebra m × Algebra n) ≃ (Algebra m × Algebra n))
    (hfirst : ∀ ξ η : Hilbert m,
      T '' firstCoefficientKernel m n ξ η = firstCoefficientKernel m n η ξ)
    (hsecond : ∀ ξ η : Hilbert n,
      T '' secondCoefficientKernel m n ξ η = secondCoefficientKernel m n ξ η) :
    ¬ (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
      BirkhoffJamesOrthogonal ℂ (T x) (T y)) :=
  not_preserves_birkhoffJamesOrthogonal_of_partialAdjointZeroProfile m n hm hn T
    (hasPartialAdjointZeroProfile_of_kernel_images m n T hfirst hsecond)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
