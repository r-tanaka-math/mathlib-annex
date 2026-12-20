/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochSphere
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Scalar rigidity of the real two-sphere

No continuity or measurability is assumed. The proof constructs the
orthonormal image frame, proves local additivity of `g(sqrt s)^2`, proves
agreement on rational points, and uses rational order density. The explicit
half-value witness and a small positive comparison fix all the signs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Projectivization.BlochSphere

private theorem local_additive_eq_id (k : ℝ → ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = 1)
    (hknonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ k s)
    (hkadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → k (s + t) = k s + k t) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, k s = s := by
  have hkmono : MonotoneOn k (Set.Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have h := hkadd s (t - s) hs.1 (sub_nonneg.mpr hst) (by linarith [ht.2])
    have hnon := hknonneg (t - s) ⟨sub_nonneg.mpr hst, by linarith [ht.2, hs.1]⟩
    have he : s + (t - s) = t := by ring
    rw [he] at h
    linarith
  have hknat : ∀ (n : ℕ) (s : ℝ), 0 ≤ s → (n : ℝ) * s ≤ 1 →
      k ((n : ℝ) * s) = (n : ℝ) * k s := by
    intro n
    induction n with
    | zero => intro s hs hn; simp only [Nat.cast_zero, zero_mul, hk₀]
    | succ n ih =>
      intro s hs hn
      have hns : (n : ℝ) * s ≤ 1 := by
        rw [Nat.cast_succ] at hn
        nlinarith
      rw [Nat.cast_succ, add_mul, one_mul]
      rw [hkadd ((n : ℝ) * s) s (mul_nonneg (Nat.cast_nonneg n) hs) hs
        (by simpa only [Nat.cast_succ, add_mul, one_mul] using hn), ih s hs hns]
      ring
  have hkfrac : ∀ (m n : ℕ), 0 < n → m ≤ n →
      k ((m : ℝ) / (n : ℝ)) = (m : ℝ) / (n : ℝ) := by
    intro m n hn hmn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hunit : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [ne_of_gt hnR]
    have hbase := hknat n (1 / (n : ℝ)) (by positivity) (by rw [hunit])
    rw [hunit, hk₁] at hbase
    have hkunit : k (1 / (n : ℝ)) = 1 / (n : ℝ) := by
      apply (eq_div_iff (ne_of_gt hnR)).mpr
      nlinarith
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hmle : (m : ℝ) * (1 / (n : ℝ)) ≤ 1 := by
      calc
        (m : ℝ) * (1 / (n : ℝ)) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmnR (by positivity)
        _ = 1 := hunit
    have hm := hknat m (1 / (n : ℝ)) (by positivity) hmle
    rw [hkunit] at hm
    simpa only [one_div, div_eq_mul_inv, one_mul] using hm
  have hkrat : ∀ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 → k q = q := by
    intro q hq
    have hq0 : 0 ≤ q := by exact_mod_cast hq.1
    have hn0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hrepr : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hn0).symm
    have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hm : q.num.toNat ≤ q.den := by
      have hh : (q.num.toNat : ℝ) / (q.den : ℝ) ≤ 1 := by
        rw [← hrepr]
        exact hq.2
      have hh' := (div_le_one hd).mp hh
      exact_mod_cast hh'
    rw [hrepr]
    exact hkfrac q.num.toNat q.den q.den_pos hm
  intro s hs
  have hks0 := hknonneg s hs
  have hks1 : k s ≤ 1 := by
    simpa only [hk₁] using hkmono hs ⟨by norm_num, le_rfl⟩ hs.2
  apply le_antisymm
  · by_contra h
    have hlt : s < k s := lt_of_not_ge h
    obtain ⟨q, hsq, hqk⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    have hmono := hkmono hs hq hsq.le
    rw [hkrat q hq] at hmono
    linarith
  · by_contra h
    have hlt : k s < s := lt_of_not_ge h
    obtain ⟨q, hkq, hqs⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    have hmono := hkmono hq hs hqs.le
    rw [hkrat q hq] at hmono
    linarith

/-- A sphere bijection cannot nontrivially reparametrize all dot products.
Only the range and injectivity on possible dot products are required of `g`. -/
theorem eq_id_of_reparametrization (F : BlochSphere ≃ BlochSphere) (g : ℝ → ℝ)
    (hgrange : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g t ∈ Set.Icc (-1 : ℝ) 1)
    (hginj : Set.InjOn g (Set.Icc (-1 : ℝ) 1))
    (hF : ∀ p q, dot (F p) (F q) = g (dot p q)) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, g t = t := by
  have hg₁ : g 1 = 1 := by
    simpa only [dot_self] using (hF (axis 0) (axis 0)).symm
  have hgm₁ : g (-1) = -1 := by
    have hmem := hgrange (-1) (by constructor <;> norm_num)
    have hne : g (-1) ≠ 1 := by
      intro h
      have he : (-1 : ℝ) = 1 := hginj (by constructor <;> norm_num)
        (by constructor <;> norm_num) (h.trans hg₁.symm)
      norm_num at he
    by_contra hne₀
    have hlow : -1 < g (-1) := lt_of_le_of_ne hmem.1 (Ne.symm hne₀)
    have hupp : g (-1) < 1 := lt_of_le_of_ne hmem.2 hne
    obtain ⟨q, r, hqr, hq, hr⟩ := exists_two_of_dot_level (F (axis 2)) hlow hupp
    have hqpre : dot (axis 2) (F.symm q) = -1 := by
      apply hginj (dot_mem_Icc _ _) (by constructor <;> norm_num)
      have hh := hF (axis 2) (F.symm q)
      rw [F.apply_symm_apply, hq] at hh
      exact hh.symm
    have hrpre : dot (axis 2) (F.symm r) = -1 := by
      apply hginj (dot_mem_Icc _ _) (by constructor <;> norm_num)
      have hh := hF (axis 2) (F.symm r)
      rw [F.apply_symm_apply, hr] at hh
      exact hh.symm
    apply hqr
    apply F.symm.injective
    rw [(dot_eq_neg_one_iff _ _).mp hqpre, (dot_eq_neg_one_iff _ _).mp hrpre]
  have hanti : ∀ p, F p.antipode = (F p).antipode := by
    intro p
    apply (dot_eq_neg_one_iff _ _).mp
    rw [hF, dot_antipode_right, dot_self, hgm₁]
  have hgodd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g (-t) = -g t := by
    intro t ht
    have hh := hF (axis 2) (latitude t ht).antipode
    simp only [hanti, dot_antipode_right, hF, dot_axis_latitude] at hh
    exact hh.symm
  have hg₀ : g 0 = 0 := by
    have hh := hgodd 0 (by constructor <;> norm_num)
    norm_num only [neg_zero] at hh
    linarith
  let frame : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => (F (axis i)).toEuclidean
  have hon : Orthonormal ℝ frame := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [frame, inner_toEuclidean, hF]
    fin_cases i <;> fin_cases j <;> simp [axis, dot, hg₀, hg₁]
  let basis := basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hbasis : Orthonormal ℝ basis := by
    simpa only [basis, coe_basisOfOrthonormalOfCardEqFinrank] using hon
  let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basis.toOrthonormalBasis hbasis
  have hb (i : Fin 3) : b i = frame i := by
    simp only [b, Module.Basis.coe_toOrthonormalBasis, basis,
      coe_basisOfOrthonormalOfCardEqFinrank]
  have hnorm : ∀ p : BlochSphere, (g p.x) ^ 2 + (g p.y) ^ 2 + (g p.z) ^ 2 = 1 := by
    intro p
    have hh := b.sum_sq_inner_right (F p).toEuclidean
    simp only [hb, frame, inner_toEuclidean, hF, norm_toEuclidean_sq] at hh
    simpa [Fin.sum_univ_succ, axis, dot, add_assoc] using hh
  have hdot : ∀ p q : BlochSphere,
      g (dot p q) = g p.x * g q.x + g p.y * g q.y + g p.z * g q.z := by
    intro p q
    have hh := b.sum_inner_mul_inner (F p).toEuclidean (F q).toEuclidean
    simp only [hb, frame, inner_toEuclidean, hF] at hh
    simpa [Fin.sum_univ_succ, axis, dot, add_assoc] using hh.symm
  let k : ℝ → ℝ := fun s => (g (Real.sqrt s)) ^ 2
  have hk₀ : k 0 = 0 := by simp only [k, Real.sqrt_zero, hg₀, zero_pow (by decide : 2 ≠ 0)]
  have hk₁ : k 1 = 1 := by simp only [k, Real.sqrt_one, hg₁, one_pow]
  have hkadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      k (s + t) = k s + k t := by
    intro s t hs ht hst
    have hr : 0 ≤ 1 - s - t := by linarith
    let p : BlochSphere := ⟨Real.sqrt s, Real.sqrt t, Real.sqrt (1 - s - t), by
      rw [Real.sq_sqrt hs, Real.sq_sqrt ht, Real.sq_sqrt hr]
      ring⟩
    let q : BlochSphere := ⟨Real.sqrt (s + t), 0, Real.sqrt (1 - s - t), by
      rw [Real.sq_sqrt (add_nonneg hs ht), Real.sq_sqrt hr]
      ring⟩
    have hp := hnorm p
    have hq := hnorm q
    dsimp [p, q] at hp hq
    simp only [hg₀, zero_pow (by decide : 2 ≠ 0), add_zero] at hq
    dsimp [k]
    linarith
  have hk : ∀ s ∈ Set.Icc (0 : ℝ) 1, k s = s :=
    local_additive_eq_id k hk₀ hk₁ (fun s _ => sq_nonneg _) hkadd
  have hgsq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (g t) ^ 2 = t ^ 2 := by
    intro t ht
    have htsq : t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
    have hh := hk (t ^ 2) htsq
    dsimp [k] at hh
    by_cases ht₀ : 0 ≤ t
    · simpa only [Real.sqrt_sq ht₀] using hh
    · have htneg : t < 0 := lt_of_not_ge ht₀
      rw [Real.sqrt_sq_eq_abs, abs_of_neg htneg, hgodd t ht, neg_sq] at hh
      exact hh
  let r : ℝ := Real.sqrt (1 / 2 : ℝ)
  have hr : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hrmem : r ∈ Set.Icc (-1 : ℝ) 1 := by
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    constructor <;> nlinarith
  have hgprod : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → g a * g b = a * b := by
    intro a b hab
    have ha : a ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg b]
    have hb' : b ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg a]
    let p : BlochSphere := ⟨a, b, Real.sqrt (1 - a ^ 2 - b ^ 2), by
      rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - a ^ 2 - b ^ 2)]
      ring⟩
    let z : BlochSphere := ⟨r, r, 0, by nlinarith⟩
    have hh : g (r * (a + b)) = g r * (g a + g b) := by
      have hh := hdot z p
      simpa only [dot, z, p, hg₀, zero_mul, add_zero, ← mul_add] using hh
    have ht : r * (a + b) ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa only [dot, z, p, zero_mul, add_zero, ← mul_add] using dot_mem_Icc z p
    have hs : (g r) ^ 2 * (g a + g b) ^ 2 = (r * (a + b)) ^ 2 := by
      calc
        (g r) ^ 2 * (g a + g b) ^ 2 = (g (r * (a + b))) ^ 2 := by rw [hh, mul_pow]
        _ = (r * (a + b)) ^ 2 := hgsq _ ht
    rw [hgsq r hrmem, hr, mul_pow, hr] at hs
    nlinarith [hgsq a ha, hgsq b hb']
  have hghalf : g (1 / 2 : ℝ) = 1 / 2 := by
    let p : BlochSphere := ⟨r, r, 0, by nlinarith⟩
    let q : BlochSphere := ⟨r, 0, r, by nlinarith⟩
    have hh := hdot p q
    simpa only [dot, p, q, hg₀, zero_mul, mul_zero, add_zero,
      ← pow_two, hr, hgsq r hrmem] using hh
  intro t ht
  by_cases ht₁ : t = 1
  · simpa only [ht₁] using hg₁
  by_cases htm₁ : t = -1
  · simpa only [htm₁] using hgm₁
  have htlow : -1 < t := lt_of_le_of_ne ht.1 (Ne.symm htm₁)
  have hthigh : t < 1 := lt_of_le_of_ne ht.2 ht₁
  let c : ℝ := Real.sqrt (1 - t ^ 2) / 2
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by norm_num)
  have hcsq : c ^ 2 = (1 - t ^ 2) / 4 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t ^ 2)]
    norm_num
  have hchalf : c ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have hgc : g c = c := by
    have hh := hgprod c (1 / 2) hchalf
    rw [hghalf] at hh
    linarith
  have htc : t ^ 2 + c ^ 2 ≤ 1 := by nlinarith
  have hh := hgprod t c htc
  rw [hgc] at hh
  exact mul_right_cancel₀ (ne_of_gt hc) hh

end Projectivization.BlochSphere
