import MathlibAnnex.Analysis.Convex.PluckerBody.Weighted
import MathlibAnnex.Analysis.Convex.ExtremeSupport
import MathlibAnnex.Analysis.Normed.Operator.FiniteRecovery

/-!
# Supporting faces for independently weighted maximal minors

The satellite optimizer, finite net, and determinant gap are the existing
public Annex providers.  The new bridge below keeps an arbitrarily supplied
maximizing map `A`: it proves that `finMapConfiguration A` maximizes the very
same polynomial, and never replaces `A` by an existentially selected map.

The specifications of the public choice `maxSatelliteConfiguration` are
unfolded locally. No generated private declaration name is referenced.
This is an uncompiled source candidate for the pinned Annex release.
-/

noncomputable section
set_option autoImplicit false

open Set Module
open scoped BigOperators

namespace MathlibAnnex.PluckerSupport

open Satellite FiniteSup FiniteSup.Bridge

private instance modelFiniteDimensional {n : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) :
    FiniteDimensional ℝ (EquivalentSeminorm.Space M) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin n → ℝ))

/-- Membership obtained from the definition of the existing chosen optimizer. -/
theorem maxSatelliteConfiguration_mem_satelliteConfigurationSet
    {n : ℕ} (M : EquivalentSeminorm (Fin n → ℝ))
    (J : Type*) [Fintype J] (q : ℝ) (coeff : J → (Fin n → ℝ)) :
    maxSatelliteConfiguration M J q coeff ∈ satelliteConfigurationSet M J := by
  unfold maxSatelliteConfiguration
  generalize_proofs hex
  exact (Classical.choose_spec hex).1

/-- The absolute maximizing property of the existing public choice. -/
theorem configurationPolynomial_abs_le_maxSatelliteConfiguration
    {n : ℕ} (M : EquivalentSeminorm (Fin n → ℝ))
    (J : Type*) [Fintype J] (q : ℝ) (coeff : J → (Fin n → ℝ))
    {C : SatelliteConfiguration n J}
    (hC : C ∈ satelliteConfigurationSet M J) :
    |configurationPolynomial q coeff C| ≤
      |configurationPolynomial q coeff (maxSatelliteConfiguration M J q coeff)| := by
  unfold maxSatelliteConfiguration
  generalize_proofs hex
  exact (Classical.choose_spec hex).2 C hC

/-- The old satellite functional evaluates the independently weighted vector.
The volume used here is `w`, and the old ball volume cancels. -/
theorem orientedSatelliteSupport_volumeScaledMaximalMinors
    {m : ℕ} {J : Type*} [Fintype J]
    (M : EquivalentSeminorm (Fin (m + 1) → ℝ)) (w q : ℝ)
    (coeff : J → (Fin (m + 1) → ℝ))
    (Cstar C : SatelliteConfiguration (m + 1) J) :
    orientedSatelliteSupport q coeff Cstar
        (Matrix.volumeScaledMaximalMinors w (configurationFinMap C)) =
      w * ((if 0 ≤ configurationPolynomial q coeff Cstar then 1 else -1) *
        configurationPolynomial q coeff C) := by
  have h := orientedSatelliteSupport_configuration M q coeff Cstar C
  change orientedSatelliteSupport q coeff Cstar
      (Matrix.ballVolumeScaledMaximalMinors M (configurationFinMap C)) =
    M.closedUnitBallVolume *
      ((if 0 ≤ configurationPolynomial q coeff Cstar then 1 else -1) *
        configurationPolynomial q coeff C) at h
  rw [Matrix.volumeScaledMaximalMinors_eq_smul_ballVolumeScaledMaximalMinors M,
    map_smul, h]
  simp only [smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ w M.closedUnitBallVolume_pos.ne']

/-- Evaluation at the chosen orientation has the positive absolute value. -/
theorem orientedSatelliteSupport_volumeScaledMaximalMinors_self
    {m : ℕ} {J : Type*} [Fintype J]
    (M : EquivalentSeminorm (Fin (m + 1) → ℝ)) (w q : ℝ)
    (coeff : J → (Fin (m + 1) → ℝ))
    (Cstar : SatelliteConfiguration (m + 1) J) :
    orientedSatelliteSupport q coeff Cstar
        (Matrix.volumeScaledMaximalMinors w (configurationFinMap Cstar)) =
      w * |configurationPolynomial q coeff Cstar| := by
  rw [orientedSatelliteSupport_volumeScaledMaximalMinors M]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

/-- Taking absolute values removes the orientation, while retaining the same map. -/
theorem abs_orientedSatelliteSupport_volumeScaledMaximalMinors
    {m : ℕ} {J : Type*} [Fintype J]
    (M : EquivalentSeminorm (Fin (m + 1) → ℝ)) {w : ℝ} (hw : 0 < w)
    (q : ℝ) (coeff : J → (Fin (m + 1) → ℝ))
    (Cstar : SatelliteConfiguration (m + 1) J)
    (A : (Fin (m + 1) → ℝ) →L[ℝ]
      (Fin ((m + 1) + Fintype.card J) → ℝ)) :
    |orientedSatelliteSupport q coeff Cstar (Matrix.volumeScaledMaximalMinors w A)| =
      w * |configurationPolynomial q coeff (finMapConfiguration A)| := by
  have h := orientedSatelliteSupport_volumeScaledMaximalMinors M w q coeff
    Cstar (finMapConfiguration A)
  rw [configurationFinMap_finMapConfiguration] at h
  rw [h]
  split_ifs <;> simp [abs_mul, abs_of_pos hw]

/-- A maximizing configuration gives a maximum on the entire weighted body. -/
theorem orientedSatelliteSupport_le_of_mem_weightedBody
    {m : ℕ} {J : Type*} [Fintype J]
    (M : EquivalentSeminorm (Fin (m + 1) → ℝ)) {w : ℝ} (hw : 0 < w)
    (q : ℝ) (coeff : J → (Fin (m + 1) → ℝ))
    (Cstar : SatelliteConfiguration (m + 1) J)
    (hmax : ∀ C ∈ satelliteConfigurationSet M J,
      |configurationPolynomial q coeff C| ≤ |configurationPolynomial q coeff Cstar|)
    {z : Matrix.MaximalMinorIndex (m + 1) (Fin ((m + 1) + Fintype.card J)) → ℝ}
    (hz : z ∈ PluckerBody.weightedBody M w ((m + 1) + Fintype.card J)) :
    orientedSatelliteSupport q coeff Cstar z ≤
      orientedSatelliteSupport q coeff Cstar
        (Matrix.volumeScaledMaximalMinors w (configurationFinMap Cstar)) := by
  let ℓ := orientedSatelliteSupport q coeff Cstar
  let t : ℝ := ℓ (Matrix.volumeScaledMaximalMinors w (configurationFinMap Cstar))
  have hraw : PluckerBody.weightedGenerators M w ((m + 1) + Fintype.card J) ⊆
      {z | ℓ z ≤ t} := by
    rintro z ⟨A, hA, hpos | hneg⟩
    · rw [hpos]
      calc
        ℓ (Matrix.volumeScaledMaximalMinors w A) ≤
            |ℓ (Matrix.volumeScaledMaximalMinors w A)| := le_abs_self _
        _ = w * |configurationPolynomial q coeff (finMapConfiguration A)| :=
          abs_orientedSatelliteSupport_volumeScaledMaximalMinors M hw q coeff Cstar A
        _ ≤ w * |configurationPolynomial q coeff Cstar| :=
          mul_le_mul_of_nonneg_left (hmax _ (finMapConfiguration_mem M hA)) hw.le
        _ = t := (orientedSatelliteSupport_volumeScaledMaximalMinors_self M w q coeff Cstar).symm
    · change ℓ z ≤ t
      rw [hneg, map_neg]
      calc
        -ℓ (Matrix.volumeScaledMaximalMinors w A) ≤
            |ℓ (Matrix.volumeScaledMaximalMinors w A)| := neg_le_abs _
        _ = w * |configurationPolynomial q coeff (finMapConfiguration A)| :=
          abs_orientedSatelliteSupport_volumeScaledMaximalMinors M hw q coeff Cstar A
        _ ≤ w * |configurationPolynomial q coeff Cstar| :=
          mul_le_mul_of_nonneg_left (hmax _ (finMapConfiguration_mem M hA)) hw.le
        _ = t := (orientedSatelliteSupport_volumeScaledMaximalMinors_self M w q coeff Cstar).symm
  have hconv : Convex ℝ {z | ℓ z ≤ t} := by
    intro x hx y hy a b ha hb hab
    change ℓ (a • x + b • y) ≤ t
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      a * ℓ x + b * ℓ y ≤ a * t + b * t :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = t := by rw [← add_mul, hab, one_mul]
  exact convexHull_min hraw hconv hz

/-- The same arbitrarily supplied maximizing `A` maximizes the satellite
polynomial.  This is the universal bridge missing from the old existential API. -/
theorem configurationPolynomial_abs_le_of_weighted_maximality
    {m : ℕ} {J : Type*} [Fintype J]
    (M : EquivalentSeminorm (Fin (m + 1) → ℝ)) {w : ℝ} (hw : 0 < w)
    (q : ℝ) (coeff : J → (Fin (m + 1) → ℝ))
    (Cstar : SatelliteConfiguration (m + 1) J)
    (hCstar : Cstar ∈ satelliteConfigurationSet M J)
    (hstar : ∀ C ∈ satelliteConfigurationSet M J,
      |configurationPolynomial q coeff C| ≤ |configurationPolynomial q coeff Cstar|)
    (A : (Fin (m + 1) → ℝ) →L[ℝ]
      (Fin ((m + 1) + Fintype.card J) → ℝ))
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hmax : ∀ z ∈ PluckerBody.weightedBody M w ((m + 1) + Fintype.card J),
      orientedSatelliteSupport q coeff Cstar z ≤
        orientedSatelliteSupport q coeff Cstar (τ • Matrix.volumeScaledMaximalMinors w A)) :
    ∀ C ∈ satelliteConfigurationSet M J,
      |configurationPolynomial q coeff C| ≤
        |configurationPolynomial q coeff (finMapConfiguration A)| := by
  have hraw : Matrix.volumeScaledMaximalMinors w (configurationFinMap Cstar) ∈
      PluckerBody.weightedBody M w ((m + 1) + Fintype.card J) :=
    PluckerBody.weightedGenerators_subset_weightedBody M w
      ⟨configurationFinMap Cstar, (configuration_contraction_iff M Cstar).2 hCstar, Or.inl rfl⟩
  have h := hmax _ hraw
  rw [orientedSatelliteSupport_volumeScaledMaximalMinors_self M] at h
  have hsigned :
      orientedSatelliteSupport q coeff Cstar (τ • Matrix.volumeScaledMaximalMinors w A) ≤
        |orientedSatelliteSupport q coeff Cstar (Matrix.volumeScaledMaximalMinors w A)| := by
    rcases hτ with rfl | rfl
    · simpa using le_abs_self (orientedSatelliteSupport q coeff Cstar
        (Matrix.volumeScaledMaximalMinors w A))
    · simpa using neg_le_abs (orientedSatelliteSupport q coeff Cstar
        (Matrix.volumeScaledMaximalMinors w A))
  rw [abs_orientedSatelliteSupport_volumeScaledMaximalMinors M hw] at hsigned
  have hstar_le : |configurationPolynomial q coeff Cstar| ≤
      |configurationPolynomial q coeff (finMapConfiguration A)| :=
    (mul_le_mul_iff_right₀ hw).mp (h.trans hsigned)
  intro C hC
  exact (hstar C hC).trans hstar_le

end MathlibAnnex.PluckerSupport

open MathlibAnnex MathlibAnnex.Satellite MathlibAnnex.FiniteSup
  MathlibAnnex.FiniteSup.Bridge MathlibAnnex.PluckerSupport MathlibAnnex.PluckerBody

/-- Every maximizing signed raw representation has the asserted estimates for
its own `A`, at the fixed satellite dimension and fixed supporting functional. -/
theorem MathlibAnnex.PluckerBody.exists_supporting_form_weighted
    {m : ℕ} (M : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
    {w ε : ℝ} (hw : 0 < w) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ,
      ∃ ℓ : (MathlibAnnex.Matrix.MaximalMinorIndex (m + 1)
        (Fin ((m + 1) + k)) → ℝ) →L[ℝ] ℝ,
      (∃ A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin ((m + 1) + k) → ℝ),
        M.IsContraction A ∧
        ∀ z ∈ MathlibAnnex.PluckerBody.weightedBody M w ((m + 1) + k),
          ℓ z ≤ ℓ (MathlibAnnex.Matrix.volumeScaledMaximalMinors w A)) ∧
      ∀ (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin ((m + 1) + k) → ℝ))
        (τ : ℝ),
        M.IsContraction A →
        (τ = 1 ∨ τ = -1) →
        (∀ z ∈ MathlibAnnex.PluckerBody.weightedBody M w ((m + 1) + k),
          ℓ z ≤ ℓ (τ • MathlibAnnex.Matrix.volumeScaledMaximalMinors w A)) →
        (∀ y : Fin (m + 1) → ℝ, M.p y = 1 → 1 - ε < ‖A y‖) ∧
        ((LinearMap.toMatrix' A.toLinearMap).submatrix (Fin.castAdd k) id).det ≠ 0 := by
  classical
  letI : FiniteDimensional ℝ (EquivalentSeminorm.Space M) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (m + 1) → ℝ))
  let b : Basis (Fin (m + 1)) ℝ (EquivalentSeminorm.Space M) := Pi.basisFun ℝ _
  let η : ℝ := DeterminantFrame.determinantMaximum b / 2
  have hD : 0 < DeterminantFrame.determinantMaximum b :=
    DeterminantFrame.determinantMaximum_pos b
  have hη : 0 < η := by dsimp [η]; linarith
  have hηD : η < DeterminantFrame.determinantMaximum b := by dsimp [η]; linarith
  obtain ⟨H, Cnet, q, hq, hgap, _⟩ :=
    Satellite.exists_goodSatellitePackage M hη hηD hε0
  let coeff : Cnet.centers → (Fin (m + 1) → ℝ) := fun c => c.1
  let Cstar := maxSatelliteConfiguration M Cnet.centers q coeff
  let ℓ := orientedSatelliteSupport q coeff Cstar
  have hCstar : Cstar ∈ satelliteConfigurationSet M Cnet.centers :=
    maxSatelliteConfiguration_mem_satelliteConfigurationSet M Cnet.centers q coeff
  have hstar : ∀ C ∈ satelliteConfigurationSet M Cnet.centers,
      |configurationPolynomial q coeff C| ≤ |configurationPolynomial q coeff Cstar| := by
    intro C hC
    exact configurationPolynomial_abs_le_maxSatelliteConfiguration M Cnet.centers q coeff hC
  refine ⟨Fintype.card Cnet.centers, ℓ,
    ⟨configurationFinMap Cstar, (configuration_contraction_iff M Cstar).2 hCstar, ?_⟩, ?_⟩
  · intro z hz
    exact orientedSatelliteSupport_le_of_mem_weightedBody M hw q coeff Cstar hstar hz
  · intro A τ hA hτ hmax
    have hC := finMapConfiguration_mem (J := Cnet.centers) M hA
    have hPmax := configurationPolynomial_abs_le_of_weighted_maximality
      M hw q coeff Cstar hCstar hstar A hτ hmax
    constructor
    · intro y hy
      obtain ⟨a, ha⟩ := Satellite.finiteNet_absoluteMaximizer_satellites_one_sub_epsilon
        M hη.le hηD hε0 H Cnet hq hgap hC hPmax hy
      have hcoord : |(finMapConfiguration A).2 a y| ≤ ‖A y‖ := by
        simpa only [finMapConfiguration_satellite_apply, Real.norm_eq_abs] using
          norm_le_pi_norm (A y) (Fin.natAdd (m + 1) (Fintype.equivFin Cnet.centers a))
      exact ha.trans_le hcoord
    · have hnear := Satellite.absoluteMaximizer_base_nearMax
        M hη.le hq coeff hgap hC hPmax
      have hbound : DeterminantFrame.determinantMaximum b - η ≤
          |DeterminantFrame.frameDeterminant (Pi.basisFun ℝ (Fin (m + 1)))
            (finMapConfiguration A).1| := hnear.2
      have hdet : DeterminantFrame.frameDeterminant (Pi.basisFun ℝ (Fin (m + 1)))
          (finMapConfiguration A).1 ≠ 0 := by
        apply abs_pos.mp
        linarith
      have hmatrix : (LinearMap.toMatrix' A.toLinearMap).submatrix
          (Fin.castAdd (Fintype.card Cnet.centers)) id =
          DeterminantFrame.frameMatrix (Pi.basisFun ℝ (Fin (m + 1)))
            (finMapConfiguration A).1 := by
        ext i j
        simp [DeterminantFrame.frameMatrix, Pi.basisFun_apply,
          finMapConfiguration_base_apply, LinearMap.toMatrix']
      simpa only [hmatrix, DeterminantFrame.frameDeterminant] using hdet

/-- The extreme point, both raw memberships, and its actual target representation
are retained together. The target map is not reselected after the extreme point. -/
theorem MathlibAnnex.PluckerBody.exists_extreme_weighted_generator_almost_isometric
    {m : ℕ}
    (M N : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hBodies : ∀ k : ℕ,
      MathlibAnnex.PluckerBody.weightedBody M α ((m + 1) + k) =
        MathlibAnnex.PluckerBody.weightedBody N β ((m + 1) + k)) :
    ∃ k : ℕ,
      ∃ ℓ : (MathlibAnnex.Matrix.MaximalMinorIndex (m + 1)
        (Fin ((m + 1) + k)) → ℝ) →L[ℝ] ℝ,
      ∃ z : MathlibAnnex.Matrix.MaximalMinorIndex (m + 1)
        (Fin ((m + 1) + k)) → ℝ,
      ∃ τ : ℝ,
      ∃ A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin ((m + 1) + k) → ℝ),
        z ∈ (MathlibAnnex.PluckerBody.weightedBody M α ((m + 1) + k)).extremePoints ℝ ∧
        z ∈ MathlibAnnex.PluckerBody.weightedGenerators M α ((m + 1) + k) ∧
        z ∈ MathlibAnnex.PluckerBody.weightedGenerators N β ((m + 1) + k) ∧
        (∀ t ∈ MathlibAnnex.PluckerBody.weightedBody M α ((m + 1) + k), ℓ t ≤ ℓ z) ∧
        (τ = 1 ∨ τ = -1) ∧
        z = τ • MathlibAnnex.Matrix.volumeScaledMaximalMinors β A ∧
        N.IsContraction A ∧
        (∀ y : Fin (m + 1) → ℝ, (1 - ε) * N.p y ≤ ‖A y‖) ∧
        ((LinearMap.toMatrix' A.toLinearMap).submatrix (Fin.castAdd k) id).det ≠ 0 ∧
        Function.Injective A := by
  classical
  obtain ⟨k, ℓ, _hexists, hgood⟩ := exists_supporting_form_weighted N hβ hε0 hε1
  obtain ⟨z, hzext, hzM, hzN, hzmax⟩ :=
    MathlibAnnex.exists_mem_extremePoints_inter_of_convexHull_eq
      (isCompact_weightedGenerators M α) (weightedGenerators_nonempty M α)
      (isCompact_weightedGenerators N β) (weightedGenerators_nonempty N β)
      (hBodies k) ℓ
  obtain ⟨A, hA, hrepr⟩ := hzN
  obtain ⟨τ, hτ, hzτ⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      z = τ • Matrix.volumeScaledMaximalMinors β A := by
    rcases hrepr with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  have hmax : ∀ t ∈ weightedBody N β ((m + 1) + k),
      ℓ t ≤ ℓ (τ • Matrix.volumeScaledMaximalMinors β A) := by
    intro t ht
    have ht' : t ∈ weightedBody M α ((m + 1) + k) := by rwa [hBodies k]
    simpa only [← hzτ] using hzmax t ht'
  obtain ⟨hunit, hdet⟩ := hgood A τ hA hτ hmax
  have hlower : ∀ y : Fin (m + 1) → ℝ, (1 - ε) * N.p y ≤ ‖A y‖ := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · exact (FiniteSup.FinMapAlmostIsometric.lower_of_ne_zero hunit hy).le
  have hinj : Function.Injective A := by
    intro x y hxy
    have h := hlower (x - y)
    rw [map_sub A, hxy, sub_self, norm_zero] at h
    have hp : N.p (x - y) = 0 := by
      have hp_le : N.p (x - y) ≤ 0 :=
        (mul_le_mul_iff_right₀ (sub_pos.mpr hε1)).mp (by simpa only [mul_zero] using h)
      exact le_antisymm hp_le (apply_nonneg N.p (x - y))
    exact sub_eq_zero.mp (N.eq_zero_of_apply_eq_zero hp)
  refine ⟨k, ℓ, z, τ, A, hzext, hzM, ?_, hzmax, hτ, hzτ, hA, hlower, hdet, hinj⟩
  exact ⟨A, hA, hrepr⟩
