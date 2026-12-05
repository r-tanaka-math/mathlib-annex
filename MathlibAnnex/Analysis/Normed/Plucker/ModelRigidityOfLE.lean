import MathlibAnnex.Analysis.Normed.Plucker.ModelRigidity

/-!
# Recovering a norm from the nontrivial Plücker dimensions

For `k < n` the index of maximal minors is empty.  Its real function space is
therefore a singleton, and every Plücker body is `{0}`.  This supplies the
missing low-dimensional equalities when the input quantifies only over `n ≤ k`.
The recovery providers are the existing independent providers; no boundary map
or convex-boundary extension theorem occurs in this module.

Source candidate only.  Elaboration / build / compiled axiom audit: NOT_RUN.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace MathlibAnnex
namespace PluckerBody

/-- There are no maximal-minor indices when the row dimension is too small. -/
theorem isEmpty_maximalMinorIndex_of_lt {n k : ℕ} (hk : k < n) :
    IsEmpty (Matrix.MaximalMinorIndex n (Fin k)) := by
  refine ⟨fun s => ?_⟩
  have hcard : n ≤ k := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i => s.orderedRows i) s.orderedRows.injective
  exact (Nat.not_le_of_lt hk) hcard

/-- A Plücker body below the source dimension is the singleton zero vector. -/
theorem body_eq_singleton_of_lt
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ)) (hk : k < n) :
    body M k = {0} := by
  letI : IsEmpty (Matrix.MaximalMinorIndex n (Fin k)) :=
    isEmpty_maximalMinorIndex_of_lt hk
  apply Set.Subset.antisymm
  · intro z _
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim z 0)
  · rintro z rfl
    obtain ⟨z, hz⟩ := generators_nonempty (N := k) M
    have hmem : z ∈ body M k := subset_convexHull ℝ _ hz
    exact (Subsingleton.elim z 0) ▸ hmem

/-- Equalities in all nontrivial row dimensions extend to all dimensions. -/
theorem forall_body_eq_of_forall_body_eq_of_le
    {n : ℕ} (M N : EquivalentSeminorm (Fin n → ℝ))
    (hBodies : ∀ k : ℕ, n ≤ k → body M k = body N k) :
    ∀ k : ℕ, body M k = body N k := by
  intro k
  by_cases hnk : n ≤ k
  · exact hBodies k hnk
  · have hkn : k < n := Nat.lt_of_not_ge hnk
    rw [body_eq_singleton_of_lt M hkn, body_eq_singleton_of_lt N hkn]

end PluckerBody

namespace PluckerRecovery

/-- The independent finite recovery certificate needs only nontrivial dimensions. -/
theorem nonempty_linearCertificate_of_pluckerBodies_eq_of_le
    {m : ℕ} (M N : EquivalentSeminorm (Fin (m + 1) → ℝ))
    {ε : ℝ} (hε : 0 < ε)
    (hBodies : ∀ k : ℕ, m + 1 ≤ k →
      PluckerBody.body M k = PluckerBody.body N k) :
    Nonempty (LinearCertificate M N ε) := by
  exact nonempty_linearCertificate_of_pluckerBodies_eq M N hε
    (PluckerBody.forall_body_eq_of_forall_body_eq_of_le M N hBodies)

end PluckerRecovery

namespace EquivalentSeminorm

/-- The independent exact recovery theorem needs only `source dimension ≤ target dimension`. -/
theorem nonempty_linearIsometryEquiv_of_pluckerBodies_eq_of_le
    {m : ℕ} (M N : EquivalentSeminorm (Fin (m + 1) → ℝ))
    (hBodies : ∀ k : ℕ, m + 1 ≤ k →
      PluckerBody.body M k = PluckerBody.body N k) :
    Nonempty (LinearIsometryEquiv M N) := by
  exact nonempty_linearIsometryEquiv_of_pluckerBodies_eq M N
    (PluckerBody.forall_body_eq_of_forall_body_eq_of_le M N hBodies)

end EquivalentSeminorm
end MathlibAnnex
