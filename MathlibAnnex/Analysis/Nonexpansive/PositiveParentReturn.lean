/-
MathlibAnnex. Apache-2.0, see LICENSE.
A full-support refinement of the strict finite return in
openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a,
lean/OAI/Analysis/Nonexpansive/AdaptiveParentReturn.lean.
The refinement retains every candidate of the finite history in §5.2
of the Exact Mathematics FPP expository note, v1.
-/
import MathlibAnnex.Analysis.Nonexpansive.AdaptiveParentReturn

noncomputable section
open scoped Topology BigOperators
namespace MathlibAnnex.Nonexpansive

universe u v w
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A strict approximation by a finite barycenter on a nonempty list survives
mixing its weights with a sufficiently small amount of uniform mass. -/
theorem exists_pos_weights_of_norm_sum_sub_lt {n : ℕ} (hn : 0 < n)
    (y : Fin n → X) (x : X) (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hs : ∑ i, β i = 1) {τ : ℝ} (h : ‖(∑ i, β i • y i) - x‖ < τ) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ (∑ i, a i = 1) ∧
      ‖(∑ i, a i • y i) - x‖ < τ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let a (t : ℝ) (i : Fin n) := (1 - t) * β i + t / (n : ℝ)
  let g (t : ℝ) := ‖(∑ i, a t i • y i) - x‖
  have hg : Continuous g := by
    unfold g a
    fun_prop
  have h0 : g 0 < τ := by simpa [g, a] using h
  have hopen : {t : ℝ | g t < τ} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt hg continuous_const).mem_nhds h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hopen
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp ht'
  refine ⟨a t, ?_, ?_, ?_⟩
  · intro i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1.le) (hβ i))
      (div_pos ht hn')
  · simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ
    exact hball hmem

namespace AdaptiveParentReturn
variable {K : Set X} {M : Type v} {S : Type w} {eval : M → K}
  {family : ℕ → Set M} {x : K} {threshold : ℕ → S → ℕ}
  {transition : ℕ → S → M → S → Prop} {initial : S} {τ : ℝ}
  (r : AdaptiveParentReturn eval family x threshold transition initial τ)

/-- Coefficients are chosen after the states and their candidate maps. -/
theorem exists_pos_weights :
    ∃ a : Fin r.candidateCount → ℝ, (∀ i, 0 < a i) ∧ (∑ i, a i = 1) ∧
      ‖(∑ i, a i • (eval (r.selected i) : X)) - (x : X)‖ < τ :=
  exists_pos_weights_of_norm_sum_sub_lt r.candidateCount_pos
    (fun i => (eval (r.selected i) : X)) x r.β r.β_nonneg r.β_sum r.near

/-- Keep the same candidate sequence and states with the identity retention map. -/
def withFullSupport : AdaptiveParentReturn eval family x threshold transition initial τ :=
  let a := Classical.choose r.exists_pos_weights
  let h := Classical.choose_spec r.exists_pos_weights
  { candidateCount := r.candidateCount
    candidateCount_pos := r.candidateCount_pos
    state := r.state
    selected := r.selected
    β := a
    start := r.start
    legal := r.legal
    β_nonneg := fun i => (h.1 i).le
    β_sum := h.2.1
    near := h.2.2
    q := r.candidateCount
    q_pos := r.candidateCount_pos
    retain := (OrderIso.refl _).toOrderEmbedding
    retained_pos := h.1
    retained_sum := h.2.1
    retained_average := rfl
    retain_range := fun i => ⟨fun _ => h.1 i, fun _ => ⟨i, rfl⟩⟩ }

theorem withFullSupport_retain_surjective :
    Function.Surjective r.withFullSupport.retain :=
  fun i => ⟨i, rfl⟩

theorem withFullSupport_pos (i : Fin r.withFullSupport.candidateCount) :
    0 < r.withFullSupport.β i :=
  (r.withFullSupport.retain_range i).mp (r.withFullSupport_retain_surjective i)

theorem withFullSupport_selected (i : Fin r.candidateCount) :
    r.withFullSupport.selected i = r.selected i := rfl

theorem withFullSupport_state (i : Fin (r.candidateCount + 1)) :
    r.withFullSupport.state i = r.state i := rfl

end AdaptiveParentReturn
end MathlibAnnex.Nonexpansive
end
