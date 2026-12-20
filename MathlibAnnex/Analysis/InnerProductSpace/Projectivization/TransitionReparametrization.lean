/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionProbability

/-!
# One common reparametrization from a cross equality pattern

The construction uses the given bijections and their actual inverses. No
topological, monotonicity, or numerical preservation assumption is imposed on
the resulting equivalence of the closed unit interval. The elementary abstract
construction is also used by the reduced pair-degeneracy adapter: it needs only
the resulting equality pattern, not a meet homeomorphism.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u v w

section EqualityPattern

variable {X : Type u} {Y : Type v} {T : Type w}

/-- The value obtained by lifting through `p` and applying the specified first
bijection. The equality-pattern lemmas prove independence of that lift. -/
def reparametrizationFunction (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (u : X ≃ Y) (t : T) : T :=
  q (u (Classical.choose (hp t)))

/-- The chosen function agrees with the first given bijection on every lift. -/
theorem reparametrizationFunction_left (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (x : X) :
    reparametrizationFunction p q hp u (p x) = q (u x) := by
  let a := Classical.choose (hp (p x))
  have ha : p a = p x := Classical.choose_spec (hp (p x))
  have haa : q (u a) = q (v a) := (hpattern a a).mp rfl
  have hxa : q (u x) = q (v a) := (hpattern x a).mp ha.symm
  exact haa.trans hxa.symm

/-- The same function agrees with the second given bijection. -/
theorem reparametrizationFunction_right (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (x : X) :
    reparametrizationFunction p q hp u (p x) = q (v x) :=
  (reparametrizationFunction_left p q hp u v hpattern x).trans
    ((hpattern x x).mp rfl)

/-- The reverse implication of the equality pattern gives injectivity. -/
theorem reparametrizationFunction_injective (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) :
    Function.Injective (reparametrizationFunction p q hp u) := by
  intro s t hst
  obtain ⟨x, rfl⟩ := hp s
  obtain ⟨y, rfl⟩ := hp t
  have hx := reparametrizationFunction_left p q hp u v hpattern x
  have hy := reparametrizationFunction_right p q hp u v hpattern y
  exact (hpattern x y).mpr (hx.symm.trans (hst.trans hy))

/-- A target lift under `q` gives an actual preimage through `u.symm`. -/
theorem reparametrizationFunction_surjective (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) :
    Function.Surjective (reparametrizationFunction p q hp u) := by
  intro t
  obtain ⟨y, hy⟩ := hq t
  refine ⟨p (u.symm y), ?_⟩
  rw [reparametrizationFunction_left p q hp u v hpattern, u.apply_symm_apply, hy]

/-- Equality classes of two surjective numerical observables determine a
single actual equivalence of their common value type. -/
def reparametrizationOfEqualityPattern (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) : T ≃ T :=
  Equiv.ofBijective (reparametrizationFunction p q hp u)
    ⟨reparametrizationFunction_injective p q hp u v hpattern,
      reparametrizationFunction_surjective p q hp hq u v hpattern⟩

/-- The forward map is exactly the chosen lifting function. -/
theorem reparametrizationOfEqualityPattern_apply (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (t : T) :
    reparametrizationOfEqualityPattern p q hp hq u v hpattern t =
      q (u (Classical.choose (hp t))) := rfl

theorem reparametrizationOfEqualityPattern_left (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (x : X) :
    reparametrizationOfEqualityPattern p q hp hq u v hpattern (p x) = q (u x) :=
  reparametrizationFunction_left p q hp u v hpattern x

theorem reparametrizationOfEqualityPattern_right (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (x : X) :
    reparametrizationOfEqualityPattern p q hp hq u v hpattern (p x) = q (v x) :=
  reparametrizationFunction_right p q hp u v hpattern x

/-- The inverse formula uses the inverse of the same given first bijection. -/
theorem reparametrizationOfEqualityPattern_symm_left (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (y : Y) :
    (reparametrizationOfEqualityPattern p q hp hq u v hpattern).symm (q y) =
      p (u.symm y) := by
  apply (reparametrizationOfEqualityPattern p q hp hq u v hpattern).injective
  rw [Equiv.apply_symm_apply, reparametrizationOfEqualityPattern_left, u.apply_symm_apply]

/-- The same inverse also controls the second coordinate, without a second
choice of a reparametrization. -/
theorem reparametrizationOfEqualityPattern_symm_right (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (y : Y) :
    (reparametrizationOfEqualityPattern p q hp hq u v hpattern).symm (q y) =
      p (v.symm y) := by
  apply (reparametrizationOfEqualityPattern p q hp hq u v hpattern).injective
  rw [Equiv.apply_symm_apply, reparametrizationOfEqualityPattern_right, v.apply_symm_apply]

/-- The actual inverse has the value obtained using the inverse of the same
first bijection and any chosen lift through `q`. -/
theorem reparametrizationOfEqualityPattern_symm_apply (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (t : T) :
    (reparametrizationOfEqualityPattern p q hp hq u v hpattern).symm t =
      p (u.symm (Classical.choose (hq t))) := by
  calc
    (reparametrizationOfEqualityPattern p q hp hq u v hpattern).symm t =
        (reparametrizationOfEqualityPattern p q hp hq u v hpattern).symm
          (q (Classical.choose (hq t))) :=
      congrArg (reparametrizationOfEqualityPattern p q hp hq u v hpattern).symm
        (Classical.choose_spec (hq t)).symm
    _ = p (u.symm (Classical.choose (hq t))) :=
      reparametrizationOfEqualityPattern_symm_left p q hp hq u v hpattern _

theorem reparametrizationOfEqualityPattern_unique (p : X → T) (q : Y → T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (u v : X ≃ Y)
    (hpattern : ∀ x y, p x = p y ↔ q (u x) = q (v y)) (f : T → T)
    (hf : ∀ x, f (p x) = q (u x)) :
    f = reparametrizationOfEqualityPattern p q hp hq u v hpattern := by
  funext t
  obtain ⟨x, rfl⟩ := hp t
  rw [hf, reparametrizationOfEqualityPattern_left]

end EqualityPattern

section Rays

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A common transition reparametrization. Surjectivity of both transition
observables is proved from the supplied actual orthonormal pairs. -/
theorem exists_common_transitionReparametrization
    (x₀ x₁ : H) (hx₀ : ‖x₀‖ = 1) (hx₁ : ‖x₁‖ = 1)
    (hx : inner ℂ x₀ x₁ = 0)
    (y₀ y₁ : K) (hy₀ : ‖y₀‖ = 1) (hy₁ : ‖y₁‖ = 1)
    (hy : inner ℂ y₀ y₁ = 0)
    (u v : ℙ ℂ H ≃ ℙ ℂ K)
    (hpattern : ∀ p p' q q',
      transitionProbability p p' = transitionProbability q q' ↔
        transitionProbability (u p) (u p') = transitionProbability (v q) (v q')) :
    ∃ f : TransitionValue ≃ TransitionValue,
      (∀ p p', transitionProbabilityValue (u p) (u p') =
        f (transitionProbabilityValue p p')) ∧
      (∀ q q', transitionProbabilityValue (v q) (v q') =
        f (transitionProbabilityValue q q')) ∧
      (∀ r r', transitionProbabilityValue (u.symm r) (u.symm r') =
        f.symm (transitionProbabilityValue r r')) ∧
      (∀ s s', transitionProbabilityValue (v.symm s) (v.symm s') =
        f.symm (transitionProbabilityValue s s')) := by
  let P : (ℙ ℂ H × ℙ ℂ H) → TransitionValue :=
    fun p => transitionProbabilityValue p.1 p.2
  let Q : (ℙ ℂ K × ℙ ℂ K) → TransitionValue :=
    fun q => transitionProbabilityValue q.1 q.2
  have hP : Function.Surjective P :=
    surjective_transitionProbabilityValue x₀ x₁ hx₀ hx₁ hx
  have hQ : Function.Surjective Q :=
    surjective_transitionProbabilityValue y₀ y₁ hy₀ hy₁ hy
  have hcross : ∀ p q, P p = P q ↔ Q ((Equiv.prodCongr u u) p) =
      Q ((Equiv.prodCongr v v) q) := by
    intro p q
    constructor
    · intro hpq
      apply Subtype.ext
      change transitionProbability (u p.1) (u p.2) =
        transitionProbability (v q.1) (v q.2)
      apply (hpattern p.1 p.2 q.1 q.2).mp
      exact congrArg (fun t : TransitionValue => (t : ℝ)) hpq
    · intro hpq
      apply Subtype.ext
      change transitionProbability p.1 p.2 = transitionProbability q.1 q.2
      apply (hpattern p.1 p.2 q.1 q.2).mpr
      exact congrArg (fun t : TransitionValue => (t : ℝ)) hpq
  let f := reparametrizationOfEqualityPattern P Q hP hQ
    (Equiv.prodCongr u u) (Equiv.prodCongr v v) hcross
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro p p'
    exact (reparametrizationOfEqualityPattern_left P Q hP hQ
      (Equiv.prodCongr u u) (Equiv.prodCongr v v) hcross (p, p')).symm
  · intro q q'
    exact (reparametrizationOfEqualityPattern_right P Q hP hQ
      (Equiv.prodCongr u u) (Equiv.prodCongr v v) hcross (q, q')).symm
  · intro r r'
    exact (reparametrizationOfEqualityPattern_symm_left P Q hP hQ
      (Equiv.prodCongr u u) (Equiv.prodCongr v v) hcross (r, r')).symm
  · intro s s'
    exact (reparametrizationOfEqualityPattern_symm_right P Q hP hQ
      (Equiv.prodCongr u u) (Equiv.prodCongr v v) hcross (s, s')).symm

theorem transitionReparametrization_one (u : ℙ ℂ H ≃ ℙ ℂ K)
    (f : TransitionValue ≃ TransitionValue)
    (hf : ∀ p q, transitionProbabilityValue (u p) (u q) =
      f (transitionProbabilityValue p q)) (p : ℙ ℂ H) :
    f ⟨1, by constructor <;> norm_num⟩ = ⟨1, by constructor <;> norm_num⟩ := by
  simpa only [transitionProbabilityValue, transitionProbability_self] using (hf p p).symm

end Rays
end Projectivization
