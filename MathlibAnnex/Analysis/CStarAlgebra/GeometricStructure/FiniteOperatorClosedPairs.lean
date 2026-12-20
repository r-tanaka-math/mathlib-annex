/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteDiagonalNorming
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorParity

/-!
# The exact raw-second-closed pairs in a full operator block

Two orthogonal input rays and two orthogonal output rays are transported from
two standard basis rays by actual ambient unitaries. The diagonal norming
construction exposes their pair. The reverse direction uses infinitude of
every other distinct pair closure, not a first-closure argument.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

variable (n : ℕ) [NeZero n]

theorem mem_normingProfile_realIsometry_rayAction_iff
    (d : LocalOperatorImplementation (Hilbert n) (Hilbert n))
    (a : Algebra n) (p : RayPair n) :
    d.rayAction p ∈ normingProfile n (d.realIsometry a) ↔ p ∈ normingProfile n a := by
  rw [d.rayAction_eq_mk_unit]
  change d.realIsometry a ∈ (coefficientFilter n
    (Projectivization.mk ℂ (d.inputUnit p) _, Projectivization.mk ℂ (d.outputUnit p) _) : Set _) ↔ _
  rw [coefficientFilter_mk_of_norm_eq_one n _ _ (d.norm_inputUnit p) (d.norm_outputUnit p)]
  change ‖inner ℂ (d.outputUnit p) (d.realIsometry a (d.inputUnit p))‖ =
    ‖d.realIsometry a‖ ↔ _
  exact d.coefficient_norming_realIsometry_iff a p.1.unitRepresentative p.2.unitRepresentative

theorem normingProfile_realIsometry
    (d : LocalOperatorImplementation (Hilbert n) (Hilbert n)) (a : Algebra n) :
    normingProfile n (d.realIsometry a) = d.rayAction '' normingProfile n a := by
  ext q
  obtain ⟨p,rfl⟩ := d.rayAction.surjective q
  rw [mem_normingProfile_realIsometry_rayAction_iff]
  simp only [Set.mem_image_equiv, Equiv.symm_apply_apply]

theorem isClosureEquiv_coordinateMeetClosure_rayAction
    (d : LocalOperatorImplementation (Hilbert n) (Hilbert n)) :
    ClosureOperator.IsClosureEquiv (coordinateMeetClosure n) (coordinateMeetClosure n) d.rayAction := by
  apply isClosureEquiv_coordinateMeetClosure_of_profiles
  · intro a
    exact ⟨d.realIsometry a,normingProfile_realIsometry n d a⟩
  · intro b
    exact ⟨d.realIsometry.symm b,by
      simpa only [d.realIsometry.apply_symm_apply] using
        normingProfile_realIsometry n d (d.realIsometry.symm b)⟩

/-- Two orthogonal coefficient coordinates are images of two standard
diagonal coordinates under the same actual unitary pair. -/
theorem exists_unitary_basis_pair_of_orthogonal
    (p q : RayPair n)
    (hfst : inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0)
    (hsnd : inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0) :
    ∃ (i j : Fin n) (d : LocalOperatorImplementation (Hilbert n) (Hilbert n)),
      i ≠ j ∧ d.rayAction (coordinateBasisPair n i) = p ∧
        d.rayAction (coordinateBasisPair n j) = q := by
  have hON : Orthonormal ℂ ![p.1.unitRepresentative,q.1.unitRepresentative] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_self_eq_one_of_norm_eq_one, hfst, inner_eq_zero_symm.mpr hfst,
        p.1.norm_unitRepresentative, q.1.norm_unitRepresentative]
  have hn : 2 ≤ n := by
    simpa [Hilbert] using hON.linearIndependent.fintype_card_le_finrank
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; omega
  let v : Fin 2 → Hilbert n := ![coordinateBasisVector n i,coordinateBasisVector n j]
  let x : Fin 2 → Hilbert n := ![p.1.unitRepresentative,q.1.unitRepresentative]
  let y : Fin 2 → Hilbert n := ![p.2.unitRepresentative,q.2.unitRepresentative]
  have gram (a b : Hilbert n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
      (hab : inner ℂ a b = 0) :
      ∀ r s, inner ℂ (v r) (v s) = inner ℂ (![a,b] r) (![a,b] s) := by
    intro r s
    fin_cases r <;> fin_cases s <;>
      simp [v, coordinateBasisVector, EuclideanSpace.basisFun_inner,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        PiLp.single_apply, hij, Ne.symm hij,
        inner_self_eq_one_of_norm_eq_one, ha, hb, hab, inner_eq_zero_symm.mpr hab]
  obtain ⟨U,hU⟩ := LinearMap.exists_ambient_unitary_of_gram_eq v x
    (gram _ _ p.1.norm_unitRepresentative q.1.norm_unitRepresentative hfst)
  obtain ⟨V,hV⟩ := LinearMap.exists_ambient_unitary_of_gram_eq v y
    (gram _ _ p.2.norm_unitRepresentative q.2.norm_unitRepresentative hsnd)
  let d := LocalOperatorImplementation.linear U V false
  have hmap (k : Fin n) (r : RayPair n)
      (hU : U (coordinateBasisVector n k) = r.1.unitRepresentative)
      (hV : V (coordinateBasisVector n k) = r.2.unitRepresentative) :
      d.rayAction (coordinateBasisPair n k) = r := by
    rw [coordinateBasisPair, coordinateBasisRay, d.rayAction_mk]
    change (Projectivization.mk ℂ (U (coordinateBasisVector n k)) _,
      Projectivization.mk ℂ (V (coordinateBasisVector n k)) _) = r
    simp only [hU, hV, r.1.mk_unitRepresentative, r.2.mk_unitRepresentative]
  exact ⟨i,j,d,hij,hmap i p (hU 0) (hV 0),hmap j q (hU 1) (hV 1)⟩

theorem coordinateMeetClosure_pair_of_orthogonal
    (p q : RayPair n)
    (hfst : inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0)
    (hsnd : inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0) :
    coordinateMeetClosure n {p,q} = {p,q} := by
  obtain ⟨i,j,d,hij,hp,hq⟩ := exists_unitary_basis_pair_of_orthogonal n p q hfst hsnd
  have hclosed := coordinateMeetClosure_coordinateBasisPair_image n ({i,j} : Set (Fin n))
    (by exact ⟨i,by simp⟩)
  simp only [Set.image_pair] at hclosed
  have h := isClosureEquiv_coordinateMeetClosure_rayAction n d
    {coordinateBasisPair n i,coordinateBasisPair n j}
  rw [hclosed, Set.image_pair, hp, hq] at h
  exact h.symm

theorem coordinateMeetClosure_pair_eq_self_iff (p q : RayPair n) (hpq : p ≠ q) :
    coordinateMeetClosure n {p,q} = {p,q} ↔
      inner ℂ p.1.unitRepresentative q.1.unitRepresentative = 0 ∧
      inner ℂ p.2.unitRepresentative q.2.unitRepresentative = 0 := by
  constructor
  · intro hclosed
    exact pairwise_orthogonal_of_finite_coordinateMeetClosed n {p,q}
      ((Set.finite_singleton q).insert p) hclosed (by simp) (by simp) hpq
  · rintro ⟨hfst,hsnd⟩
    exact coordinateMeetClosure_pair_of_orthogonal n p q hfst hsnd

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
