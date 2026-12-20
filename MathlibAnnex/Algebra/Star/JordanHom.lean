/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.NoncommRing

/-!
# Unital linear Jordan star homomorphisms

The structure records only the algebraic input: linearity, preservation of
the unit and the involution, and the square identity. In particular no
continuity, injectivity, spectral, multiplier, or ideal conclusion is a
field. Polarization and the quadratic Jordan identity are proved below.
-/

set_option autoImplicit false
noncomputable section

universe uR uA uB uC

/-- A unital linear map preserving the involution and squares. -/
structure JordanStarHom (R : Type uR) (A : Type uA) (B : Type uB)
    [CommSemiring R] [Semiring A] [Semiring B] [Star A] [Star B]
    [Algebra R A] [Algebra R B] extends A →ₗ[R] B where
  map_one' : toLinearMap 1 = 1
  map_star' : ∀ x, toLinearMap (star x) = star (toLinearMap x)
  map_mul_self' : ∀ x, toLinearMap (x * x) = toLinearMap x * toLinearMap x

namespace JordanStarHom

section Semiring

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
variable [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Star A] [Star B] [Star C] [Algebra R A] [Algebra R B] [Algebra R C]

instance instFunLike : FunLike (JordanStarHom R A B) A B where
  coe f := f.toLinearMap
  coe_injective := by
    intro f g h
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (JordanStarHom R A B) R A B where
  map_add f := map_add f.toLinearMap
  map_smulₛₗ f := f.toLinearMap.map_smul'

instance instOneHomClass : OneHomClass (JordanStarHom R A B) A B where
  map_one f := f.map_one'

instance instStarHomClass : StarHomClass (JordanStarHom R A B) A B where
  map_star f := f.map_star'

@[ext]
theorem ext {f g : JordanStarHom R A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem toLinearMap_apply (f : JordanStarHom R A B) (x : A) : f.toLinearMap x = f x := rfl

@[simp]
theorem map_mul_self (f : JordanStarHom R A B) (x : A) : f (x * x) = f x * f x :=
  f.map_mul_self' x

@[simp]
theorem map_sq (f : JordanStarHom R A B) (x : A) : f (x ^ 2) = f x ^ 2 := by
  simpa only [pow_two] using f.map_mul_self x

/-- The identity has exactly its usual values. -/
protected def id (R : Type uR) (A : Type uA) [CommSemiring R]
    [Semiring A] [Star A] [Algebra R A] : JordanStarHom R A A where
  toLinearMap := LinearMap.id
  map_one' := rfl
  map_star' := fun _ => rfl
  map_mul_self' := fun _ => rfl

@[simp]
theorem id_apply (x : A) : JordanStarHom.id R A x = x := rfl

/-- Composition of the same underlying maps. -/
def comp (g : JordanStarHom R B C) (f : JordanStarHom R A B) : JordanStarHom R A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_one' := by simp
  map_star' := by intro x; simp [map_star]
  map_mul_self' := by intro x; simp

@[simp]
theorem comp_apply (g : JordanStarHom R B C) (f : JordanStarHom R A B) (x : A) :
    g.comp f x = g (f x) := rfl

/-- A multiplicative star-algebra homomorphism is a Jordan homomorphism;
no injectivity or nonzero-algebra hypothesis is required. -/
def ofStarAlgHom (f : A →⋆ₐ[R] B) : JordanStarHom R A B where
  toLinearMap := f.toAlgHom.toLinearMap
  map_one' := map_one f
  map_star' := map_star f
  map_mul_self' := fun x => map_mul f x x

@[simp]
theorem ofStarAlgHom_apply (f : A →⋆ₐ[R] B) (x : A) : ofStarAlgHom f x = f x := rfl

theorem map_isSelfAdjoint (f : JordanStarHom R A B) {x : A}
    (hx : IsSelfAdjoint x) : IsSelfAdjoint (f x) := by
  change star (f x) = f x
  rw [← map_star, hx.star_eq]

theorem map_isStarProjection (f : JordanStarHom R A B) {p : A}
    (hp : IsStarProjection p) : IsStarProjection (f p) := by
  constructor
  · change f p * f p = f p
    rw [← f.map_mul_self, hp.isIdempotentElem.eq]
  · exact f.map_isSelfAdjoint hp.isSelfAdjoint

@[simp]
theorem map_algebraMap (f : JordanStarHom R A B) (r : R) :
    f (algebraMap R A r) = algebraMap R B r := by
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]

/-- Restriction of scalars retains the same values and Jordan identities. -/
def restrictScalars (S : Type*) [CommSemiring S] [Algebra S R]
    [Algebra S A] [Algebra S B] [IsScalarTower S R A] [IsScalarTower S R B]
    (f : JordanStarHom R A B) : JordanStarHom S A B where
  toLinearMap := f.toLinearMap.restrictScalars S
  map_one' := map_one f
  map_star' := map_star f
  map_mul_self' := f.map_mul_self

@[simp]
theorem restrictScalars_apply (S : Type*) [CommSemiring S] [Algebra S R]
    [Algebra S A] [Algebra S B] [IsScalarTower S R A] [IsScalarTower S R B]
    (f : JordanStarHom R A B) (x : A) : f.restrictScalars S x = f x := rfl

end Semiring

section Polarization

variable {R : Type uR} {A : Type uA} {B : Type uB}
variable [CommSemiring R] [Ring A] [Ring B] [Star A] [Star B]
  [Algebra R A] [Algebra R B]

/-- Polarization of the square identity. No cancellation of the scalar two
is needed for this direction. -/
theorem map_mul_add_mul (f : JordanStarHom R A B) (x y : A) :
    f (x * y + y * x) = f x * f y + f y * f x := by
  have h : f (x * x) + (f (x * y + y * x) + f (y * y)) =
      f (x * x) + (f x * f y + f y * f x + f (y * y)) := by
    calc
      _ = f ((x + y) * (x + y)) := by
        simp only [add_mul, mul_add, map_add]
        abel
      _ = _ := by
        rw [f.map_mul_self, map_add]
        simp only [add_mul, mul_add, f.map_mul_self]
        abel
  exact add_right_cancel (add_left_cancel h)

end Polarization

section Field

variable {R : Type uR} {A : Type uA} {B : Type uB}
variable [Field R] [CharZero R] [Ring A] [Ring B] [Star A] [Star B]
  [Algebra R A] [Algebra R B]

/-- The symmetrized-product formulation supplies exactly the square
identity used by the bundle. -/
def ofLinearMap (f : A →ₗ[R] B) (h1 : f 1 = 1)
    (hstar : ∀ x, f (star x) = star (f x))
    (hJordan : ∀ x y, f (x * y + y * x) = f x * f y + f y * f x) :
    JordanStarHom R A B where
  toLinearMap := f
  map_one' := h1
  map_star' := hstar
  map_mul_self' := by
    intro x
    have h := hJordan x x
    rw [← two_smul R, map_smul, ← two_smul R] at h
    have hi := congrArg (fun z : B => (2 : R)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0), one_smul] using hi

@[simp]
theorem ofLinearMap_apply (f : A →ₗ[R] B) (h1 : f 1 = 1)
    (hstar : ∀ x, f (star x) = star (f x))
    (hJordan : ∀ x y, f (x * y + y * x) = f x * f y + f y * f x)
    (x : A) : ofLinearMap f h1 hstar hJordan x = f x := rfl

/-- The quadratic Jordan identity is a consequence of polarization. -/
theorem map_mul_mul (f : JordanStarHom R A B) (x y : A) :
    f (x * y * x) = f x * f y * f x := by
  have h : (2 : R) • f (x * y * x) = (2 : R) • (f x * f y * f x) := by
    calc
      _ = f ((x * (x * y + y * x) + (x * y + y * x) * x) -
          (x * x * y + y * (x * x))) := by
        rw [show (x * (x * y + y * x) + (x * y + y * x) * x) -
            (x * x * y + y * (x * x)) = (2 : R) • (x * y * x) by
          simp only [two_smul]
          noncomm_ring, map_smul]
      _ = _ := by
        rw [map_sub, f.map_mul_add_mul, f.map_mul_add_mul,
          f.map_mul_add_mul, f.map_mul_self]
        simp only [two_smul]
        noncomm_ring
  have hi := congrArg (fun z : B => (2 : R)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0), one_smul] using hi

/-- All powers are preserved, even when the homomorphism is not injective. -/
@[simp]
theorem map_pow (f : JordanStarHom R A B) (x : A) (n : ℕ) : f (x ^ n) = f x ^ n := by
  induction n with
  | zero => simp only [pow_zero, map_one]
  | succ n hn =>
      have h : (2 : R) • f (x ^ (n + 1)) = (2 : R) • (f x ^ (n + 1)) := by
        calc
          _ = f (x * x ^ n + x ^ n * x) := by
            rw [← pow_succ', ← pow_succ, ← two_smul R, map_smul]
          _ = f x * f x ^ n + f x ^ n * f x := by
            rw [f.map_mul_add_mul, hn]
          _ = _ := by rw [← pow_succ', ← pow_succ, two_smul]
      have hi := congrArg (fun z : B => (2 : R)⁻¹ • z) h
      simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0), one_smul] using hi

end Field

section Inverse

variable {R : Type uR} {A : Type uA} {B : Type uB}
variable [CommSemiring R] [Semiring A] [Semiring B] [Star A] [Star B]
  [Algebra R A] [Algebra R B]

/-- The underlying equivalence of a bijective Jordan homomorphism. -/
def linearEquivOfBijective (f : JordanStarHom R A B) (hf : Function.Bijective f) : A ≃ₗ[R] B :=
  LinearEquiv.ofBijective f.toLinearMap hf

@[simp]
theorem linearEquivOfBijective_apply (f : JordanStarHom R A B)
    (hf : Function.Bijective f) (x : A) : f.linearEquivOfBijective hf x = f x := rfl

/-- The literal inverse is again a Jordan star homomorphism. -/
def inverse (f : JordanStarHom R A B) (hf : Function.Bijective f) : JordanStarHom R B A where
  toLinearMap := (f.linearEquivOfBijective hf).symm.toLinearMap
  map_one' := by
    apply hf.injective
    exact (f.linearEquivOfBijective hf).apply_symm_apply 1 |>.trans (map_one f).symm
  map_star' := by
    intro y
    apply hf.injective
    rw [map_star f]
    simp only [LinearEquiv.coe_coe, ← linearEquivOfBijective_apply f hf, LinearEquiv.apply_symm_apply]
  map_mul_self' := by
    intro y
    apply hf.injective
    rw [f.map_mul_self]
    simp only [LinearEquiv.coe_coe, ← linearEquivOfBijective_apply f hf, LinearEquiv.apply_symm_apply]

@[simp]
theorem apply_inverse (f : JordanStarHom R A B) (hf : Function.Bijective f) (y : B) :
    f (f.inverse hf y) = y := (f.linearEquivOfBijective hf).apply_symm_apply y

@[simp]
theorem inverse_apply (f : JordanStarHom R A B) (hf : Function.Bijective f) (x : A) :
    f.inverse hf (f x) = x := (f.linearEquivOfBijective hf).symm_apply_apply x

theorem inverse_bijective (f : JordanStarHom R A B) (hf : Function.Bijective f) :
    Function.Bijective (f.inverse hf) := (f.linearEquivOfBijective hf).symm.bijective

theorem inverse_range (f : JordanStarHom R A B) (hf : Function.Bijective f) :
    Set.range (f.inverse hf) = Set.univ := Set.range_eq_univ.mpr (f.inverse_bijective hf).surjective

end Inverse

end JordanStarHom
