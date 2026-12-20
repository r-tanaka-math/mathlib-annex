/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.Akemann
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicBidual
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.VectorKernel

/-!
# Actual q-closed coefficient projections and their annihilator left ideals

The directed-set-net q-closed family is the actual image of the corresponding
closed projections in the original Banach bidual under the previously
constructed atomic restriction. A separate arbitrary-index-net predicate
records the original condition with an explicit index universe. The proved
one-way comparison is not promoted to a full classification or equivalence.
No hull transport, Jordan invariance, or Ding--Ng conclusion is built into it.

For any operator family `q`, the associated closed left ideal has actual
carrier `{a | coefficientProductEmbedding a * q = 0}`. Multiplication by
`q` stays on the right. Arbitrary intersections of actual vector kernels
prove closedness and left stability, without an ideal/support classification
assumption.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section

open Set
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual bidual unit has the actual identity in every selected class. -/
theorem coefficientProductBidualExtension_bidualUnit :
    (coefficientProductBidualExtension (A := A)) (bidualUnit (A := A)) =
      OperatorBoundedProduct.identity
        (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) := by
  apply lp.ext
  funext q
  exact extension_bidualUnit_of_isNondegenerate (coefficientComponentRepresentation q)
    (isNondegenerate_of_isIrreducible _ (isIrreducible_coefficientComponentRepresentation q))

/-- The actual restriction preserves projection, using its proved star and
Arens-product formulas on the original bidual. -/
theorem coefficientProductBidualExtension_isStarProjection
    {p : StrongDual ℂ (StrongDual ℂ A)} (hp : Bidual.IsStarProjection p) :
    IsStarProjection ((coefficientProductBidualExtension (A := A)) p) := by
  obtain ⟨hs, hi⟩ := (Bidual.isStarProjection_iff p).1 hp
  constructor
  · change (coefficientProductBidualExtension (A := A)) p * (coefficientProductBidualExtension (A := A)) p =
      (coefficientProductBidualExtension (A := A)) p
    rw [← coefficientProductBidualExtension_arensProduct, hi]
  · change star ((coefficientProductBidualExtension (A := A)) p) = (coefficientProductBidualExtension (A := A)) p
    rw [← coefficientProductBidualExtension_bidualStar, hs]

/-- Q-closed means the actual atomic image of an actual Akemann closed
projection, with an explicit source witness. -/
def IsQClosedProjection (q : CoefficientOperatorProduct A) : Prop :=
  ∃ p : StrongDual ℂ (StrongDual ℂ A),
    Bidual.IsAkemannClosed p ∧ (coefficientProductBidualExtension (A := A)) p = q

/-- The arbitrary-index-net q-closed condition on the same actual image
map, retaining its index universe rather than identifying net presentations. -/
def IsQClosedProjectionNet (q : CoefficientOperatorProduct A) : Prop :=
  ∃ p : StrongDual ℂ (StrongDual ℂ A),
    Bidual.IsAkemannClosedNet.{u, v} p ∧ (coefficientProductBidualExtension (A := A)) p = q

/-- Every directed-set-net witness is an actual arbitrary-index-net witness.
The reverse normalization is a separate unfinished theorem. -/
theorem IsQClosedProjection.isQClosedProjectionNet {q : CoefficientOperatorProduct A}
    (hq : IsQClosedProjection q) : IsQClosedProjectionNet.{u, u} q := by
  obtain ⟨p, hp, hq⟩ := hq
  exact ⟨p, hp.isAkemannClosedNet, hq⟩

/-- The directed-set-net presentation of the intended q-closed family.
Its equivalence to the original generic-net presentation is not assumed. -/
def qClosedProjections (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] : Set (CoefficientOperatorProduct A) :=
  {q | IsQClosedProjection q}

@[simp]
theorem mem_qClosedProjections (q : CoefficientOperatorProduct A) :
    q ∈ qClosedProjections A ↔ IsQClosedProjection q := Iff.rfl

/-- The set equality retains the literal bidual witness and the actual
atomic restriction; no merely existential isomorphic model is substituted. -/
theorem qClosedProjections_eq_image :
    qClosedProjections A = (coefficientProductBidualExtension (A := A)) ''
      {p : StrongDual ℂ (StrongDual ℂ A) | Bidual.IsAkemannClosed p} := rfl

theorem IsQClosedProjection.isStarProjection {q : CoefficientOperatorProduct A}
    (hq : IsQClosedProjection q) : IsStarProjection q := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact coefficientProductBidualExtension_isStarProjection hp.isStarProjection

theorem IsQClosedProjectionNet.isStarProjection {q : CoefficientOperatorProduct A}
    (hq : IsQClosedProjectionNet.{u, v} q) : IsStarProjection q := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact coefficientProductBidualExtension_isStarProjection hp.isStarProjection

@[simp]
theorem isQClosedProjection_zero : IsQClosedProjection (0 : CoefficientOperatorProduct A) :=
  ⟨0, Bidual.isAkemannClosed_zero, map_zero (coefficientProductBidualExtension (A := A))⟩

@[simp]
theorem isQClosedProjection_identity :
    IsQClosedProjection (OperatorBoundedProduct.identity
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) :=
  ⟨bidualUnit, Bidual.isAkemannClosed_bidualUnit, coefficientProductBidualExtension_bidualUnit⟩

/-- Atomic restriction takes an open projection's actual complement to
the actual complementary operator family, which is q-closed. -/
theorem isQClosedProjection_identity_sub_of_isAkemannOpen
    {p : StrongDual ℂ (StrongDual ℂ A)} (hp : Bidual.IsAkemannOpen p) :
    IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) -
          (coefficientProductBidualExtension (A := A)) p) := by
  refine ⟨Bidual.complement p, (Bidual.isAkemannClosed_complement_iff p).2 hp, ?_⟩
  exact (map_sub (coefficientProductBidualExtension (A := A)) (bidualUnit (A := A)) p).trans
    (congrArg (fun x => x - coefficientProductBidualExtension (A := A) p)
      (coefficientProductBidualExtension_bidualUnit (A := A)))

/-- The actual closed left ideal killed by right multiplication by a
displayed operator family. The two infima are the existing complete lattice
infima of actual closed left ideals. -/
def coefficientProjectionLeftIdeal (q : CoefficientOperatorProduct A) : ClosedLeftIdeal A :=
  ⨅ i : CoefficientComponentIndex A, ⨅ xi : CoefficientComponentHilbert i,
    vectorKernel (coefficientComponentRepresentation i) (q i xi)

/-- Carrier computation retains every coordinate and every vector. -/
theorem mem_coefficientProjectionLeftIdeal_iff_forall
    (q : CoefficientOperatorProduct A) (a : A) :
    a ∈ coefficientProjectionLeftIdeal q ↔
      ∀ i : CoefficientComponentIndex A, ∀ xi : CoefficientComponentHilbert i,
        coefficientComponentRepresentation i a (q i xi) = 0 := by
  change a ∈ ((⨅ i : CoefficientComponentIndex A, ⨅ xi : CoefficientComponentHilbert i,
    vectorKernel (coefficientComponentRepresentation i) (q i xi) : ClosedLeftIdeal A) : Set A) ↔ _
  rw [ClosedLeftIdeal.coe_iInf_lattice]
  simp only [Set.mem_iInter]
  apply forall_congr'
  intro i
  change a ∈ ((⨅ xi : CoefficientComponentHilbert i,
    vectorKernel (coefficientComponentRepresentation i) (q i xi) : ClosedLeftIdeal A) : Set A) ↔ _
  rw [ClosedLeftIdeal.coe_iInf_lattice]
  simp only [Set.mem_iInter]
  apply forall_congr'
  intro xi
  exact mem_vectorKernel (coefficientComponentRepresentation i) (q i xi) a

/-- The closed left ideal has precisely the manuscript's right-annihilator
carrier. The equation is in the actual bounded operator product. -/
theorem mem_coefficientProjectionLeftIdeal
    (q : CoefficientOperatorProduct A) (a : A) :
    a ∈ coefficientProjectionLeftIdeal q ↔ (coefficientProductEmbedding (A := A)) a * q = 0 := by
  rw [mem_coefficientProjectionLeftIdeal_iff_forall]
  constructor
  · intro ha
    apply lp.ext
    funext i
    apply ContinuousLinearMap.ext
    intro xi
    exact ha i xi
  · intro ha i xi
    exact congrArg (fun X : CoefficientOperatorProduct A => X i xi) ha

theorem coe_coefficientProjectionLeftIdeal (q : CoefficientOperatorProduct A) :
    (coefficientProjectionLeftIdeal q : Set A) = {a | (coefficientProductEmbedding (A := A)) a * q = 0} := by
  ext a
  exact mem_coefficientProjectionLeftIdeal q a

/-- Norm closedness belongs to the constructed actual carrier. -/
theorem isClosed_coefficientProjectionLeftIdeal (q : CoefficientOperatorProduct A) :
    IsClosed {a : A | (coefficientProductEmbedding (A := A)) a * q = 0} := by
  rw [← coe_coefficientProjectionLeftIdeal]
  exact (coefficientProjectionLeftIdeal q).isClosed

/-- Left multiplication stays on the left of the original element. -/
theorem mul_mem_coefficientProjectionLeftIdeal (q : CoefficientOperatorProduct A)
    (a : A) {b : A} (hb : b ∈ coefficientProjectionLeftIdeal q) :
    a * b ∈ coefficientProjectionLeftIdeal q :=
  (coefficientProjectionLeftIdeal q).mul_mem_left a hb

@[simp]
theorem coefficientProjectionLeftIdeal_zero :
    coefficientProjectionLeftIdeal (0 : CoefficientOperatorProduct A) = ⊤ := by
  apply ClosedLeftIdeal.ext
  intro a
  simp only [mem_coefficientProjectionLeftIdeal, mul_zero, ClosedLeftIdeal.mem_top]

@[simp]
theorem coefficientProjectionLeftIdeal_identity :
    coefficientProjectionLeftIdeal (OperatorBoundedProduct.identity
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) = ⊥ := by
  apply ClosedLeftIdeal.ext
  intro a
  rw [mem_coefficientProjectionLeftIdeal, OperatorBoundedProduct.mul_identity,
    ClosedLeftIdeal.mem_bot]
  constructor
  · intro ha
    apply coefficientProductEmbedding_injective (A := A)
    rw [map_zero]
    exact ha
  · rintro rfl
    exact map_zero (coefficientProductEmbedding (A := A))

/-- The same carrier is the intersection with the right complementary
operator ideal, expressed by its actual multiplication equation. -/
theorem mem_coefficientProjectionLeftIdeal_iff_mul_complement
    (q : CoefficientOperatorProduct A) (a : A) :
    a ∈ coefficientProjectionLeftIdeal q ↔
      (coefficientProductEmbedding (A := A)) a = (coefficientProductEmbedding (A := A)) a *
        (OperatorBoundedProduct.identity
          (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) - q) := by
  rw [mem_coefficientProjectionLeftIdeal, mul_sub, OperatorBoundedProduct.mul_identity]
  have cancel {X : Type _} [AddCommGroup X] (x y : X) : y = 0 ↔ x = x - y := by
    constructor
    · intro h
      rw [h, sub_zero]
    · intro h
      have hz := sub_eq_zero.mpr h
      rwa [sub_sub_cancel] at hz
  exact cancel (coefficientProductEmbedding (A := A) a)
    (coefficientProductEmbedding (A := A) a * q)

/-- A larger right projection gives a smaller actual annihilator left ideal;
the displayed absorption equation is sufficient even for arbitrary families. -/
theorem coefficientProjectionLeftIdeal_le_of_mul_eq
    {p q : CoefficientOperatorProduct A} (hpq : q * p = p) :
    coefficientProjectionLeftIdeal q ≤ coefficientProjectionLeftIdeal p := by
  intro a ha
  change a ∈ coefficientProjectionLeftIdeal q at ha
  change a ∈ coefficientProjectionLeftIdeal p
  rw [mem_coefficientProjectionLeftIdeal] at ha ⊢
  calc
    (coefficientProductEmbedding (A := A)) a * p = (coefficientProductEmbedding (A := A)) a * (q * p) := by rw [hpq]
    _ = ((coefficientProductEmbedding (A := A)) a * q) * p := (mul_assoc _ _ _).symm
    _ = 0 := by rw [ha, zero_mul]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
