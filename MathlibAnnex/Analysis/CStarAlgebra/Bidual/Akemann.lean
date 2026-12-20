/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.EnvelopingEquivalence
import MathlibAnnex.Analysis.CStarAlgebra.Enveloping.ApproximateUnit
import MathlibAnnex.Analysis.CStarAlgebra.Enveloping.Representation
import MathlibAnnex.Analysis.VonNeumannAlgebra.Projection.Support
import Mathlib.Algebra.Star.StarProjection

/-!
# Akemann open and closed projections on the actual Banach bidual

The carrier is the existing literal `StrongDual ℂ (StrongDual ℂ A)`.
Projection, multiplication, star, the unit, and weak-star topology use the
existing envelope identification and its proved operation formulas.

An open projection is approached by the inclusion net of a nonempty
directed set of actual positive elements of `A`. The index is that set,
with its actual inherited order; neither a sequence nor a countable
approximate identity is substituted. Closed means the actual complement
is open. No hull-preservation or descent property occurs in these definitions.

`IsAkemannOpenNet.{u,v}` separately records the original arbitrary-index
net condition in a specified index universe. The directed-set condition
implies this generic condition at index universe `u`. The downstream
module `Bidual.AkemannNet` normalizes arbitrary index universes to the
actual directed range and proves the equivalences at universe `u`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Filter Set Topology
open scoped ComplexOrder InnerProduct CStarAlgebra
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u v

/- Work with one abstract carrier before specializing to the universal
representation. The source need not have multiplicative or star instances. -/
private theorem isStarProjection_iff_of_injective
    {D : Type u} {R : Type v} [Mul R] [Star R] (e : D → R) (he : Function.Injective e)
    (p s q : D) (hs : e s = star (e p)) (hq : e q = e p * e p) :
    _root_.IsStarProjection (e p) ↔ s = p ∧ q = p := by
  constructor
  · intro hp
    exact ⟨he (hs.trans hp.isSelfAdjoint.star_eq), he (hq.trans hp.isIdempotentElem.eq)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨hq.symm.trans (congrArg e h₂), hs.symm.trans (congrArg e h₁)⟩

section ProjectionTransport

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem isStarProjection_iff_of_equiv (M : VonNeumannAlgebra H)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
    (p : StrongDual ℂ (StrongDual ℂ A))
    (hs : e (bidualStar p) = star (e p)) (hm : e (arensProduct p p) = e p * e p) :
    _root_.IsStarProjection (e p) ↔ bidualStar p = p ∧ arensProduct p p = p :=
  isStarProjection_iff_of_injective (D := StrongDual ℂ (StrongDual ℂ A))
    (R := ↥(M.toStarSubalgebra)) e e.injective p (bidualStar p) (arensProduct p p) hs hm

private theorem isStarProjection_image_zero (M : VonNeumannAlgebra H)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra) :
    _root_.IsStarProjection (e 0) := by
  have h0 : e 0 = (0 : M.toStarSubalgebra) := LinearIsometryEquiv.map_zero e
  rw [h0]
  exact _root_.IsStarProjection.zero _

private theorem isStarProjection_of_image_eq_one (M : VonNeumannAlgebra H)
    (x : M.toStarSubalgebra) (hx : x = 1) : _root_.IsStarProjection x := by
  rw [hx]
  exact _root_.IsStarProjection.one _

private theorem map_sub_of_image_eq_one (M : VonNeumannAlgebra H)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
    (z p : StrongDual ℂ (StrongDual ℂ A)) (hu : e z = 1) :
    e (z - p) = 1 - e p :=
  (LinearIsometryEquiv.map_sub e z p).trans (congrArg (fun x : M.toStarSubalgebra => x - e p) hu)

private theorem isStarProjection_of_image_eq_one_sub (M : VonNeumannAlgebra H)
    (x y : M.toStarSubalgebra) (hy : y = 1 - x) (hx : _root_.IsStarProjection x) :
    _root_.IsStarProjection y := by
  rw [hy]
  exact hx.one_sub

private theorem isStarProjection_of_image_eq_inclusion (M : VonNeumannAlgebra H)
    (j : A →⋆ₙₐ[ℂ] M.toStarSubalgebra) (a : A) (x : M.toStarSubalgebra)
    (hc : x = j a) (ha : _root_.IsStarProjection a) : _root_.IsStarProjection x := by
  rw [hc]
  exact ha.map j

end ProjectionTransport

section SupportTransport

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- Recover an equality in the specified subtype from the two operator equations.
private theorem image_eq_of_extension_symm (M : VonNeumannAlgebra H)
    (pi : NonUnitalCStarRepresentation A H)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
    (hcoe : ∀ F : StrongDual ℂ (StrongDual ℂ A), (e F).val = extension pi F)
    (hinv : ∀ T : M.toStarSubalgebra, extension pi (e.symm T) = T.val)
    (x : M.toStarSubalgebra) (p : StrongDual ℂ (StrongDual ℂ A))
    (hp : p = e.symm x) : e p = x :=
  Subtype.ext ((hcoe p).trans ((congrArg (extension pi) hp).trans (hinv x)))

private theorem isStarProjection_of_image_eq_leftSupport (M : VonNeumannAlgebra H)
    (x p : M.toStarSubalgebra) (hp : p = M.leftSupport x) :
    _root_.IsStarProjection p := by
  rw [hp]
  exact M.isStarProjection_leftSupport x

-- The two product identities use exactly the same preimages.
private theorem arensProduct_of_image_eq_leftSupport (M : VonNeumannAlgebra H)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
    (j : A →⋆ₙₐ[ℂ] M.toStarSubalgebra)
    (hm : ∀ F G : StrongDual ℂ (StrongDual ℂ A), e (arensProduct F G) = e F * e G)
    (a : A) (p x : StrongDual ℂ (StrongDual ℂ A))
    (hp : e p = M.leftSupport (j a)) (hx : e x = j a) :
    arensProduct p x = x ∧ (IsSelfAdjoint a → arensProduct x p = x) := by
  constructor
  · apply e.injective
    rw [hm, hp, hx, M.leftSupport_mul]
  · intro ha
    have hs : IsSelfAdjoint (j a) := ha.map j
    have hr : M.rightSupport (j a) = M.leftSupport (j a) := by
      rw [VonNeumannAlgebra.rightSupport, hs.star_eq]
    apply e.injective
    rw [hm, hp, hx, ← hr, M.mul_rightSupport]

private theorem eq_zero_iff_of_image_eq_leftSupport (M : VonNeumannAlgebra H)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
    (j : A →⋆ₙₐ[ℂ] M.toStarSubalgebra) (hj : Function.Injective j)
    (a : A) (p : StrongDual ℂ (StrongDual ℂ A)) (hp : e p = M.leftSupport (j a)) :
    p = 0 ↔ a = 0 := by
  have h0 : e 0 = (0 : M.toStarSubalgebra) := LinearIsometryEquiv.map_zero e
  have hj0 : j 0 = (0 : M.toStarSubalgebra) := map_zero j
  constructor
  · intro h
    have hs : M.leftSupport (j a) = 0 := hp.symm.trans ((congrArg e h).trans h0)
    exact hj (((M.leftSupport_eq_zero_iff (j a)).mp hs).trans hj0.symm)
  · intro ha
    have ha0 : j a = 0 := (congrArg j ha).trans hj0
    have hs : M.leftSupport (j a) = 0 := (M.leftSupport_eq_zero_iff (j a)).mpr ha0
    exact e.injective (hp.trans (hs.trans h0.symm))

private theorem eq_of_image_eq_leftSupport_of_isStarProjection (M : VonNeumannAlgebra H)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
    (j : A →⋆ₙₐ[ℂ] M.toStarSubalgebra)
    (a : A) (p x : StrongDual ℂ (StrongDual ℂ A))
    (hp : e p = M.leftSupport (j a)) (hx : e x = j a) (ha : _root_.IsStarProjection a) :
    p = x :=
  e.injective (hp.trans ((M.leftSupport_projection (ha.map j)).trans hx.symm))

end SupportTransport

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Projection on the literal bidual, tested in the existing actual envelope. -/
def IsStarProjection (p : StrongDual ℂ (StrongDual ℂ A)) : Prop :=
  _root_.IsStarProjection (bidualEnvelopingEquiv (A := A) p)

/-- The transported projection condition is exactly the existing star and
Arens idempotence equations on the original carrier. -/
theorem isStarProjection_iff (p : StrongDual ℂ (StrongDual ℂ A)) :
    IsStarProjection p ↔ bidualStar p = p ∧ arensProduct p p = p :=
  isStarProjection_iff_of_equiv (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (bidualEnvelopingEquiv (A := A)) p
    (bidualEnvelopingEquiv_bidualStar p) (bidualEnvelopingEquiv_arensProduct p p)

@[simp]
theorem isStarProjection_zero : IsStarProjection (0 : StrongDual ℂ (StrongDual ℂ A)) :=
  isStarProjection_image_zero (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (bidualEnvelopingEquiv (A := A))

@[simp]
theorem isStarProjection_bidualUnit : IsStarProjection (bidualUnit (A := A)) :=
  isStarProjection_of_image_eq_one (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (bidualEnvelopingEquiv (A := A) bidualUnit)
    (bidualEnvelopingEquiv_bidualUnit (A := A))

/-- The complement uses the actual bidual unit, not the extra unitization
character or an arbitrary operator-product identity. -/
def complement (p : StrongDual ℂ (StrongDual ℂ A)) : StrongDual ℂ (StrongDual ℂ A) :=
  bidualUnit - p

@[simp]
theorem bidualEnvelopingEquiv_complement (p : StrongDual ℂ (StrongDual ℂ A)) :
    bidualEnvelopingEquiv (A := A) (complement p) = 1 - bidualEnvelopingEquiv (A := A) p :=
  map_sub_of_image_eq_one (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (bidualEnvelopingEquiv (A := A))
    bidualUnit p (bidualEnvelopingEquiv_bidualUnit (A := A))

@[simp]
theorem complement_complement (p : StrongDual ℂ (StrongDual ℂ A)) :
    complement (complement p) = p := by unfold complement; exact sub_sub_cancel (bidualUnit (A := A)) p

@[simp]
theorem complement_zero : complement (0 : StrongDual ℂ (StrongDual ℂ A)) = bidualUnit :=
  by unfold complement; exact sub_zero (bidualUnit (A := A))

@[simp]
theorem complement_bidualUnit : complement (bidualUnit (A := A)) = 0 := by unfold complement; exact sub_self (bidualUnit (A := A))

theorem IsStarProjection.complement {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsStarProjection p) : IsStarProjection (complement p) :=
  isStarProjection_of_image_eq_one_sub (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A))
    (bidualEnvelopingEquiv (A := A) p)
    (bidualEnvelopingEquiv (A := A) (MathlibAnnex.Analysis.CStarAlgebra.Bidual.complement p))
    (bidualEnvelopingEquiv_complement p) hp

/-- Actual positive directed inclusion nets define Akemann openness. -/
def IsAkemannOpen (p : StrongDual ℂ (StrongDual ℂ A)) : Prop :=
  IsStarProjection p ∧ ∃ s : Set A, s.Nonempty ∧ DirectedOn (· ≤ ·) s ∧
    (∀ a ∈ s, 0 ≤ a) ∧
    Tendsto (fun a : s => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a.val))
      atTop (𝓝 (StrongDual.toWeakDual p))

/-- The original arbitrary-index increasing-positive-net condition, with
the index universe retained explicitly. This does not restrict the net to
be a sequence or to have distinct values. -/
def IsAkemannOpenNet (p : StrongDual ℂ (StrongDual ℂ A)) : Prop :=
  IsStarProjection p ∧ ∃ (ι : Type v) (ord : Preorder ι),
    letI : Preorder ι := ord
    Nonempty ι ∧ IsDirected ι (· ≤ ·) ∧ ∃ a : ι → A,
      Monotone a ∧ (∀ i, 0 ≤ a i) ∧
      Tendsto (fun i => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A (a i)))
        atTop (𝓝 (StrongDual.toWeakDual p))

/-- Closed is openness of the same actual complementary projection. -/
def IsAkemannClosed (p : StrongDual ℂ (StrongDual ℂ A)) : Prop :=
  IsAkemannOpen (complement p)

/-- Generic-net closedness uses the same actual complement. -/
def IsAkemannClosedNet (p : StrongDual ℂ (StrongDual ℂ A)) : Prop :=
  IsAkemannOpenNet.{u, v} (complement p)

/-- The actual directed-set inclusion is a genuine monotone net in the
algebra's universe. Only this direction of normalization is asserted here. -/
theorem IsAkemannOpen.isAkemannOpenNet {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannOpen p) : IsAkemannOpenNet.{u, u} p := by
  obtain ⟨hp, s, hne, hdir, hpos, hlim⟩ := hp
  refine ⟨hp, s, inferInstance, hne.to_subtype, hdir.isDirectedOrder,
    (fun a : s => a.val), ?_, ?_, hlim⟩
  · exact fun _ _ h => h
  · exact fun a => hpos a.val a.property

theorem IsAkemannClosed.isAkemannClosedNet {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannClosed p) : IsAkemannClosedNet.{u, u} p :=
  IsAkemannOpen.isAkemannOpenNet hp

theorem IsAkemannOpenNet.isStarProjection {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannOpenNet.{u, v} p) : IsStarProjection p := hp.1

theorem IsAkemannClosedNet.isStarProjection {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannClosedNet.{u, v} p) : IsStarProjection p := by
  have h := (IsAkemannOpenNet.isStarProjection hp).complement
  simpa only [complement_complement] using h

theorem IsAkemannOpen.isStarProjection {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannOpen p) : IsStarProjection p := hp.1

theorem IsAkemannClosed.isStarProjection {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannClosed p) : IsStarProjection p := by
  have h := (IsAkemannOpen.isStarProjection hp).complement
  simpa only [complement_complement] using h

@[simp]
theorem isAkemannOpen_complement_iff (p : StrongDual ℂ (StrongDual ℂ A)) :
    IsAkemannOpen (complement p) ↔ IsAkemannClosed p := Iff.rfl

@[simp]
theorem isAkemannClosed_complement_iff (p : StrongDual ℂ (StrongDual ℂ A)) :
    IsAkemannClosed (complement p) ↔ IsAkemannOpen p := by
  simp only [IsAkemannClosed, complement_complement]

/-- A supplied actual positive directed net witnesses openness directly. -/
theorem isAkemannOpen_of_directedSet
    (p : StrongDual ℂ (StrongDual ℂ A)) (hp : IsStarProjection p)
    (s : Set A) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (hpos : ∀ a ∈ s, 0 ≤ a)
    (hlim : Tendsto
      (fun a : s => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a.val))
      atTop (𝓝 (StrongDual.toWeakDual p))) : IsAkemannOpen p :=
  ⟨hp, s, hne, hdir, hpos, hlim⟩

/-- Any cofinal monotone reindexing of the displayed inclusion net keeps
the same limit. The new index may live in an independent universe. -/
theorem tendsto_canonical_of_cofinal_reindex
    (p : StrongDual ℂ (StrongDual ℂ A)) (s : Set A)
    (hlim : Tendsto
      (fun a : s => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a.val))
      atTop (𝓝 (StrongDual.toWeakDual p)))
    {ι : Type v} [Preorder ι] (r : ι → s) (hr : Monotone r)
    (hcofinal : Tendsto r atTop atTop) :
    Monotone (fun i : ι => (r i).val) ∧
      Tendsto (fun i : ι => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A (r i).val))
        atTop (𝓝 (StrongDual.toWeakDual p)) :=
  ⟨fun _ _ h => hr h, hlim.comp hcofinal⟩

/-- The canonical image of an original projection is an actual bidual
projection. This uses the same original-algebra inclusion. -/
theorem isStarProjection_canonical {a : A} (ha : _root_.IsStarProjection a) :
    IsStarProjection (NormedSpace.inclusionInDoubleDual ℂ A a) :=
  isStarProjection_of_image_eq_inclusion (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (envelopingInclusion (A := A)) a
    (bidualEnvelopingEquiv (A := A) (NormedSpace.inclusionInDoubleDual ℂ A a))
    (bidualEnvelopingEquiv_canonical a) ha

/-- A projection already belonging to the original algebra is approached
by its constant positive singleton net. -/
theorem isAkemannOpen_canonical {a : A} (ha : _root_.IsStarProjection a) :
    IsAkemannOpen (NormedSpace.inclusionInDoubleDual ℂ A a) := by
  refine isAkemannOpen_of_directedSet _ (isStarProjection_canonical ha)
    {a} (Set.singleton_nonempty a) ?_ ?_ ?_
  · intro x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst x
    subst y
    exact ⟨a, Set.mem_singleton a, le_rfl, le_rfl⟩
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
      ⟨a, by rw [ha.isSelfAdjoint.star_eq, ha.isIdempotentElem.eq]⟩
  · have hf : (fun x : ({a} : Set A) =>
        StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A x.val)) =
        fun _ => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a) := by
      funext x
      rw [Set.mem_singleton_iff.mp x.property]
    rw [hf]
    exact tendsto_const_nhds

@[simp]
theorem isAkemannOpen_zero : IsAkemannOpen (0 : StrongDual ℂ (StrongDual ℂ A)) := by
  simpa only [map_zero] using isAkemannOpen_canonical (_root_.IsStarProjection.zero A)

/-- The actual envelope left support of an original element, pulled back
by the same actual inverse into the original Banach bidual. -/
def canonicalLeftSupport (a : A) : StrongDual ℂ (StrongDual ℂ A) :=
  (bidualEnvelopingEquiv (A := A)).symm
    ((envelopingVonNeumannAlgebra (A := A)).leftSupport (envelopingInclusion (A := A) a))

@[simp]
theorem bidualEnvelopingEquiv_canonicalLeftSupport (a : A) :
    bidualEnvelopingEquiv (A := A) (canonicalLeftSupport a) =
      (envelopingVonNeumannAlgebra (A := A)).leftSupport (envelopingInclusion (A := A) a) :=
  image_eq_of_extension_symm (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (universalRepresentation (A := A))
    (bidualEnvelopingEquiv (A := A)) (bidualEnvelopingEquiv_apply_coe (A := A))
    (extension_bidualEnvelopingEquiv_symm (A := A))
    ((envelopingVonNeumannAlgebra (A := A)).leftSupport (envelopingInclusion (A := A) a))
    (canonicalLeftSupport a) rfl

theorem isStarProjection_canonicalLeftSupport (a : A) :
    IsStarProjection (canonicalLeftSupport a) :=
  isStarProjection_of_image_eq_leftSupport (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (envelopingInclusion (A := A) a)
    (bidualEnvelopingEquiv (A := A) (canonicalLeftSupport a))
    (bidualEnvelopingEquiv_canonicalLeftSupport a)

private theorem canonicalLeftSupport_products (a : A) :
    arensProduct (canonicalLeftSupport a) (NormedSpace.inclusionInDoubleDual ℂ A a) =
      NormedSpace.inclusionInDoubleDual ℂ A a ∧
    (IsSelfAdjoint a →
      arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a) (canonicalLeftSupport a) =
        NormedSpace.inclusionInDoubleDual ℂ A a) :=
  arensProduct_of_image_eq_leftSupport (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (bidualEnvelopingEquiv (A := A))
    (envelopingInclusion (A := A)) (bidualEnvelopingEquiv_arensProduct (A := A))
    a (canonicalLeftSupport a) (NormedSpace.inclusionInDoubleDual ℂ A a)
    (bidualEnvelopingEquiv_canonicalLeftSupport a) (bidualEnvelopingEquiv_canonical a)

/-- The actual support is a left identity for the same original element. -/
theorem arensProduct_canonicalLeftSupport_canonical (a : A) :
    arensProduct (canonicalLeftSupport a) (NormedSpace.inclusionInDoubleDual ℂ A a) =
      NormedSpace.inclusionInDoubleDual ℂ A a :=
  (canonicalLeftSupport_products a).1

/-- For a self-adjoint original element, the same support is also a right
identity. This applies in particular to every original positive element. -/
theorem arensProduct_canonical_canonicalLeftSupport {a : A} (ha : IsSelfAdjoint a) :
    arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a) (canonicalLeftSupport a) =
      NormedSpace.inclusionInDoubleDual ℂ A a :=
  (canonicalLeftSupport_products a).2 ha

@[simp]
theorem canonicalLeftSupport_eq_zero_iff (a : A) : canonicalLeftSupport a = 0 ↔ a = 0 :=
  eq_zero_iff_of_image_eq_leftSupport (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (bidualEnvelopingEquiv (A := A))
    (envelopingInclusion (A := A)) (envelopingInclusion_injective (A := A))
    a (canonicalLeftSupport a) (bidualEnvelopingEquiv_canonicalLeftSupport a)

@[simp]
theorem canonicalLeftSupport_zero : canonicalLeftSupport (0 : A) = 0 :=
  (canonicalLeftSupport_eq_zero_iff (0 : A)).mpr rfl

/-- On original projections, the constructed support is exactly the same
canonical image and its constant net proves openness. -/
theorem canonicalLeftSupport_of_isStarProjection {a : A} (ha : _root_.IsStarProjection a) :
    canonicalLeftSupport a = NormedSpace.inclusionInDoubleDual ℂ A a :=
  eq_of_image_eq_leftSupport_of_isStarProjection (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (bidualEnvelopingEquiv (A := A))
    (envelopingInclusion (A := A)) a (canonicalLeftSupport a)
    (NormedSpace.inclusionInDoubleDual ℂ A a)
    (bidualEnvelopingEquiv_canonicalLeftSupport a) (bidualEnvelopingEquiv_canonical a) ha

theorem isAkemannOpen_canonicalLeftSupport_of_isStarProjection
    {a : A} (ha : _root_.IsStarProjection a) : IsAkemannOpen (canonicalLeftSupport a) := by
  rw [canonicalLeftSupport_of_isStarProjection ha]
  exact isAkemannOpen_canonical ha

/- Keep the operator and the weak-operator subtypes distinct. In particular,
an operator limit in the weak operator topology does not give a norm limit. -/
private theorem tendsto_weakStar_of_approximateUnit_representation
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate)
    (e : StrongDual ℂ (StrongDual ℂ A) ≃ₗᵢ[ℂ] M.toStarSubalgebra)
    (w : WeakDual ℂ (StrongDual ℂ A) ≃ₜ {T : H →WOT[ℂ] H // T.toCLM ∈ M})
    (hcoe : ∀ F : StrongDual ℂ (StrongDual ℂ A), (e F).val = extension pi F)
    (hw : ∀ F : WeakDual ℂ (StrongDual ℂ A),
      (w F).val.toCLM = (e (WeakDual.toStrongDual F)).val)
    (hwi : ∀ T : {T : H →WOT[ℂ] H // T.toCLM ∈ M},
      WeakDual.toStrongDual (w.symm T) = e.symm ⟨T.val.toCLM, T.property⟩)
    (z : StrongDual ℂ (StrongDual ℂ A)) (hu : e z = 1) :
    Tendsto (fun a : A => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a))
      (CStarAlgebra.approximateUnit A) (𝓝 (StrongDual.toWeakDual z)) := by
  let c : A → WeakDual ℂ (StrongDual ℂ A) := fun a =>
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a)
  let Z : {T : H →WOT[ℂ] H // T.toCLM ∈ M} :=
    ⟨ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H), (1 : M.toStarSubalgebra).property⟩
  have hc (a : A) : (w (c a)).val = ContinuousLinearMapWOT.ofCLM (pi a) := by
    have h : (w (c a)).val.toCLM = pi a :=
      (hw (c a)).trans
        ((hcoe (NormedSpace.inclusionInDoubleDual ℂ A a)).trans (extension_canonical pi a))
    exact (ContinuousLinearMapWOT.ofCLM_toCLM (w (c a)).val).symm.trans
      (congrArg ContinuousLinearMapWOT.ofCLM h)
  have hZ : w.symm Z = StrongDual.toWeakDual z := by
    apply WeakDual.toStrongDual.injective
    exact (hwi Z).trans ((congrArg e.symm hu.symm).trans (e.symm_apply_apply z))
  have ht : Tendsto (fun a => w (c a)) (CStarAlgebra.approximateUnit A) (𝓝 Z) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun a => (w (c a)).val) (CStarAlgebra.approximateUnit A)
      (𝓝 (ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H)))
    simp only [hc]
    exact (NonUnitalCStarRepresentation.stronglyConverges_approximateUnit pi hnd).tendsto_wot
  rw [← hZ]
  apply (w.symm.continuous.continuousAt.tendsto.comp ht).congr'
  exact Eventually.of_forall fun a => w.symm_apply_apply (c a)

/-- The actual canonical approximate-unit filter tends weak-star to the
actual bidual unit. The inverse of the all-state weak-star/WOT
homeomorphism identifies the strong operator limit with that unit. -/
theorem tendsto_weakStar_canonical_approximateUnit :
    Tendsto (fun a : A => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a))
      (CStarAlgebra.approximateUnit A) (𝓝 (StrongDual.toWeakDual (bidualUnit (A := A)))) :=
  tendsto_weakStar_of_approximateUnit_representation (A := A) (H := UniversalHilbertSpace A)
    (envelopingVonNeumannAlgebra (A := A)) (universalRepresentation (A := A))
    (isNondegenerate_universalRepresentation (A := A))
    (bidualEnvelopingEquiv (A := A)) (bidualEnvelopingWeakStarEquiv (A := A))
    (bidualEnvelopingEquiv_apply_coe (A := A))
    (bidualEnvelopingWeakStarEquiv_apply (A := A))
    (bidualEnvelopingWeakStarEquiv_symm_apply (A := A))
    (bidualUnit (A := A)) (bidualEnvelopingEquiv_bidualUnit (A := A))

/-- The directed set of all original positive strict contractions supplies
a genuine increasing net, including in the zero algebra. -/
theorem isAkemannOpen_bidualUnit : IsAkemannOpen (bidualUnit (A := A)) := by
  let s : Set A := {a | 0 ≤ a ∧ ‖a‖ < 1}
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  have hdir : DirectedOn (· ≤ ·) s := by
    have hs : s = {x : A | 0 ≤ x} ∩ Metric.ball 0 1 := by
      ext a
      simp only [s, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    rw [hs]
    exact CStarAlgebra.directedOn_nonneg_ball
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  have happrox : Tendsto (fun a : s => a.val) atTop (CStarAlgebra.approximateUnit A) := by
    apply (CStarAlgebra.hasBasis_approximateUnit A).tendsto_right_iff.mpr
    intro a ha
    filter_upwards [eventually_ge_atTop (⟨a, ha⟩ : s)] with b hb
    exact ⟨hb, by simpa only [Metric.mem_closedBall, dist_zero_right] using b.property.2.le⟩
  exact isAkemannOpen_of_directedSet _ isStarProjection_bidualUnit s hne hdir
    (fun a ha => ha.1) (tendsto_weakStar_canonical_approximateUnit.comp happrox)

@[simp]
theorem isAkemannClosed_zero : IsAkemannClosed (0 : StrongDual ℂ (StrongDual ℂ A)) := by
  simpa only [IsAkemannClosed, complement_zero] using (isAkemannOpen_bidualUnit (A := A))

@[simp]
theorem isAkemannClosed_bidualUnit : IsAkemannClosed (bidualUnit (A := A)) := by
  simpa only [IsAkemannClosed, complement_bidualUnit] using (isAkemannOpen_zero (A := A))

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
