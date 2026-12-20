/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.SubalgebraSupport

/-!
# The actual support of every positive original element is open

The closed sandwich algebra is an actual hereditary subalgebra of the
original nonunital algebra. Its represented support equals the existing
support of the generator. The latter therefore has an actual increasing
positive approximate-unit net from the original algebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
open scoped CStarAlgebra
noncomputable section

open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every element of the actual hereditary sandwich algebra has its
represented range contained in the support of the original generator. -/
theorem leftSupport_envelopingInclusion_mul_of_mem_hereditarySubalgebra
    (a : A) {b : A} (hb : b ∈ hereditarySubalgebra a) :
    (envelopingVonNeumannAlgebra (A := A)).leftSupport (envelopingInclusion (A := A) a) *
      envelopingInclusion (A := A) b = envelopingInclusion (A := A) b := by
  have bridge (B : Type u) [CStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B)
      (p : B) (hp : p * f a = f a) : p * f b = f b := by
    refine closure_minimal (s := Set.range (fun x : A => a * x * star a))
      (t := {b : A | p * f b = f b}) ?_ ?_ hb
    · rintro _ ⟨x, rfl⟩
      change p * f (a * x * star a) = f (a * x * star a)
      simp only [map_mul, ← mul_assoc, hp]
    · exact isClosed_eq (continuous_const.mul (map_continuous f)) (map_continuous f)
  exact bridge (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra
    (envelopingInclusion (A := A))
    ((envelopingVonNeumannAlgebra (A := A)).leftSupport (envelopingInclusion (A := A) a))
    ((envelopingVonNeumannAlgebra (A := A)).leftSupport_mul (envelopingInclusion (A := A) a))

/-- For positive generators the full hereditary support is the same actual
left support, not only a projection with the same atomic coordinates. -/
theorem subalgebraEnvelopingSupport_hereditarySubalgebra
    {a : A} (ha : 0 ≤ a) :
    subalgebraEnvelopingSupport (hereditarySubalgebra a) =
      (envelopingVonNeumannAlgebra (A := A)).leftSupport (envelopingInclusion (A := A) a) := by
  apply le_antisymm
  · apply (envelopingVonNeumannAlgebra (A := A)).iSupProjection_le
      (fun b : hereditarySubalgebra a => (envelopingVonNeumannAlgebra (A := A)).leftSupport
        (envelopingInclusion (A := A) b.val))
      (fun _ => (envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport _)
      ((envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport _)
    intro b
    apply ((envelopingVonNeumannAlgebra (A := A)).leftSupport_le_iff _
      ((envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport _)).mpr
    exact leftSupport_envelopingInclusion_mul_of_mem_hereditarySubalgebra a b.property
  · exact (envelopingVonNeumannAlgebra (A := A)).le_iSupProjection
      (fun b : hereditarySubalgebra a => (envelopingVonNeumannAlgebra (A := A)).leftSupport
        (envelopingInclusion (A := A) b.val))
      (fun _ => (envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport _)
      (⟨a, self_mem_hereditarySubalgebra ha⟩ : hereditarySubalgebra a)

/-- Equality is on the original literal bidual carrier. -/
theorem subalgebraSupport_hereditarySubalgebra {a : A} (ha : 0 ≤ a) :
    subalgebraSupport (hereditarySubalgebra a) = canonicalLeftSupport a := by
  apply (bidualEnvelopingEquiv (A := A)).injective
  exact (bidualEnvelopingEquiv_subalgebraSupport (hereditarySubalgebra a)).trans
    ((subalgebraEnvelopingSupport_hereditarySubalgebra ha).trans
      (bidualEnvelopingEquiv_canonicalLeftSupport a).symm)

/-- Every positive original element has an actual Akemann open support.
The zero element and the zero algebra are included. -/
theorem isAkemannOpen_canonicalLeftSupport {a : A} (ha : 0 ≤ a) :
    IsAkemannOpen (canonicalLeftSupport a) := by
  rw [← subalgebraSupport_hereditarySubalgebra ha]
  exact isAkemannOpen_subalgebraSupport _ (isClosed_hereditarySubalgebra a)

/-- The same support also satisfies the original arbitrary-net condition. -/
theorem isAkemannOpenNet_canonicalLeftSupport {a : A} (ha : 0 ≤ a) :
    IsAkemannOpenNet.{u, u} (canonicalLeftSupport a) :=
  (isAkemannOpen_canonicalLeftSupport ha).isAkemannOpenNet

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
