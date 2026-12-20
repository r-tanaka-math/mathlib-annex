/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.RepresentationComponents
import MathlibAnnex.Topology.ClosureSpace.Components
import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterLifting

/-!
# Coefficient maximal-filter families and faithful components

The actual coefficient maximal filters of an irreducible representation form
one whole component for the existing finite-chain `ClosureSpace.Related`
relation on the raw-join closure space. Their right-kernel intersection is the
kernel of the original representation, so their raw join is the whole space
exactly for faithful representations.

The public algebra is possibly nonunital. The Hilbert spaces are arbitrary
complete complex Hilbert spaces, with no dimension or separability restriction.
Order instances and nontriviality needed only in proofs are derived locally.

This file uses the finite-chain relation on the raw-join closure space.
Comparison with adjacency is treated separately.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w

/-- A nonzero irreducible representation supplies a nonzero element of its
original algebra, without using interpolation. -/
private theorem nontrivial_algebra_of_isIrreducible
    {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    Nontrivial A := by
  obtain ⟨a, ha⟩ := hpi.1
  have ha0 : a ≠ 0 := by
    intro hzero
    apply ha
    rw [hzero, map_zero]
  exact ⟨⟨a, 0, ha0⟩⟩

/-- The actual maximal filters given by all unit coefficient pairs in one
irreducible representation. -/
def coefficientMaximalBirkhoffJamesFilterFamily
    {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :=
  {U | ∃ (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1),
    coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta = U}

/-- Normalizing a nonzero Hilbert vector gives an actual point in the
coefficient maximal-filter family. -/
theorem coefficientMaximalBirkhoffJamesFilterFamily_nonempty
    {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    (coefficientMaximalBirkhoffJamesFilterFamily pi hpi).Nonempty := by
  let : Nontrivial H := nontrivial_of_isNonzero pi hpi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let xi : H := (‖x‖⁻¹ : ℂ) • x
  have hxi : ‖xi‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  exact ⟨coefficientMaximalBirkhoffJamesFilter pi hpi xi xi hxi hxi,
    xi, xi, hxi, hxi, rfl⟩

/-- The right-polar map sends the actual coefficient maximal-filter family
onto precisely the unit coefficient kernels as actual GSS points. -/
theorem image_coefficientMaximalBirkhoffJamesFilterFamily_toGeometricStructureSpace
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A) ''
        coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      {I : NormedSpace.GeometricStructureSpace ℂ A |
        ∃ xi eta : H, ‖xi‖ = 1 ∧ ‖eta‖ = 1 ∧
          ((matrixCoefficient pi xi eta).ker : Set A) = I.val} := by
  ext I
  constructor
  · rintro ⟨U, ⟨xi, eta, hxi, heta, rfl⟩, hI⟩
    refine ⟨xi, eta, hxi, heta, ?_⟩
    have hval := congrArg (fun J : NormedSpace.GeometricStructureSpace ℂ A => J.val) hI
    simpa only [NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_val,
      birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter] using hval
  · rintro ⟨xi, eta, hxi, heta, hI⟩
    refine ⟨coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta,
      ⟨xi, eta, hxi, heta, rfl⟩, ?_⟩
    apply Subtype.ext
    change NormedSpace.birkhoffJamesKernel ℂ
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta : Set A) = I.val
    rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
    exact hI

/-- The typed right-polar image agrees with the existing coefficient-kernel
point under the provider's local order instances. -/
private theorem toGeometricStructureSpace_coefficientMaximalBirkhoffJamesFilter_eq_matrixCoefficientKernel
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hxi0 : xi ≠ 0) (heta0 : eta ≠ 0) :
    NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta) =
        matrixCoefficientKernel pi hpi xi eta hxi0 heta0 := by
  apply Subtype.ext
  exact birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta

/-- The explicit unit-kernel image is the existing matrix-coefficient-kernel
family, with all provider order instances confined to this private bridge. -/
private theorem image_coefficientMaximalBirkhoffJamesFilterFamily_eq_matrixCoefficientKernelFamily
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A) ''
        coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      matrixCoefficientKernelFamily pi hpi := by
  rw [image_coefficientMaximalBirkhoffJamesFilterFamily_toGeometricStructureSpace]
  exact Set.ext fun I =>
    (mem_matrixCoefficientKernelFamily_iff_exists_unit_vectors pi hpi I).symm

/-- The existing finite-chain relation on raw-join maximal-filter space is
unitary equivalence on its actual coefficient points. -/
theorem related_coefficientMaximalBirkhoffJamesFilter_iff_unitaryEquivalent
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pi : NonUnitalCStarRepresentation A H)
    (sigma : NonUnitalCStarRepresentation A K)
    (hpi : pi.IsIrreducible) (hsigma : sigma.IsIrreducible)
    (xi eta : H) (zeta theta : K)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).Related
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
      (coefficientMaximalBirkhoffJamesFilter sigma hsigma zeta theta hzeta htheta) ↔
        pi.UnitaryEquivalent sigma := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hxi0 : xi ≠ 0 := norm_ne_zero_iff.mp (by rw [hxi]; exact one_ne_zero)
  have heta0 : eta ≠ 0 := norm_ne_zero_iff.mp (by rw [heta]; exact one_ne_zero)
  have hzeta0 : zeta ≠ 0 := norm_ne_zero_iff.mp (by rw [hzeta]; exact one_ne_zero)
  have htheta0 : theta ≠ 0 := norm_ne_zero_iff.mp (by rw [htheta]; exact one_ne_zero)
  have hrel :=
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureHomeomorphGeometricStructureSpace
      ℂ A).toFiniteHomeomorph.related_iff
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
      (coefficientMaximalBirkhoffJamesFilter sigma hsigma zeta theta hzeta htheta)
  change (NormedSpace.geometricStructureClosure ℂ A).Related
      (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
        (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta))
      (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
        (coefficientMaximalBirkhoffJamesFilter sigma hsigma zeta theta hzeta htheta)) ↔
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).Related
        (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
        (coefficientMaximalBirkhoffJamesFilter sigma hsigma zeta theta hzeta htheta) at hrel
  rw [toGeometricStructureSpace_coefficientMaximalBirkhoffJamesFilter_eq_matrixCoefficientKernel
      pi hpi xi eta hxi heta hxi0 heta0,
    toGeometricStructureSpace_coefficientMaximalBirkhoffJamesFilter_eq_matrixCoefficientKernel
      sigma hsigma zeta theta hzeta htheta hzeta0 htheta0] at hrel
  exact hrel.symm.trans (related_matrixCoefficientKernel_iff_unitaryEquivalent
    pi sigma hpi hsigma xi eta zeta theta hxi0 heta0 hzeta0 htheta0)

/-- Transporting the entire existing GSS component identifies it with the
actual coefficient maximal-filter family, independently of the unit anchor. -/
theorem component_coefficientMaximalBirkhoffJamesFilter_eq_family
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta) =
        coefficientMaximalBirkhoffJamesFilterFamily pi hpi := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hxi0 : xi ≠ 0 := norm_ne_zero_iff.mp (by rw [hxi]; exact one_ne_zero)
  have heta0 : eta ≠ 0 := norm_ne_zero_iff.mp (by rw [heta]; exact one_ne_zero)
  apply (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_injective
    ℂ A).image_injective
  have himage :=
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureHomeomorphGeometricStructureSpace
      ℂ A).toFiniteHomeomorph.image_component
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
  change (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A) ''
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component
        (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta) =
      (NormedSpace.geometricStructureClosure ℂ A).component
        (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A
          (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)) at himage
  rw [toGeometricStructureSpace_coefficientMaximalBirkhoffJamesFilter_eq_matrixCoefficientKernel
      pi hpi xi eta hxi heta hxi0 heta0,
    component_matrixCoefficientKernel_eq_family pi hpi xi eta hxi0 heta0] at himage
  exact himage.trans
    (image_coefficientMaximalBirkhoffJamesFilterFamily_eq_matrixCoefficientKernelFamily pi hpi).symm

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Equality of two actual coefficient maximal filters forces unitary equivalence
of their irreducible representations. -/
theorem unitaryEquivalent_of_coefficientMaximalBirkhoffJamesFilter_eq
    (pi : NonUnitalCStarRepresentation A H)
    (sigma : NonUnitalCStarRepresentation A K)
    (hpi : pi.IsIrreducible) (hsigma : sigma.IsIrreducible)
    (xi eta : H) (zeta theta : K)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1)
    (h : coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta =
      coefficientMaximalBirkhoffJamesFilter sigma hsigma zeta theta hzeta htheta) :
    pi.UnitaryEquivalent sigma := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible pi hpi
  apply (related_coefficientMaximalBirkhoffJamesFilter_iff_unitaryEquivalent
    pi sigma hpi hsigma xi eta zeta theta hxi heta hzeta htheta).mp
  simpa only [h] using
    (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).related_refl
      (coefficientMaximalBirkhoffJamesFilter sigma hsigma zeta theta hzeta htheta)

/-- The actual families of coefficient maximal filters agree exactly for
unitarily equivalent irreducible representations. -/
theorem coefficientMaximalBirkhoffJamesFilterFamily_eq_iff_unitaryEquivalent
    (pi : NonUnitalCStarRepresentation A H)
    (sigma : NonUnitalCStarRepresentation A K)
    (hpi : pi.IsIrreducible) (hsigma : sigma.IsIrreducible) :
    coefficientMaximalBirkhoffJamesFilterFamily pi hpi =
      coefficientMaximalBirkhoffJamesFilterFamily sigma hsigma ↔
        pi.UnitaryEquivalent sigma := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := coefficientMaximalBirkhoffJamesFilterFamily_nonempty pi hpi
    have hq : p ∈ coefficientMaximalBirkhoffJamesFilterFamily sigma hsigma := h ▸ hp
    obtain ⟨xi, eta, hxi, heta, hpi_p⟩ := hp
    obtain ⟨zeta, theta, hzeta, htheta, hsigma_p⟩ := hq
    exact unitaryEquivalent_of_coefficientMaximalBirkhoffJamesFilter_eq
      pi sigma hpi hsigma xi eta zeta theta hxi heta hzeta htheta
      (hpi_p.trans hsigma_p.symm)
  · rintro ⟨U, hU⟩
    have hUinv : ∀ (a : A) (y : K), U.symm (sigma a y) = pi a (U.symm y) := by
      intro a y
      apply U.injective
      simp only [U.apply_symm_apply, hU]
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨xi, eta, hxi, heta, hp⟩ := hp
      refine ⟨U xi, U eta, (U.norm_map xi).trans hxi, (U.norm_map eta).trans heta, ?_⟩
      calc
        coefficientMaximalBirkhoffJamesFilter sigma hsigma (U xi) (U eta)
            ((U.norm_map xi).trans hxi) ((U.norm_map eta).trans heta) =
            coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta := by
          apply Subtype.ext
          change NormedSpace.absoluteNormAttainmentSet ℂ
              (matrixCoefficient sigma (U xi) (U eta)) =
            NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient pi xi eta)
          rw [matrixCoefficient_eq_of_intertwines pi sigma U hU xi eta]
        _ = p := hp
    · intro p hp
      obtain ⟨zeta, theta, hzeta, htheta, hp⟩ := hp
      refine ⟨U.symm zeta, U.symm theta,
        (U.symm.norm_map zeta).trans hzeta, (U.symm.norm_map theta).trans htheta, ?_⟩
      calc
        coefficientMaximalBirkhoffJamesFilter pi hpi (U.symm zeta) (U.symm theta)
            ((U.symm.norm_map zeta).trans hzeta) ((U.symm.norm_map theta).trans htheta) =
            coefficientMaximalBirkhoffJamesFilter sigma hsigma zeta theta hzeta htheta := by
          apply Subtype.ext
          change NormedSpace.absoluteNormAttainmentSet ℂ
              (matrixCoefficient pi (U.symm zeta) (U.symm theta)) =
            NormedSpace.absoluteNormAttainmentSet ℂ (matrixCoefficient sigma zeta theta)
          rw [matrixCoefficient_eq_of_intertwines sigma pi U.symm hUinv zeta theta]
        _ = p := hp

/-- Two coefficient maximal-filter families are disjoint exactly when the
irreducible representations are not unitarily equivalent. -/
theorem disjoint_coefficientMaximalBirkhoffJamesFilterFamily_iff_not_unitaryEquivalent
    (pi : NonUnitalCStarRepresentation A H)
    (sigma : NonUnitalCStarRepresentation A K)
    (hpi : pi.IsIrreducible) (hsigma : sigma.IsIrreducible) :
    Disjoint (coefficientMaximalBirkhoffJamesFilterFamily pi hpi)
      (coefficientMaximalBirkhoffJamesFilterFamily sigma hsigma) ↔
        ¬ pi.UnitaryEquivalent sigma := by
  constructor
  · intro hd he
    have hfamilies :=
      (coefficientMaximalBirkhoffJamesFilterFamily_eq_iff_unitaryEquivalent
        pi sigma hpi hsigma).mpr he
    obtain ⟨p, hp⟩ := coefficientMaximalBirkhoffJamesFilterFamily_nonempty pi hpi
    exact Set.disjoint_left.mp hd hp (hfamilies ▸ hp)
  · intro he
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨xi, eta, hxi, heta, hpi_p⟩ := hp
    obtain ⟨zeta, theta, hzeta, htheta, hsigma_p⟩ := hq
    exact he (unitaryEquivalent_of_coefficientMaximalBirkhoffJamesFilter_eq
      pi sigma hpi hsigma xi eta zeta theta hxi heta hzeta htheta
      (hpi_p.trans hsigma_p.symm))

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v

/-- The intersection over the actual coefficient maximal-filter family is
the kernel of the original representation as a set of algebra elements. -/
theorem iInter_birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilterFamily
    {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    (⋂ U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi,
      NormedSpace.birkhoffJamesKernel ℂ (U : Set A)) =
        {a : A | pi a = 0} := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible pi hpi
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have himage :=
    image_coefficientMaximalBirkhoffJamesFilterFamily_eq_matrixCoefficientKernelFamily pi hpi
  ext a
  have hkernel :
      (∀ I : NormedSpace.GeometricStructureSpace ℂ A,
        I ∈ matrixCoefficientKernelFamily pi hpi → a ∈ I.val) ↔ pi a = 0 :=
    Set.ext_iff.mp (setOf_forall_mem_matrixCoefficientKernelFamily_eq_ker pi hpi) a
  constructor
  · intro ha
    apply hkernel.mp
    intro I hI
    rw [← himage] at hI
    obtain ⟨U, hU, rfl⟩ := hI
    exact Set.mem_iInter.mp (Set.mem_iInter.mp ha U) hU
  · intro ha
    apply Set.mem_iInter.mpr
    intro U
    apply Set.mem_iInter.mpr
    intro hU
    apply hkernel.mpr ha (NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace ℂ A U)
    rw [← himage]
    exact ⟨U, hU, rfl⟩

/-- A coefficient family generates the whole raw join space precisely when
its original representation is faithful. -/
theorem joinClosure_coefficientMaximalBirkhoffJamesFilterFamily_eq_univ_iff_injective
    {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible) :
    NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
        (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) = Set.univ ↔
      Function.Injective pi := by
  let : Nontrivial A := nontrivial_algebra_of_isIrreducible pi hpi
  constructor
  · intro htop
    have hzero : ∀ a : A, pi a = 0 → a = 0 := by
      intro a ha
      have hall : a ∈ ⋂ U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A,
          NormedSpace.birkhoffJamesKernel ℂ (U : Set A) := by
        apply Set.mem_iInter.mpr
        intro U
        have hU : U ∈ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
            (coefficientMaximalBirkhoffJamesFilterFamily pi hpi) := by
          rw [htop]
          trivial
        apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
          ℂ A).mp hU
        rw [iInter_birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilterFamily pi hpi]
        exact ha
      rw [NormedSpace.MaximalBirkhoffJamesFilter.iInter_birkhoffJamesKernel_eq_singleton_zero
        ℂ A] at hall
      exact Set.mem_singleton_iff.mp hall
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero (a - b)
    rw [map_sub, hab, sub_self]
  · intro hinj
    apply Set.eq_univ_of_forall
    intro U
    apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
      ℂ A).mpr
    intro a ha
    rw [iInter_birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilterFamily pi hpi] at ha
    change pi a = 0 at ha
    have ha0 : a = 0 := hinj (by simpa only [map_zero] using ha)
    rw [ha0]
    exact NormedSpace.zero_mem_birkhoffJamesKernel ℂ (U : Set A)

/-- The whole existing raw-join component of a coefficient point generates
the entire maximal-filter space exactly when the representation is faithful. -/
theorem joinClosure_component_coefficientMaximalBirkhoffJamesFilter_eq_univ_iff_injective
    {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
        ((NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace ℂ A).component
          (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)) = Set.univ ↔
      Function.Injective pi := by
  rw [component_coefficientMaximalBirkhoffJamesFilter_eq_family pi hpi xi eta hxi heta]
  exact joinClosure_coefficientMaximalBirkhoffJamesFilterFamily_eq_univ_iff_injective pi hpi

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
