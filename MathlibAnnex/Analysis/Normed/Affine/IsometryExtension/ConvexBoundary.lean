import MathlibAnnex.Analysis.Convex.Body.Radial
import MathlibAnnex.Analysis.Normed.Plucker.AlmostExtension
import MathlibAnnex.Analysis.Normed.Affine.IsometryExtension.ConvexBoundaryCoordinates
import MathlibAnnex.Analysis.Normed.Plucker.NonexpansiveExtension

/-!
# Convex-boundary rigidity and its explicit-input assembly

The intermediate assembly takes centered dimension recovery and almost
nonexpansive extensions as ordinary universally quantified inputs. The concrete
main theorems below instantiate them with the received source providers.
All declarations in this file remain unelaborated source candidates.

The output preserves the prescribed map, the image of the same body under the
same ambient affine isometry equivalence, and uniqueness without an image
condition on a competing extension. Elaboration and compilation are NOT_RUN.
-/

open Set

universe u v

/-- All remaining geometric, compactness, and coordinate steps, with the two
analytic inputs left explicit. This is a conditional intermediate
theorem, not the unconditional convex-boundary rigidity theorem. -/
theorem MathlibAnnex.IsometryEquiv.exists_affine_extension_of_centered_dimension_and_almost_extension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    (hdimension : ∀ {C₀ : Set X} {D₀ : Set Y},
      IsCompact C₀ → Convex ℝ C₀ → (0 : X) ∈ interior C₀ →
      IsCompact D₀ → Convex ℝ D₀ → (0 : Y) ∈ interior D₀ →
      (frontier C₀ ≃ᵢ frontier D₀) → Module.finrank ℝ X = Module.finrank ℝ Y)
    (halmost : ∀ {m : ℕ}
      (MX MY : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
      {C₀ D₀ : Set (Fin (m + 1) → ℝ)}
      (hCc₀ : IsCompact C₀) (hCv₀ : Convex ℝ C₀)
      (hC₀ : (0 : Fin (m + 1) → ℝ) ∈ interior C₀)
      (hDc₀ : IsCompact D₀) (hDv₀ : Convex ℝ D₀)
      (hD₀ : (0 : Fin (m + 1) → ℝ) ∈ interior D₀)
      (δ : frontier C₀ ≃ frontier D₀),
      (∀ a b : frontier C₀,
        MY.p ((δ a : Fin (m + 1) → ℝ) - (δ b : Fin (m + 1) → ℝ)) =
          MX.p ((a : Fin (m + 1) → ℝ) - (b : Fin (m + 1) → ℝ))) →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ h : C₀ → (Fin (m + 1) → ℝ),
        (∀ a : frontier C₀,
          h (Set.inclusion hCc₀.isClosed.frontier_subset a) = (δ a : Fin (m + 1) → ℝ)) ∧
        ∀ x y : C₀, MY.p (h x - h y) ≤
          (1 - ε)⁻¹ * MX.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)))
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (Δ : frontier C ≃ᵢ frontier D) :
    ∃ T : X ≃ᵃⁱ[ℝ] Y,
      (∀ a : frontier C, T (a : X) = (Δ a : Y)) ∧
      T '' C = D ∧
      ∀ S : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, S (a : X) = (Δ a : Y)) → S = T := by
  refine MathlibAnnex.IsometryEquiv.exists_affine_extension_of_centered_dimension_and_coordinate_extension
    hdimension ?_ hCc hCv hCi hDc hDv hDi Δ
  intro m MX MY C₀ D₀ hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ hδ
  apply MathlibAnnex.Plucker.exists_nonexpansive_extension_of_almost_of_zero_mem_interior
    MX MY hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ hδ
  intro ε hε0 hε1
  exact halmost MX MY hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ hδ hε0 hε1

/-- Function-form assembly. The equivalence is built from the same function;
no unrelated isometry equivalence or extension is selected. -/
theorem MathlibAnnex.Isometry.exists_affine_extension_of_equiv_extension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set X} {D : Set Y}
    (hext : ∀ Δ : frontier C ≃ᵢ frontier D,
      ∃ T : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, T (a : X) = (Δ a : Y)) ∧
        T '' C = D ∧
        ∀ S : X ≃ᵃⁱ[ℝ] Y,
          (∀ a : frontier C, S (a : X) = (Δ a : Y)) → S = T)
    (f : frontier C → frontier D)
    (hf : Isometry f) (hfs : Function.Surjective f) :
    ∃ T : X ≃ᵃⁱ[ℝ] Y,
      (∀ a : frontier C, T (a : X) = (f a : Y)) ∧
      T '' C = D ∧
      ∀ S : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, S (a : X) = (f a : Y)) → S = T := by
  let Δ : frontier C ≃ᵢ frontier D :=
    { toEquiv := Equiv.ofBijective f ⟨hf.injective, hfs⟩
      isometry_toFun := hf }
  exact hext Δ

/-- The strong extension-and-image statement implies uniqueness among all
extensions; the competing map is not required to preserve the body. -/
theorem MathlibAnnex.IsometryEquiv.existsUnique_affine_extension_of_extension
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set X} {D : Set Y}
    (Δ : frontier C ≃ᵢ frontier D)
    (hext : ∃ T : X ≃ᵃⁱ[ℝ] Y,
      (∀ a : frontier C, T (a : X) = (Δ a : Y)) ∧
      T '' C = D ∧
      ∀ S : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, S (a : X) = (Δ a : Y)) → S = T) :
    ∃! T : X ≃ᵃⁱ[ℝ] Y,
      ∀ a : frontier C, T (a : X) = (Δ a : Y) := by
  obtain ⟨T, htrace, himage, hunique⟩ := hext
  exact ⟨T, htrace, hunique⟩

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.IsometryEquiv.exists_affine_extension_of_convex_frontier
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (Δ : frontier C ≃ᵢ frontier D) :
    ∃ T : X ≃ᵃⁱ[ℝ] Y,
      (∀ a : frontier C, T (a : X) = (Δ a : Y)) ∧
      T '' C = D ∧
      ∀ S : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, S (a : X) = (Δ a : Y)) → S = T := by
  refine MathlibAnnex.IsometryEquiv.exists_affine_extension_of_centered_dimension_and_almost_extension
    ?_ ?_ hCc hCv hCi hDc hDv hDi Δ
  · intro C₀ D₀ hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ
    exact MathlibAnnex.ConvexBoundary.finrank_eq_of_isometryEquiv_frontier_of_zero_mem_interior
      hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ
  · intro m MX MY C₀ D₀ hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ hδ ε hε0 hε1
    exact MathlibAnnex.Plucker.exists_almost_nonexpansive_extension
      MX MY hCc₀ hCv₀ hC₀ hDc₀ hDv₀ hD₀ δ hδ hε0 hε1

theorem MathlibAnnex.Isometry.exists_affine_extension_of_convex_frontier
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (f : frontier C → frontier D)
    (hf : Isometry f) (hfs : Function.Surjective f) :
    ∃ T : X ≃ᵃⁱ[ℝ] Y,
      (∀ a : frontier C, T (a : X) = (f a : Y)) ∧
      T '' C = D ∧
      ∀ S : X ≃ᵃⁱ[ℝ] Y,
        (∀ a : frontier C, S (a : X) = (f a : Y)) → S = T := by
  apply MathlibAnnex.Isometry.exists_affine_extension_of_equiv_extension
    (fun Δ => MathlibAnnex.IsometryEquiv.exists_affine_extension_of_convex_frontier
      hCc hCv hCi hDc hDv hDi Δ) f hf hfs

theorem MathlibAnnex.IsometryEquiv.existsUnique_affine_extension_of_convex_frontier
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (Δ : frontier C ≃ᵢ frontier D) :
    ∃! T : X ≃ᵃⁱ[ℝ] Y,
      ∀ a : frontier C, T (a : X) = (Δ a : Y) := by
  exact MathlibAnnex.IsometryEquiv.existsUnique_affine_extension_of_extension Δ
    (MathlibAnnex.IsometryEquiv.exists_affine_extension_of_convex_frontier
      hCc hCv hCi hDc hDv hDi Δ)
