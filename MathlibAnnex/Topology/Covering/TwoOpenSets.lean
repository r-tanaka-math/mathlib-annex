/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Lifting through a covering map over two open sets

The local lifts are chosen with the same value at one point of the overlap.
Uniqueness of covering lifts on a preconnected overlap makes them agree, so
the existing continuous-map gluing construction supplies a global lift.
No global simply-connected-space assumption is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Topology

universe u v w

namespace IsCoveringMap

variable {X : Type u} {Y : Type v} {E : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  {p : E → Y}

theorem exists_continuousMap_lift_of_two_open_cover (hp : IsCoveringMap p)
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    [SimplyConnectedSpace V] [LocallyPathConnectedSpace V]
    (hUV : IsPreconnected (U ∩ V))
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (f : C(X, Y)) (e₀ : E) (he₀ : p e₀ = f x₀) :
    ∃ F : C(X, E), F x₀ = e₀ ∧ p ∘ F = f := by
  classical
  obtain ⟨F, hF, -⟩ := hp.existsUnique_continuousMap_lifts (f.restrict U)
    ⟨x₀, hx₀.1⟩ e₀ he₀
  obtain ⟨G, hG, -⟩ := hp.existsUnique_continuousMap_lifts (f.restrict V)
    ⟨x₀, hx₀.2⟩ e₀ he₀
  letI : PreconnectedSpace (U ∩ V : Set X) := Subtype.preconnectedSpace hUV
  let iU : (U ∩ V : Set X) → U := fun x => ⟨x.val, x.property.1⟩
  let iV : (U ∩ V : Set X) → V := fun x => ⟨x.val, x.property.2⟩
  have hiU : Continuous iU := continuous_subtype_val.subtype_mk _
  have hiV : Continuous iV := continuous_subtype_val.subtype_mk _
  have hagree : (fun x : (U ∩ V : Set X) => F (iU x)) = fun x => G (iV x) := by
    apply hp.eq_of_comp_eq (F.continuous.comp hiU) (G.continuous.comp hiV)
      (a := ⟨x₀, hx₀⟩)
    · funext x
      exact (congrFun hF.2 (iU x)).trans (congrFun hG.2 (iV x)).symm
    · exact hF.1.trans hG.1.symm
  let S : Bool → Set X := fun b => if b then V else U
  let φ : ∀ b : Bool, C(S b, E) := fun b => by
    cases b
    · exact F
    · exact G
  have hφ : ∀ (i j : Bool) (x : X) (hxi : x ∈ S i) (hxj : x ∈ S j),
      φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    cases i <;> cases j
    · rfl
    · exact congrFun hagree ⟨x, hxi, hxj⟩
    · exact (congrFun hagree ⟨x, hxj, hxi⟩).symm
    · rfl
  have hS : ∀ x : X, ∃ b : Bool, S b ∈ 𝓝 x := by
    intro x
    have hx : x ∈ U ∪ V := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact ⟨false, hU.mem_nhds hx⟩
    · exact ⟨true, hV.mem_nhds hx⟩
  let L := ContinuousMap.liftCover S φ hφ hS
  have hLU (x : U) : L x = F x :=
    ContinuousMap.liftCover_coe (S := S) (φ := φ) (hφ := hφ) (hS := hS) (i := false) x
  have hLV (x : V) : L x = G x :=
    ContinuousMap.liftCover_coe (S := S) (φ := φ) (hφ := hφ) (hS := hS) (i := true) x
  refine ⟨L, (hLU ⟨x₀, hx₀.1⟩).trans hF.1, ?_⟩
  funext x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact (congrArg p (hLU ⟨x, hx⟩)).trans (congrFun hF.2 ⟨x, hx⟩)
  · exact (congrArg p (hLV ⟨x, hx⟩)).trans (congrFun hG.2 ⟨x, hx⟩)

end IsCoveringMap
