/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import Mathlib.Topology.Homotopy.Equiv
import RelativeAC.Top.Cells.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Gluing a compact space along a closed set

`Attach i χ J`: the Hausdorff space `W` arises from the closed subspace `i : Z → W` and the map `χ : C → W` of a compact
space, where `χ` maps `J ⊆ C` into `Z` and is injective on the rest. Maps `P × W → T` are constructed from maps on
`P × Z` and `P × C` (`Attach.exists_glue`), and a deformation retraction of `C` to `J` gives one of `W` to `Z`
(`Attach.exists_homotopyEquiv`).
-/

open Set Topology unitInterval

namespace RelativeAC.Top

variable {Z W C : Type*} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace C]

/-- `W` arises from `Z` by gluing `C` along `J`. -/
structure Attach (i : C(Z, W)) (χ : C(C, W)) (J : Set C) : Prop where
  emb : IsClosedEmbedding i
  bd : ∀ x ∈ J, χ x ∈ range i
  off : ∀ x ∉ J, χ x ∉ range i
  inj : ∀ x ∉ J, ∀ y ∉ J, χ x = χ y → x = y
  cover : ∀ w, w ∈ range i ∨ w ∈ range χ

namespace Attach

variable {i : C(Z, W)} {χ : C(C, W)} {J : Set C}

theorem exists_glue [CompactSpace C] [T2Space W] (h : Attach i χ J) {P T : Type*} [TopologicalSpace P]
    [TopologicalSpace T] (f : C(P × Z, T)) (g : C(P × C, T))
    (hfg : ∀ p x z, x ∈ J → i z = χ x → g (p, x) = f (p, z)) :
    ∃ G : C(P × W, T), (∀ p z, G (p, i z) = f (p, z)) ∧ ∀ p x, G (p, χ x) = g (p, x) := by
  classical
  let G : P × W → T := fun w => if hw : w.2 ∈ range i then f (w.1, hw.choose) else
    g (w.1, ((h.cover w.2).resolve_left hw).choose)
  have h₁ (p z) : G (p, i z) = f (p, z) := by
    have hw : i z ∈ range i := ⟨z, rfl⟩
    refine (dite_eq_left hw).trans ?_
    rw [h.emb.injective hw.choose_spec]
  have h₂ (p x) : G (p, χ x) = g (p, x) := by
    by_cases hx : x ∈ J
    · obtain ⟨z, hz⟩ := h.bd x hx
      rw [hfg p x z hx hz, ← hz, h₁]
    · have hw := h.off x hx
      refine (dite_eq_right hw).trans ?_
      have hc := ((h.cover (χ x)).resolve_left hw).choose_spec
      have hc' : ((h.cover (χ x)).resolve_left hw).choose ∉ J := fun hJ => hw (hc ▸ h.bd _ hJ)
      exact congrArg (fun y => g (p, y)) (h.inj _ hc' _ hx hc)
  have ha : IsClosedMap (Prod.map id i : P × Z → P × W) :=
    ((Homeomorph.refl P).isProperMap.prodMap h.emb.isProperMap).isClosedMap
  have hb : IsClosedMap (Prod.map id χ : P × C → P × W) :=
    ((Homeomorph.refl P).isProperMap.prodMap χ.continuous.isProperMap).isClosedMap
  refine ⟨⟨G, continuous_of_two_closedMaps ha hb ?_ ?_ ?_⟩, h₁, h₂⟩
  · rintro ⟨p, w⟩
    rcases h.cover w with ⟨z, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨(p, z), rfl⟩
    · exact Or.inr ⟨(p, x), rfl⟩
  · exact f.continuous.congr fun p => (h₁ p.1 p.2).symm
  · exact g.continuous.congr fun p => (h₂ p.1 p.2).symm

/-- A deformation retraction of `C` to `J`, relative to `J`, extends to one of `W` to `Z`. -/
theorem exists_homotopyEquiv [CompactSpace C] [T2Space W] (h : Attach i χ J) (K : C(I × C, C))
    (h0 : ∀ x, K (0, x) = x) (hJ : ∀ t, ∀ x ∈ J, K (t, x) = x) (h1 : ∀ x, K (1, x) ∈ J) :
    ∃ e : ContinuousMap.HomotopyEquiv Z W, e.toFun = i := by
  obtain ⟨G, hG₁, hG₂⟩ := h.exists_glue (P := I) (i.comp ContinuousMap.snd) (χ.comp K) (by
    intro p x z hx hz
    simp only [ContinuousMap.comp_apply, hJ p x hx]
    exact hz.symm)
  have hr (w : W) : G (1, w) ∈ range i := by
    rcases h.cover w with ⟨z, rfl⟩ | ⟨x, rfl⟩
    · rw [hG₁]; exact ⟨z, rfl⟩
    · rw [hG₂]; exact h.bd _ (h1 x)
  let φ := h.emb.isEmbedding.toHomeomorph
  have hφ (z : range i) : i (φ.symm z) = z := congrArg Subtype.val (φ.apply_symm_apply z)
  let r : C(W, Z) := ⟨fun w => φ.symm ⟨G (1, w), hr w⟩, by fun_prop⟩
  have hir (w : W) : i (r w) = G (1, w) := hφ _
  refine ⟨⟨i, r, ?_, ?_⟩, rfl⟩
  · have : r.comp i = ContinuousMap.id Z := by
      ext z
      refine h.emb.injective ?_
      exact (hir _).trans (hG₁ _ _)
    rw [this]
  · refine ⟨ContinuousMap.Homotopy.symm ⟨G, fun w => ?_, fun w => ?_⟩⟩
    · rcases h.cover w with ⟨z, rfl⟩ | ⟨x, rfl⟩
      · exact hG₁ _ _
      · refine (hG₂ _ _).trans ?_
        simp [h0]
    · exact (hir w).symm

end Attach

end RelativeAC.Top
