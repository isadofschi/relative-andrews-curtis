/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Edge.Glue
import RelativeAC.Top.Edge.CubeRetract

/-!
# Expansions induce isomorphisms of fundamental groups (I3)

If `W` arises from `Z` by attaching an `m`-cell `f` and an `(m+1)`-cell `E` with free face `f`, then `W` arises from `Z` by
gluing the cube along `rim m` (`attach_of_freeFace`), and the cube deforms to `rim m`.
-/

open Set Metric Topology

namespace RelativeAC.Top

variable {X : Type} [TopologicalSpace X] {m : ℕ} {Z Y W : Set X} {Φ : (Fin m → ℝ) → X} {Ψ : (Fin (m + 1) → ℝ) → X}

instance : CompactSpace (Cube m) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

/-- The two conditions in `FreeFace`, for a given homeomorphism of the cube. -/
structure FreeFaceWith (U : Set X) (Ψ : (Fin (m + 1) → ℝ) → X) (h : Cube (m + 1) ≃ₜ Cube (m + 1)) : Prop where
  mem_iff : ∀ x : Cube (m + 1), x.1 ∈ sphere 0 1 →
    (Ψ (h x) ∈ U ↔ ∃ t ∈ ball (0 : Fin m → ℝ) 1, x.1 = lowerFace t)
  uniq : ∀ p ∈ U, ∃! x : Cube (m + 1), x.1 ∈ sphere 0 1 ∧ Ψ (h x) = p

theorem AttachedCell.mem_of_cube {n : ℕ} {Φ : (Fin n → ℝ) → X} (hΦ : AttachedCell Z Y Φ) (x : Cube n) : Φ x ∈ Y := by
  rw [hΦ.eq_union]
  rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h | h
  · exact Or.inr ⟨x, mem_ball_zero_iff.2 h, rfl⟩
  · exact Or.inl (hΦ.mapsTo (mem_sphere_zero_iff_norm.2 h))

theorem not_ball {n : ℕ} {x : Cube n} (h : x.1 ∉ sphere (0 : Fin n → ℝ) 1) : x.1 ∈ ball (0 : Fin n → ℝ) 1 :=
  mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun h' => h (mem_sphere_zero_iff_norm.2 h'))

/-- The characteristic map of a cell, composed with a homeomorphism of the cube. -/
def cellMap (hΨ : AttachedCell Y W Ψ) (h : Cube (m + 1) ≃ₜ Cube (m + 1)) : C(Cube (m + 1), W) :=
  ⟨fun x => ⟨Ψ (h x), hΨ.mem_of_cube _⟩, (hΨ.continuousOn.domRestrict.comp h.continuous).subtype_mk _⟩

theorem mem_sphere_iff_mem (hΨ : AttachedCell Y W Ψ) (h : Cube (m + 1) ≃ₜ Cube (m + 1)) (x : Cube (m + 1)) :
    x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 ↔ Ψ (h x) ∈ Y := by
  rw [← homeo_mem_sphere h]
  refine ⟨fun hx => hΨ.mapsTo hx, fun hx => ?_⟩
  by_contra hs
  exact disjoint_left.1 hΨ.disjoint hx ⟨_, not_ball hs, rfl⟩

theorem attach_of_freeFace (hΦ : AttachedCell Z Y Φ) (hΨ : AttachedCell Y W Ψ) {h : Cube (m + 1) ≃ₜ Cube (m + 1)}
    (hf : FreeFaceWith (Φ '' ball 0 1) Ψ h) (hZW : Z ⊆ W) :
    Attach (inclusionMap hZW) (cellMap hΨ h) (rim m) := by
  have hU : Φ '' ball 0 1 ⊆ Y := hΦ.eq_union ▸ subset_union_right
  have hZ : Z ⊆ Y := hΦ.eq_union ▸ subset_union_left
  have hr (w : W) : w ∈ range (inclusionMap hZW) ↔ (w : X) ∈ Z :=
    ⟨by rintro ⟨z, rfl⟩; exact z.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩
  -- A point outside `rim` lies in the open cube or in the open lower face.
  have hc (x : Cube (m + 1)) (hx : x ∉ rim m) : Ψ (h x) ∉ Y ∨ (x.1 ∈ sphere 0 1 ∧ Ψ (h x) ∈ Φ '' ball 0 1) := by
    by_cases hs : x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1
    · right
      refine ⟨hs, (hf.mem_iff x hs).2 ?_⟩
      by_contra hl
      exact hx ⟨hs, hl⟩
    · exact Or.inl fun hY => hs ((mem_sphere_iff_mem hΨ h x).2 hY)
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun w => ?_⟩
  · refine ⟨Topology.IsEmbedding.inclusion hZW, ?_⟩
    have : range (inclusionMap hZW) = Subtype.val ⁻¹' Z := Set.ext hr
    rw [this]
    exact hΦ.isClosed.preimage continuous_subtypeVal
  · rw [hr]
    have h₁ : Ψ (h x) ∈ Y := (mem_sphere_iff_mem hΨ h x).1 hx.1
    rw [hΦ.eq_union] at h₁
    exact h₁.resolve_right fun hU => hx.2 ((hf.mem_iff x hx.1).1 hU)
  · rw [hr]
    intro hz
    rcases hc x hx with h₁ | h₁
    · exact h₁ (hZ hz)
    · exact disjoint_left.1 hΦ.disjoint hz h₁.2
  · have hxy' : Ψ (h x) = Ψ (h y) := congrArg Subtype.val hxy
    rcases hc x hx with h₁ | h₁ <;> rcases hc y hy with h₂ | h₂
    · have hb (z : Cube (m + 1)) (hz : Ψ (h z) ∉ Y) : (h z).1 ∈ ball (0 : Fin (m + 1) → ℝ) 1 :=
        not_ball fun hs => hz (hΨ.mapsTo hs)
      exact h.injective (Subtype.ext (hΨ.injOn (hb x h₁) (hb y h₂) hxy'))
    · exact absurd (hxy' ▸ hU h₂.2) h₁
    · exact absurd (hxy' ▸ hU h₁.2) h₂
    · exact (hf.uniq _ h₁.2).unique ⟨h₁.1, rfl⟩ ⟨h₂.1, hxy'.symm⟩
  · rw [hr]
    obtain ⟨w, hw₀⟩ := w
    have hw : w ∈ W := hw₀
    rw [hΨ.eq_union, hΦ.eq_union] at hw
    rcases hw with (hw | hw) | ⟨y, hy, hw⟩
    · exact Or.inl hw
    · obtain ⟨x, hx, -⟩ := hf.uniq _ hw
      exact Or.inr ⟨x, Subtype.ext hx.2⟩
    · refine Or.inr ⟨h.symm ⟨y, ball_subset_closedBall hy⟩, Subtype.ext ?_⟩
      change Ψ (h (h.symm _)) = _
      rw [h.apply_symm_apply]; exact hw

/-- The statement I3 of `Interface.lean`: expansions. -/
theorem expansionStatement : ExpansionStatement := by
  intro X _ _ m Z Y W Φ Ψ hΦ hΨ ⟨h, hf₁, hf₂⟩ hZW
  obtain ⟨e, he⟩ := (attach_of_freeFace hΦ hΨ ⟨hf₁, hf₂⟩ hZW).exists_homotopyEquiv contr contr_zero contr_rim
    fun x => by rw [contr_one]; exact (ret x).2
  refine ⟨⟨fun _ => e.pathConnectedSpace, fun _ => e.symm.pathConnectedSpace⟩, fun z => ?_⟩
  have := e.fundamentalGroup_map_bijective z
  rw [he] at this
  exact this

end RelativeAC.Top
