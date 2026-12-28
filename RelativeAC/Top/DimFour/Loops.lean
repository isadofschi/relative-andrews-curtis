/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimFour.Good

/-!
# Homotopies of loops in two spaces

`exists_homotopies`: two loops with the same class in the abelianized fundamental group are homotopic in both spaces, compatibly.
`edgeLoop` reads a loop on the boundary of the square: along the edge `0 × I`, constant on the other three edges.
It is used in `TwoCells.lean`.
-/

open Set Topology TauCeti

local notation "I" => unitInterval

namespace RelativeAC.Top

variable {K X₁ X₂ Y : Type*} [TopologicalSpace K] [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]

theorem continuous_toPath_uncurry {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] {y : X}
    {f : T → MooreLoopSpace X y} (hf : Continuous f) : Continuous fun p : T × I => (f p.1).toPath p.2 :=
  Path.continuous_uncurry_iff.2 (MooreLoopSpace.continuous_toPath.comp hf)

theorem toPath_map_apply {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {y : X} {z : Z} (f : C(X, Z))
    (hf : f y = z) (γ : MooreLoopSpace X y) (t : I) :
    (MooreLoopSpace.map f hf γ).toPath t = f (γ.toPath t) := rfl

theorem toPath_map_toMooreLoop {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {y : X} {z : Z} (f : C(X, Z))
    (hf : f y = z) (γ : Path y y) (t : I) :
    (MooreLoopSpace.map f hf γ.toMooreLoop).toPath t = f (γ t) := by
  rw [toPath_map_apply, Path.toPath_toMooreLoop]

/-- Loops with the same class in the abelianized fundamental group of `K` are homotopic in `X₁` and in
`X₂`, by homotopies whose images in `Y` are homotopic relative to their ends. -/
theorem exists_homotopies (i₁ : C(K, X₁)) (i₂ : C(K, X₂)) (k₁ : C(X₁, Y)) (k₂ : C(X₂, Y))
    (hc : ∀ y, k₁ (i₁ y) = k₂ (i₂ y)) {x : K} (h₁ : Subsingleton (FundamentalGroup X₁ (i₁ x)))
    (h₂ : Subsingleton (FundamentalGroup X₂ (i₂ x))) (a b : Path x x)
    (h : Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) =
      Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b))) :
    ∃ (B₁ : C(I × I, X₁)) (B₂ : C(I × I, X₂)) (H : C((I × I) × I, Y)),
      ((∀ t, B₁ (0, t) = i₁ (a t)) ∧ (∀ t, B₁ (1, t) = i₁ (b t)) ∧ ∀ s, B₁ (s, 0) = i₁ x ∧ B₁ (s, 1) = i₁ x) ∧
      ((∀ t, B₂ (0, t) = i₂ (a t)) ∧ (∀ t, B₂ (1, t) = i₂ (b t)) ∧ ∀ s, B₂ (s, 0) = i₂ x ∧ B₂ (s, 1) = i₂ x) ∧
      (∀ s t, H ((0, s), t) = k₁ (B₁ (s, t))) ∧ (∀ s t, H ((1, s), t) = k₂ (B₂ (s, t))) ∧
      (∀ r t, H ((r, 0), t) = k₁ (i₁ (a t))) ∧ (∀ r t, H ((r, 1), t) = k₁ (i₁ (b t))) ∧
      ∀ r, H (r, 0) = k₁ (i₁ x) ∧ H (r, 1) = k₁ (i₁ x) := by
  let S : Square (MooreLoopSpace K x) (MooreLoopSpace X₁ (i₁ x)) (MooreLoopSpace X₂ (i₂ x))
      (MooreLoopSpace Y (k₁ (i₁ x))) :=
    { j₁ := MooreLoopSpace.map i₁ rfl
      j₂ := MooreLoopSpace.map i₂ rfl
      k₁ := MooreLoopSpace.map k₁ rfl
      k₂ := MooreLoopSpace.map k₂ (hc x).symm
      comm := fun a => MooreLoopSpace.ext (MoorePath.ext rfl fun t => hc _) }
  have _ := (MooreLoopSpace.pathConnectedSpace_iff _).2 h₁
  have _ := (MooreLoopSpace.pathConnectedSpace_iff _).2 h₂
  have hG : Good S a.toMooreLoop b.toMooreLoop := by
    refine good_of_abelianization (MooreLoopSpace.fundamentalGroupHom x)
      (MooreLoopSpace.fundamentalGroupHom_surjective x)
      (fun a b => MooreLoopSpace.fundamentalGroupHom_eq_iff_joined.1) ?_
    rw [MooreLoopSpace.fundamentalGroupHom_toMooreLoop, MooreLoopSpace.fundamentalGroupHom_toMooreLoop,
      map_inv, map_inv, h]
  obtain ⟨β₁, β₂, γ₁, γ₂, hγ₁, hγ₂, ⟨H⟩⟩ := hG
  refine ⟨⟨fun p => (β₁ p.1).toPath p.2, continuous_toPath_uncurry β₁.continuous⟩,
    ⟨fun p => (β₂ p.1).toPath p.2, continuous_toPath_uncurry β₂.continuous⟩,
    ⟨fun p => (H p.1).toPath p.2, continuous_toPath_uncurry H.continuous⟩, ⟨fun t => ?_, fun t => ?_, fun s => ?_⟩,
    ⟨fun t => ?_, fun t => ?_, fun s => ?_⟩, fun s t => ?_, fun s t => ?_, fun r t => ?_, fun r t => ?_, fun r => ?_⟩
  · change (β₁ 0).toPath t = _
    rw [β₁.source]
    exact toPath_map_toMooreLoop i₁ rfl a t
  · change (β₁ 1).toPath t = _
    rw [β₁.target]
    exact toPath_map_toMooreLoop i₁ rfl b t
  · exact ⟨(β₁ s).toPath.source, (β₁ s).toPath.target⟩
  · change (β₂ 0).toPath t = _
    rw [β₂.source]
    exact toPath_map_toMooreLoop i₂ rfl a t
  · change (β₂ 1).toPath t = _
    rw [β₂.target]
    exact toPath_map_toMooreLoop i₂ rfl b t
  · exact ⟨(β₂ s).toPath.source, (β₂ s).toPath.target⟩
  · change (H (0, s)).toPath t = _
    rw [show H (0, s) = S.k₁ (β₁ s) from (H.apply_zero s).trans (hγ₁ s)]
    exact toPath_map_apply k₁ rfl _ t
  · change (H (1, s)).toPath t = _
    rw [show H (1, s) = S.k₂ (β₂ s) from (H.apply_one s).trans (hγ₂ s)]
    exact toPath_map_apply k₂ (hc x).symm _ t
  · change (H (r, 0)).toPath t = _
    rw [H.source]
    exact (toPath_map_apply k₁ rfl _ t).trans (congrArg k₁ (toPath_map_toMooreLoop i₁ rfl a t))
  · change (H (r, 1)).toPath t = _
    rw [H.target]
    exact (toPath_map_apply k₁ rfl _ t).trans (congrArg k₁ (toPath_map_toMooreLoop i₁ rfl b t))
  · exact ⟨(H r).toPath.source, (H r).toPath.target⟩

/-! ### Loops on the boundary of the square -/

/-- The boundary of the square `I × I`. -/
def squareBdry : Set (I × I) := {q | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1}

open Classical in
/-- A family `F τ` of loops, read on the edge `0 × I` of the square and constant on the other edges. -/
noncomputable def edgeLoop {T X : Type*} (F : T × I → X) (p : T × (I × I)) : X :=
  if p.2.1 = 0 then F (p.1, p.2.2) else F (p.1, 0)

theorem continuous_edgeLoop {T X S : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace S]
    {F : T × I → X} (hF : Continuous F) (h : ∀ τ, F (τ, 1) = F (τ, 0)) {σ : S → I × I} (hσ : Continuous σ)
    (hb : ∀ s, σ s ∈ squareBdry) : Continuous fun p : T × S => edgeLoop F (p.1, σ p.2) := by
  have h₂ : Continuous fun p : T × S => σ p.2 := hσ.comp continuous_snd
  let A : Set (T × S) := {p | (σ p.2).1 = 0}
  let B : Set (T × S) := {p | (σ p.2).1 = 1 ∨ (σ p.2).2 = 0 ∨ (σ p.2).2 = 1}
  have hA : IsClosed A := isClosed_eq (continuous_fst.comp h₂) continuous_const
  have hB : IsClosed B := (isClosed_eq (continuous_fst.comp h₂) continuous_const).union
    ((isClosed_eq (continuous_snd.comp h₂) continuous_const).union
      (isClosed_eq (continuous_snd.comp h₂) continuous_const))
  have hAB : A ∪ B = univ := eq_univ_of_forall fun p => hb p.2
  have cA : ContinuousOn (fun p : T × S => edgeLoop F (p.1, σ p.2)) A :=
    (hF.comp (continuous_fst.prodMk (continuous_snd.comp h₂))).continuousOn.congr fun p hp => ite_eq_left hp
  have cB : ContinuousOn (fun p : T × S => edgeLoop F (p.1, σ p.2)) B := by
    refine (hF.comp (continuous_fst.prodMk (continuous_const (y := (0 : I))))).continuousOn.congr fun p hp => ?_
    by_cases h0 : (σ p.2).1 = 0
    · rcases hp with hp | hp | hp
      · rw [h0] at hp
        exact (zero_ne_one hp).elim
      · simp [edgeLoop, h0, hp]
      · simp [edgeLoop, h0, hp, h]
    · exact ite_eq_right h0
  rw [← continuousOn_univ, ← hAB]
  exact cA.union_of_isClosed cB hA hB

end RelativeAC.Top
