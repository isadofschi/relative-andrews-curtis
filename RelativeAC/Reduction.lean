/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.NormalGen

/-!
# Theorem B from an invariant

Two forms:

* `neverEquivalent_of_property`: a property `S` of normally generating tuples which is preserved by
  moves, holds for all `φ(P₂, t)`, and fails for `(P₁, t)`.
* `theoremB_of_wordInvariant`: the form used here. The property is defined on tuples of *words* (lifts
  to a free group). Independence of the lift is one of the hypotheses.
-/

namespace RelativeAC

open Function

/-- The index set of the tuples `(P, t₁, …, t_k)`. -/
abbrev Idx (k : ℕ) : Type := Fin 2 ⊕ Fin k

/-- `φ` is the identity on `𝒢`. -/
def OverG {k : ℕ} (φ : GF k ≃* GF k) : Prop := ∀ x : 𝒢, φ (incl k x) = incl k x

/-! ### A property of tuples -/

/-- `P₁` and `P₂` are never equivalent, if there is a property as described above. -/
theorem neverEquivalent_of_property (S : ∀ k, (Idx k → GF k) → Prop)
    (hmove : ∀ k w w', NormallyGenerates w → ACMove w w' → S k w → S k w')
    (h₂ : ∀ (k : ℕ) (φ : GF k ≃* GF k), OverG φ → S k (fun i => φ (stab k P₂ i)))
    (h₁ : ∀ k, ¬ S k (stab k P₁)) : NeverEquivalent := by
  intro k φ hφ heq
  -- the invariant property: normally generating, and `S`
  have key : ∀ w w' : Idx k → GF k, ACMove w w' →
      (NormallyGenerates w ∧ S k w) → (NormallyGenerates w' ∧ S k w') :=
    fun w w' hw h => ⟨h.1.move hw, hmove k w w' h.1 hw h.2⟩
  have hiff := ACEquivalent.iff_of_move (S := fun w => NormallyGenerates w ∧ S k w) key heq
  have hng : NormallyGenerates (fun i => φ (stab k P₂ i)) :=
    (normallyGenerates_stab normallyGenerates_P₂ k).equiv φ
  exact h₁ k (hiff.2 ⟨hng, h₂ k φ hφ⟩).2

/-! ### Words -/

/-- The letters: the generators of `𝒢` and `t₁, …, t_k`. -/
abbrev Letter (k : ℕ) : Type := Gen ⊕ Fin k

/-- Words: the free group on the letters. -/
abbrev Word (k : ℕ) : Type := FreeGroup (Letter k)

/-- The projection of words to `𝒢 ∗ F_k`. -/
def proj (k : ℕ) : Word k →* GF k :=
  FreeGroup.lift (Sum.elim (fun s : Gen => incl k s.g) (fun j => t j))

theorem proj_inl {k : ℕ} (s : Gen) : proj k (FreeGroup.of (Sum.inl s)) = incl k s.g :=
  FreeGroup.lift_apply_of

theorem proj_inr {k : ℕ} (j : Fin k) : proj k (FreeGroup.of (Sum.inr j)) = t j :=
  FreeGroup.lift_apply_of

/-- Every element of `𝒢 ∗ F_k` is given by a word. -/
theorem proj_surjective (k : ℕ) : Function.Surjective (proj k) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Monoid.Coprod.range_inl_sup_range_inr]
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ (proj k).range.comap (incl k) :=
      PresentedGroup.generated_by relators _
        (fun s => Subgroup.mem_comap.2 (MonoidHom.mem_range.2 ⟨FreeGroup.of (Sum.inl s), proj_inl s⟩)) x
    exact hx
  · rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of (Fin k), Subgroup.map_le_iff_le_comap,
      Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    show (Monoid.Coprod.inr (FreeGroup.of j) : GF k) ∈ (proj k).range
    exact MonoidHom.mem_range.2 ⟨FreeGroup.of (Sum.inr j), proj_inr j⟩

/-- A tuple of words `W` is a lift of the tuple `w`. -/
def IsLift {k : ℕ} (W : Idx k → Word k) (w : Idx k → GF k) : Prop := ∀ i, proj k (W i) = w i

theorem exists_isLift {k : ℕ} (w : Idx k → GF k) : ∃ W : Idx k → Word k, IsLift W w :=
  ⟨fun i => Function.surjInv (proj_surjective k) (w i),
    fun i => Function.surjInv_eq (proj_surjective k) (w i)⟩

theorem isLift_update {k : ℕ} {W : Idx k → Word k} {w : Idx k → GF k} (h : IsLift W w) (i : Idx k)
    {x : Word k} {y : GF k} (hxy : proj k x = y) : IsLift (update W i x) (update w i y) := by
  intro l
  by_cases hl : l = i
  · rw [hl, update_self, update_self]
    exact hxy
  · rw [update_of_ne hl, update_of_ne hl]
    exact h l

/-- The words `abc⁻¹` and `bd⁻¹`, followed by the letters `t₁, …, t_k`. -/
def W₁ (k : ℕ) : Idx k → Word k :=
  let l : Gen → Word k := fun s => FreeGroup.of (Sum.inl s)
  Sum.elim ![l .a * l .b * (l .c)⁻¹, l .b * (l .d)⁻¹] (fun j => FreeGroup.of (Sum.inr j))

/-- The words `b` and `d`, followed by the letters `t₁, …, t_k`. -/
def W₂ (k : ℕ) : Idx k → Word k :=
  let l : Gen → Word k := fun s => FreeGroup.of (Sum.inl s)
  Sum.elim ![l .b, l .d] (fun j => FreeGroup.of (Sum.inr j))

theorem isLift_W₁ (k : ℕ) : IsLift (W₁ k) (stab k P₁) := by
  intro i
  match i with
  | Sum.inl 0 =>
    show proj k (FreeGroup.of (Sum.inl Gen.a) * FreeGroup.of (Sum.inl Gen.b) *
      (FreeGroup.of (Sum.inl Gen.c))⁻¹) = incl k (Gen.a.g * Gen.b.g * Gen.c.g⁻¹)
    simp only [map_mul, map_inv, proj_inl]
  | Sum.inl 1 =>
    show proj k (FreeGroup.of (Sum.inl Gen.b) * (FreeGroup.of (Sum.inl Gen.d))⁻¹) =
      incl k (Gen.b.g * Gen.d.g⁻¹)
    simp only [map_mul, map_inv, proj_inl]
  | Sum.inr j => exact proj_inr j

theorem isLift_W₂ (k : ℕ) : IsLift (W₂ k) (stab k P₂) := by
  intro i
  match i with
  | Sum.inl 0 => exact proj_inl Gen.b
  | Sum.inl 1 => exact proj_inl Gen.d
  | Sum.inr j => exact proj_inr j

/-- Substitution `tⱼ ↦ θⱼ`; the letters of `𝒢` are fixed. -/
def substT {k : ℕ} (θ : Fin k → Word k) : Word k →* Word k :=
  FreeGroup.lift (Sum.elim (fun s : Gen => FreeGroup.of (Sum.inl s)) θ)

/-- An automorphism (even an endomorphism) over `𝒢` lifts to a substitution. -/
theorem exists_substT {k : ℕ} (φ : GF k ≃* GF k) (hφ : OverG φ) :
    ∃ θ : Fin k → Word k, ∀ x : Word k, proj k (substT θ x) = φ (proj k x) := by
  refine ⟨fun j => Function.surjInv (proj_surjective k) (φ (t j)), fun x => ?_⟩
  have h : (proj k).comp (substT fun j => Function.surjInv (proj_surjective k) (φ (t j))) =
      φ.toMonoidHom.comp (proj k) := by
    refine FreeGroup.ext_hom _ _ fun s => ?_
    match s with
    | Sum.inl s =>
      have h1 : substT (fun j => Function.surjInv (proj_surjective k) (φ (t j)))
          (FreeGroup.of (Sum.inl s)) = FreeGroup.of (Sum.inl s) := FreeGroup.lift_apply_of
      change proj k (substT (fun j => Function.surjInv (proj_surjective k) (φ (t j)))
        (FreeGroup.of (Sum.inl s))) = φ (proj k (FreeGroup.of (Sum.inl s)))
      rw [h1, proj_inl, hφ s.g]
    | Sum.inr j =>
      have h1 : substT (fun j => Function.surjInv (proj_surjective k) (φ (t j)))
          (FreeGroup.of (Sum.inr j)) = Function.surjInv (proj_surjective k) (φ (t j)) :=
        FreeGroup.lift_apply_of
      change proj k (substT (fun j => Function.surjInv (proj_surjective k) (φ (t j)))
        (FreeGroup.of (Sum.inr j))) = φ (proj k (FreeGroup.of (Sum.inr j)))
      rw [h1, proj_inr]
      exact Function.surjInv_eq (proj_surjective k) (φ (t j))
  exact DFunLike.congr_fun h x

/-! ### A property of tuples of words -/

/-- What we need from a property `V` ("the invariant vanishes") of tuples of words. -/
structure WordInvariant (V : ∀ k, (Idx k → Word k) → Prop) : Prop where
  /-- inversion of an entry -/
  inv : ∀ (k : ℕ) (W : Idx k → Word k) (i : Idx k), V k W → V k (update W i (W i)⁻¹)
  /-- multiplication of an entry by another one -/
  mul : ∀ (k : ℕ) (W : Idx k → Word k) (i j : Idx k), j ≠ i → V k W → V k (update W i (W i * W j))
  /-- conjugation of an entry by any word -/
  conj : ∀ (k : ℕ) (W : Idx k → Word k) (i : Idx k) (g : Word k),
    V k W → V k (update W i (g * W i * g⁻¹))
  /-- independence of the lift, for normally generating tuples -/
  lift_indep : ∀ (k : ℕ) (w : Idx k → GF k), NormallyGenerates w →
    ∀ W W' : Idx k → Word k, IsLift W w → IsLift W' w → V k W → V k W'

/-- Theorem B follows from a word invariant which holds for all substitutions
`t ↦ θ` in `(b, d, t₁, …, t_k)` and fails for `(abc⁻¹, bd⁻¹, t₁, …, t_k)`. -/
theorem theoremB_of_wordInvariant (V : ∀ k, (Idx k → Word k) → Prop) (hV : WordInvariant V)
    (h₂ : ∀ (k : ℕ) (θ : Fin k → Word k), V k (fun i => substT θ (W₂ k i)))
    (h₁ : ∀ k, ¬ V k (W₁ k)) : TheoremB := by
  refine ⟨bothNormallyGenerate, sameAbelianImage, ?_⟩
  refine neverEquivalent_of_property (fun k w => ∀ W, IsLift W w → V k W) ?_ ?_ ?_
  · intro k w w' hw hm hS W' hW'
    obtain ⟨W, hW⟩ := exists_isLift w
    have hVW : V k W := hS W hW
    have hw' : NormallyGenerates w' := hw.move hm
    -- one lift of `w'` obtained by the same move on words
    have h : ∃ W'' : Idx k → Word k, IsLift W'' w' ∧ V k W'' := by
      revert hW
      refine ACMove.cases' (Q := fun w w' => IsLift W w → ∃ W'' : Idx k → Word k,
        IsLift W'' w' ∧ V k W'') ?_ ?_ ?_ hm
      · intro w i hW
        exact ⟨_, isLift_update hW i (by rw [map_inv, hW i]), hV.inv k W i hVW⟩
      · intro w i j hij hW
        exact ⟨_, isLift_update hW i (by rw [map_mul, hW i, hW j]), hV.mul k W i j hij hVW⟩
      · intro w i g hW
        obtain ⟨g', hg'⟩ := proj_surjective k g
        exact ⟨_, isLift_update hW i (by rw [map_mul, map_mul, map_inv, hW i, hg']), hV.conj k W i g' hVW⟩
    obtain ⟨W'', hW'', hVW''⟩ := h
    exact hV.lift_indep k w' hw' W'' W' hW'' hW' hVW''
  · intro k φ hφ W hW
    obtain ⟨θ, hθ⟩ := exists_substT φ hφ
    have hng : NormallyGenerates (fun i => φ (stab k P₂ i)) :=
      (normallyGenerates_stab normallyGenerates_P₂ k).equiv φ
    have hlift : IsLift (fun i => substT θ (W₂ k i)) (fun i => φ (stab k P₂ i)) := by
      intro i
      show proj k (substT θ (W₂ k i)) = φ (stab k P₂ i)
      rw [hθ, isLift_W₂ k i]
    exact hV.lift_indep k _ hng _ W hlift hW (h₂ k θ)
  · intro k h
    exact h₁ k (h (W₁ k) (isLift_W₁ k))

end RelativeAC
