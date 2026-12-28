/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Bookkeeping.Classes

/-!
# Theorem A, part (i): systems of cells in one space

All cells are open cells, given as subsets of one Hausdorff space `X`. `Sys K₁ C₂ C₃`: `K₁` is a closed set (the union of
`L` and the `1`-skeleton), `C₂` a finite set of `2`-cells attached to `K₁`, `C₃` a set of `3`-cells attached to `K₁ ∪ ⋃ C₂`.

`Matched K₁ A B N`: the complex `K₁ ∪ ⋃ A ∪ ⋃ B` goes to `K₁ ∪ ⋃ N` by collapses of dimension `3` (free faces with respect to
some characteristic map of the `3`-cell). The file contains the combinatorics of such sequences of collapses (`erase`,
`insert`, `rebase`, `remove`).
-/

open Set Metric Topology

namespace RelativeAC.Top

variable {X : Type}

/-- `K₁` together with the cells in `A`. -/
def un (K₁ : Set X) (A : Set (Set X)) : Set X := K₁ ∪ ⋃₀ A

theorem subset_un (K₁ : Set X) (A : Set (Set X)) : K₁ ⊆ un K₁ A := subset_union_left

theorem cell_subset_un (K₁ : Set X) {A : Set (Set X)} {e : Set X} (he : e ∈ A) : e ⊆ un K₁ A :=
  (subset_sUnion_of_mem he).trans subset_union_right

theorem un_mono {K₁ K₁' : Set X} (hK : K₁ ⊆ K₁') {A A' : Set (Set X)} (h : A ⊆ A') : un K₁ A ⊆ un K₁' A' :=
  union_subset_union hK (sUnion_subset_sUnion h)

theorem un_insert (K₁ : Set X) (A : Set (Set X)) (e : Set X) : un K₁ (insert e A) = un K₁ A ∪ e := by
  rw [un, un, sUnion_insert, union_comm e, union_assoc]

theorem un_empty (K₁ : Set X) : un K₁ ∅ = K₁ := by simp [un]

theorem mem_un {K₁ : Set X} {A : Set (Set X)} {x : X} : x ∈ un K₁ A ↔ x ∈ K₁ ∨ ∃ e ∈ A, x ∈ e := by simp [un]

theorem disjoint_un {K₁ : Set X} {A : Set (Set X)} {s : Set X} (h : Disjoint K₁ s) (hA : ∀ e ∈ A, Disjoint e s) :
    Disjoint (un K₁ A) s :=
  disjoint_union_left.2 ⟨h, disjoint_sUnion_left.2 hA⟩

variable [TopologicalSpace X]

/-- A system of cells, see the head of the file. -/
structure Sys (K₁ : Set X) (C₂ C₃ : Set (Set X)) : Prop where
  closed : IsClosed K₁
  finite : C₂.Finite
  cell₂ : ∀ e ∈ C₂, IsCell 2 K₁ e
  disj₂ : ∀ e ∈ C₂, ∀ e' ∈ C₂, e ≠ e' → Disjoint e e'
  disj₁₃ : ∀ E ∈ C₃, Disjoint K₁ E
  disj₂₃ : ∀ e ∈ C₂, ∀ E ∈ C₃, Disjoint e E
  disj₃ : ∀ E ∈ C₃, ∀ E' ∈ C₃, E ≠ E' → Disjoint E E'
  closure₃ : ∀ E ∈ C₃, closure E ⊆ un K₁ C₂ ∪ E

/-- See the head of the file. -/
inductive Matched (K₁ : Set X) : Set (Set X) → Set (Set X) → Set (Set X) → Prop
  | base (A : Set (Set X)) : Matched K₁ A ∅ A
  | step {A B N : Set (Set X)} {f E : Set X} {Ψ : (Fin 3 → ℝ) → X} : Matched K₁ A B N → f ∉ A → E ∉ B →
      AttachedCell (un K₁ (insert f A)) (un K₁ (insert f A) ∪ E) Ψ → Ψ '' ball 0 1 = E → FreeFace f Ψ →
      Matched K₁ (insert f A) (insert E B) N

namespace Matched

variable {K₁ : Set X} {A B N : Set (Set X)}

theorem subset (h : Matched K₁ A B N) : N ⊆ A := by
  induction h with
  | base A => exact subset_rfl
  | step _ _ _ _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem eq_of_empty (h : Matched K₁ A ∅ N) : N = A := by
  generalize hB : (∅ : Set (Set X)) = B at h
  cases h with
  | base A => rfl
  | step _ _ _ _ _ _ => exact absurd hB.symm (insert_nonempty _ _).ne_empty

end Matched

namespace Sys

variable [T2Space X] {K₁ : Set X} {C₂ C₃ A B N : Set (Set X)}

omit [T2Space X] in
theorem disj₁₂ (hS : Sys K₁ C₂ C₃) {e : Set X} (he : e ∈ C₂) : Disjoint K₁ e := (hS.cell₂ e he).disjoint

theorem isClosed_un (hS : Sys K₁ C₂ C₃) (hA : A ⊆ C₂) : IsClosed (un K₁ A) := by
  have e : un K₁ A = K₁ ∪ ⋃ a ∈ A, (K₁ ∪ a) := by
    ext x
    simp only [mem_un, mem_union, mem_iUnion]
    constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, Or.inr h⟩
    · rintro (h | ⟨a, ha, h | h⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, h⟩
  rw [e]
  refine hS.closed.union ((hS.finite.subset hA).isClosed_biUnion fun a ha => ?_)
  obtain ⟨Φ, -, h⟩ := hS.cell₂ a (hA ha)
  exact h.isClosed_union

omit [T2Space X] in
theorem disjoint_un₃ (hS : Sys K₁ C₂ C₃) (hA : A ⊆ C₂) (hB : B ⊆ C₃) {E : Set X} (hE : E ∈ C₃) (hEB : E ∉ B) :
    Disjoint (un K₁ (A ∪ B)) E := by
  refine disjoint_un (hS.disj₁₃ E hE) ?_
  rintro e (he | he)
  · exact hS.disj₂₃ e (hA he) E hE
  · exact hS.disj₃ e (hB he) E hE fun h => hEB (h ▸ he)

omit [T2Space X] in
theorem disjoint_un₂ (hS : Sys K₁ C₂ C₃) (hA : A ⊆ C₂) (hB : B ⊆ C₃) {f : Set X} (hf : f ∈ C₂) (hfA : f ∉ A) :
    Disjoint (un K₁ (A ∪ B)) f := by
  refine disjoint_un (hS.disj₁₂ hf) ?_
  rintro e (he | he)
  · exact hS.disj₂ e (hA he) f hf fun h => hfA (h ▸ he)
  · exact (hS.disj₂₃ f hf e (hB he)).symm

theorem isClosed_un₃ (hS : Sys K₁ C₂ C₃) (h : Matched K₁ A B N) (hA : A ⊆ C₂) :
    IsClosed (un K₁ (A ∪ B)) := by
  induction h with
  | base A => rw [union_empty]; exact hS.isClosed_un hA
  | @step A B N f E Ψ h hf hE hΨ hE' hF ih =>
    have e : un K₁ (insert f A ∪ insert E B) = un K₁ (A ∪ B) ∪ (un K₁ (insert f A) ∪ E) := by
      ext x
      simp only [mem_un, mem_union, mem_insert_iff]
      grind
    rw [e]
    exact (ih ((subset_insert _ _).trans hA)).union hΨ.isClosed_union

end Sys

/-! ### Combinatorics of matchings -/

namespace Matched

variable [T2Space X] {K₁ K₁' : Set X} {C₂ C₃ C₂' C₃' A B N : Set (Set X)}

/-- Change of the set `K₁`. -/
theorem rebase (h : Matched K₁ A B N) (hS' : Sys K₁' C₂ C₃) (hA : A ⊆ C₂) (hB : B ⊆ C₃)
    (hs : ∀ E ∈ B, ∀ A' ⊆ C₂, closure E ∩ un K₁ A' ⊆ un K₁' A') : Matched K₁' A B N := by
  induction h with
  | base A => exact .base A
  | @step A B N f E Ψ h hf hE hΨ hE' hF ih =>
    refine (ih ((subset_insert _ _).trans hA) ((subset_insert _ _).trans hB)
      fun E' hE' => hs E' (mem_insert_of_mem _ hE')).step hf hE ?_ hE' hF
    refine hΨ.rebase hE' (hS'.isClosed_un hA) ?_ (hs E (mem_insert _ _) _ hA)
    simpa using hS'.disjoint_un₃ (B := ∅) hA (empty_subset _) (hB (mem_insert _ _)) (notMem_empty _)

/-- An additional `2`-cell. -/
theorem insert₂ (h : Matched K₁ A B N) (hS : Sys K₁ C₂ C₃) (hB : B ⊆ C₃) {f' : Set X}
    (hA : insert f' A ⊆ C₂) (hf' : f' ∉ A) : Matched K₁ (insert f' A) B (insert f' N) := by
  induction h with
  | base A => exact .base _
  | @step A B N f E Ψ h hf hE hΨ hE' hF ih =>
    have hff : f' ≠ f := fun e => hf' (e ▸ mem_insert _ _)
    have h1 := ih ((subset_insert _ _).trans hB) ((insert_subset_insert (subset_insert _ _)).trans hA)
      fun h => hf' (mem_insert_of_mem _ h)
    rw [insert_comm]
    refine h1.step ?_ hE ?_ hE' hF
    · rintro (h | h)
      · exact hff h.symm
      · exact hf h
    · rw [insert_comm]
      refine hΨ.rebase hE' (hS.isClosed_un hA) ?_ fun x hx => un_mono subset_rfl (subset_insert _ _) hx.2
      simpa using hS.disjoint_un₃ (B := ∅) hA (empty_subset _) (hB (mem_insert _ _)) (notMem_empty _)

omit [T2Space X] in
theorem diff_aux {f' E : Set X} (hav : Disjoint (closure E) f') :
    closure E ∩ un K₁ A ⊆ un K₁ (A \ {f'}) := by
  rintro x ⟨hx, h | ⟨e, he, hxe⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, ⟨he, fun h => disjoint_left.1 hav hx (h ▸ hxe)⟩, hxe⟩

/-- A `2`-cell which meets the boundary of no `3`-cell is not matched, and can be removed. -/
theorem erase₂ (h : Matched K₁ A B N) (hS : Sys K₁ C₂ C₃) (hA : A ⊆ C₂) (hB : B ⊆ C₃) {f' : Set X}
    (hf' : f' ∈ A) (hav : ∀ E ∈ B, Disjoint (closure E) f') : f' ∈ N ∧ Matched K₁ (A \ {f'}) B (N \ {f'}) := by
  induction h with
  | base A => exact ⟨hf', .base _⟩
  | @step A B N f E Ψ h hf hE hΨ hE' hF ih =>
    have hav' := hav E (mem_insert _ _)
    have hff : f ≠ f' := by
      rintro rfl
      obtain ⟨x, hx⟩ := (hS.cell₂ f (hA hf')).nonempty
      exact disjoint_left.1 hav' (freeFace_subset hF hΨ hE' hx) hx
    obtain ⟨h1, h2⟩ := ih ((subset_insert _ _).trans hA) ((subset_insert _ _).trans hB)
      (hf'.resolve_left hff.symm) fun E' hE' => hav E' (mem_insert_of_mem _ hE')
    refine ⟨h1, ?_⟩
    have e : insert f A \ {f'} = insert f (A \ {f'}) := (insert_sdiff_singleton_comm hff A).symm
    rw [e]
    refine h2.step (fun h => hf h.1) hE ?_ hE' hF
    rw [← e]
    refine hΨ.rebase hE' (hS.isClosed_un (sdiff_subset.trans hA)) ?_ (diff_aux hav')
    simpa using hS.disjoint_un₃ (B := ∅) (sdiff_subset.trans hA) (empty_subset _) (hB (mem_insert _ _))
      (notMem_empty _)

/-- **Removal of a `3`-cell `E` together with a `2`-cell `f'` which meets the boundary of no other `3`-cell.** Either `E` is
matched with `f'`, or `f'` is not matched, `E` is matched with another cell `f`, and after the removal `f` is a remaining
cell instead of `f'`. -/
theorem remove (h : Matched K₁ A B N) (hS : Sys K₁ C₂ C₃) (hA : A ⊆ C₂) (hB : B ⊆ C₃) {f' E' : Set X}
    (hf' : f' ∈ A) (hE'B : E' ∈ B) (hav : ∀ E ∈ B, E ≠ E' → Disjoint (closure E) f') :
    Matched K₁ (A \ {f'}) (B \ {E'}) N ∨
    ∃ (f : Set X) (A₀ B₀ : Set (Set X)) (Ψ : (Fin 3 → ℝ) → X), f' ∈ N ∧ f ∈ A ∧ f ∉ N ∧ f ≠ f' ∧
      Matched K₁ (A \ {f'}) (B \ {E'}) (insert f (N \ {f'})) ∧ Matched K₁ A₀ B₀ (N \ {f'}) ∧ A₀ ⊆ A ∧ B₀ ⊆ B ∧
      f' ∉ A₀ ∧ f ∉ A₀ ∧ E' ∉ B₀ ∧
      AttachedCell (un K₁ (insert f (insert f' A₀))) (un K₁ (insert f (insert f' A₀)) ∪ E') Ψ ∧
      Ψ '' ball 0 1 = E' ∧ FreeFace f Ψ := by
  induction h with
  | base A => exact absurd hE'B (notMem_empty _)
  | @step A B N f E Ψ h hf hE hΨ hE' hF ih =>
    have hA' := (subset_insert f A).trans hA
    have hB' := (subset_insert E B).trans hB
    by_cases hEE : E = E'
    · subst hEE
      have eB : insert E B \ {E} = B := by simp [hE]
      rw [eB]
      by_cases hff : f = f'
      · subst hff
        left
        have eA : insert f A \ {f} = A := by simp [hf]
        rwa [eA]
      · right
        have hf'A : f' ∈ A := hf'.resolve_left fun h => hff h.symm
        obtain ⟨h1, h2⟩ := h.erase₂ hS hA' hB' hf'A fun E₁ hE₁ =>
          hav E₁ (mem_insert_of_mem _ hE₁) fun e => hE (e ▸ hE₁)
        have eA : insert f' (A \ {f'}) = A := by simp [hf'A]
        have e : insert f A \ {f'} = insert f (A \ {f'}) := (insert_sdiff_singleton_comm hff A).symm
        refine ⟨f, A \ {f'}, B, Ψ, h1, mem_insert _ _, fun h' => hf (h.subset h'), hff, ?_, h2,
          sdiff_subset.trans (subset_insert _ _), subset_insert _ _, fun h => h.2 rfl, fun h => hf h.1, hE, ?_, hE', hF⟩
        · rw [e]
          exact h2.insert₂ hS hB' (e ▸ sdiff_subset.trans hA) fun h => hf h.1
        · rw [eA]
          exact hΨ
    · have hav' := hav E (mem_insert _ _) hEE
      have hff : f ≠ f' := by
        rintro rfl
        obtain ⟨x, hx⟩ := (hS.cell₂ f (hA hf')).nonempty
        exact disjoint_left.1 hav' (freeFace_subset hF hΨ hE' hx) hx
      have e : insert f A \ {f'} = insert f (A \ {f'}) := (insert_sdiff_singleton_comm hff A).symm
      have e' : insert E B \ {E'} = insert E (B \ {E'}) := (insert_sdiff_singleton_comm hEE B).symm
      have hstep : ∀ N', Matched K₁ (A \ {f'}) (B \ {E'}) N' →
          Matched K₁ (insert f A \ {f'}) (insert E B \ {E'}) N' := by
        intro N' hN'
        rw [e, e']
        refine hN'.step (fun h => hf h.1) (fun h => hE h.1) ?_ hE' hF
        rw [← e]
        refine hΨ.rebase hE' (hS.isClosed_un (sdiff_subset.trans hA)) ?_ (diff_aux hav')
        simpa using hS.disjoint_un₃ (B := ∅) (sdiff_subset.trans hA) (empty_subset _) (hB (mem_insert _ _))
          (notMem_empty _)
      rcases ih hA' hB' (hf'.resolve_left hff.symm) (hE'B.resolve_left fun h => hEE h.symm)
        fun E₁ hE₁ => hav E₁ (mem_insert_of_mem _ hE₁) with h1 | ⟨g, A₀, B₀, Ψ', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      · exact Or.inl (hstep _ h1)
      · exact Or.inr ⟨g, A₀, B₀, Ψ', a1, mem_insert_of_mem _ a2, a3, a4, hstep _ a5, a6,
          a7.trans (subset_insert _ _), a8.trans (subset_insert _ _), a9⟩

end Matched

end RelativeAC.Top
