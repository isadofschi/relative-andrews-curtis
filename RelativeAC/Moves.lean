/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Statement
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Function.Basic

/-!
# Generalities on Andrews–Curtis moves in an arbitrary group

* moves are reversible (`ACMove.reverse`);
* a property of tuples which is preserved by single moves is an invariant of `ACEquivalent`
  (`ACEquivalent.iff_of_move`);
* normal generation: invariance under moves, isomorphisms and stabilization.
-/

namespace RelativeAC

open Function

section General

variable {ι H K : Type*} [DecidableEq ι] [Group H] [Group K]

/-- Case distinction on a move, in a form which leaves the tuples in peace. -/
theorem ACMove.cases' {Q : (ι → H) → (ι → H) → Prop}
    (hinv : ∀ w i, Q w (update w i (w i)⁻¹))
    (hmul : ∀ w i j, j ≠ i → Q w (update w i (w i * w j)))
    (hconj : ∀ w i g, Q w (update w i (g * w i * g⁻¹))) :
    ∀ {w w' : ι → H}, ACMove w w' → Q w w'
  | _, _, .inv w i => hinv w i
  | _, _, .mul w i j h => hmul w i j h
  | _, _, .conj w i g => hconj w i g

/-- Every move is undone by at most three moves. -/
theorem ACMove.reverse {w w' : ι → H} (h : ACMove w w') : Relation.ReflTransGen ACMove w' w := by
  refine ACMove.cases' (Q := fun w w' => Relation.ReflTransGen ACMove w' w) ?_ ?_ ?_ h
  · intro w i
    have h1 := ACMove.inv (update w i (w i)⁻¹) i
    have e : update (update w i (w i)⁻¹) i ((update w i (w i)⁻¹) i)⁻¹ = w := by
      rw [update_self, update_idem, inv_inv, update_eq_self]
    rw [e] at h1
    exact Relation.ReflTransGen.single h1
  · intro w i j hij
    -- `wᵢwⱼ, wⱼ ⟶ wᵢwⱼ, wⱼ⁻¹ ⟶ wᵢ, wⱼ⁻¹ ⟶ wᵢ, wⱼ`
    set w1 : ι → H := update w i (w i * w j) with hw1
    set w2 : ι → H := update w1 j (w1 j)⁻¹ with hw2
    set w3 : ι → H := update w2 i (w2 i * w2 j) with hw3
    have h1 : ACMove w1 w2 := ACMove.inv w1 j
    have h2 : ACMove w2 w3 := ACMove.mul w2 i j hij
    have h3 : ACMove w3 (update w3 j (w3 j)⁻¹) := ACMove.inv w3 j
    have hji : i ≠ j := fun h => hij h.symm
    have e1j : w1 j = w j := by rw [hw1, update_of_ne hij]
    have e1i : w1 i = w i * w j := by rw [hw1, update_self]
    have e2j : w2 j = (w j)⁻¹ := by rw [hw2, update_self, e1j]
    have e2i : w2 i = w i * w j := by rw [hw2, update_of_ne hji, e1i]
    have e3i : w3 i = w i := by rw [hw3, update_self, e2i, e2j, mul_inv_cancel_right]
    have e3j : w3 j = (w j)⁻¹ := by rw [hw3, update_of_ne hij, e2j]
    have e : update w3 j (w3 j)⁻¹ = w := by
      funext l
      by_cases hlj : l = j
      · rw [hlj, update_self, e3j, inv_inv]
      · rw [update_of_ne hlj]
        by_cases hli : l = i
        · rw [hli]
          exact e3i
        · rw [hw3, update_of_ne hli, hw2, update_of_ne hlj, hw1, update_of_ne hli]
    rw [e] at h3
    exact ((Relation.ReflTransGen.single h1).tail h2).tail h3
  · intro w i g
    have h1 := ACMove.conj (update w i (g * w i * g⁻¹)) i g⁻¹
    have e : update (update w i (g * w i * g⁻¹)) i
        (g⁻¹ * (update w i (g * w i * g⁻¹)) i * g⁻¹⁻¹) = w := by
      have e' : g⁻¹ * (g * w i * g⁻¹) * g⁻¹⁻¹ = w i := by
        rw [inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      rw [update_self, update_idem, e', update_eq_self]
    rw [e] at h1
    exact Relation.ReflTransGen.single h1

/-- A property preserved by single moves is preserved by sequences of moves. -/
theorem of_reflTransGen {S : (ι → H) → Prop} (hS : ∀ w w', ACMove w w' → S w → S w')
    {w w' : ι → H} (h : Relation.ReflTransGen ACMove w w') : S w → S w' := by
  induction h with
  | refl => exact id
  | tail _ hstep ih => exact fun hw => hS _ _ hstep (ih hw)

/-- **Invariance principle.** A property which is preserved by single moves is an invariant of
equivalence. -/
theorem ACEquivalent.iff_of_move {S : (ι → H) → Prop} (hS : ∀ w w', ACMove w w' → S w → S w')
    {w w' : ι → H} (h : ACEquivalent w w') : S w ↔ S w' := by
  unfold ACEquivalent at h
  induction h with
  | rel x y hxy => exact ⟨hS x y hxy, of_reflTransGen hS hxy.reverse⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Normal generation -/

/-- The entries of the new tuple lie in the normal closure of the old one. -/
theorem ACMove.mem_normalClosure {w w' : ι → H} (h : ACMove w w') (l : ι) :
    w' l ∈ Subgroup.normalClosure (Set.range w) := by
  refine ACMove.cases' (Q := fun w w' => w' l ∈ Subgroup.normalClosure (Set.range w)) ?_ ?_ ?_ h
  · intro w i
    have hw : ∀ m, w m ∈ Subgroup.normalClosure (Set.range w) := fun m =>
      Subgroup.subset_normalClosure ⟨m, rfl⟩
    by_cases hl : l = i
    · rw [hl, update_self]
      exact Subgroup.inv_mem _ (hw i)
    · rw [update_of_ne hl]
      exact hw l
  · intro w i j _
    have hw : ∀ m, w m ∈ Subgroup.normalClosure (Set.range w) := fun m =>
      Subgroup.subset_normalClosure ⟨m, rfl⟩
    by_cases hl : l = i
    · rw [hl, update_self]
      exact Subgroup.mul_mem _ (hw i) (hw j)
    · rw [update_of_ne hl]
      exact hw l
  · intro w i g
    have hw : ∀ m, w m ∈ Subgroup.normalClosure (Set.range w) := fun m =>
      Subgroup.subset_normalClosure ⟨m, rfl⟩
    by_cases hl : l = i
    · rw [hl, update_self]
      exact Subgroup.normalClosure_normal.conj_mem _ (hw i) g
    · rw [update_of_ne hl]
      exact hw l

/-- One move: if the new tuple normally generates, so does the old one. -/
theorem NormallyGenerates.of_move {w w' : ι → H} (h : ACMove w w') (hw' : NormallyGenerates w') :
    NormallyGenerates w := by
  have hle : Subgroup.normalClosure (Set.range w') ≤ Subgroup.normalClosure (Set.range w) := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨l, rfl⟩
    exact h.mem_normalClosure l
  unfold NormallyGenerates at hw' ⊢
  rw [hw'] at hle
  exact top_le_iff.1 hle

/-- One move: if the old tuple normally generates, so does the new one. -/
theorem NormallyGenerates.move {w w' : ι → H} (h : ACMove w w') (hw : NormallyGenerates w) :
    NormallyGenerates w' := by
  have key : ∀ {x y : ι → H}, Relation.ReflTransGen ACMove x y →
      NormallyGenerates y → NormallyGenerates x := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | tail _ hstep ih => exact fun hy => ih (NormallyGenerates.of_move hstep hy)
  exact key h.reverse hw

omit [DecidableEq ι] in
/-- Normal generation is preserved by surjective homomorphisms. -/
theorem NormallyGenerates.map {w : ι → H} (hw : NormallyGenerates w) (f : H →* K)
    (hf : Function.Surjective f) : NormallyGenerates (fun i => f (w i)) := by
  have h1 : Set.range (fun i => f (w i)) = f '' Set.range w := Set.range_comp f w
  unfold NormallyGenerates at hw ⊢
  rw [h1, ← Subgroup.map_normalClosure (Set.range w) f hf, hw, Subgroup.map_top_of_surjective f hf]

omit [DecidableEq ι] in
/-- A homomorphism which kills a normally generating tuple is trivial. -/
theorem NormallyGenerates.eq_one {w : ι → H} (hw : NormallyGenerates w) (f : H →* K)
    (hf : ∀ i, f (w i) = 1) (x : H) : f x = 1 := by
  have hle : Subgroup.normalClosure (Set.range w) ≤ f.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact MonoidHom.mem_ker.2 (hf i)
  unfold NormallyGenerates at hw
  rw [hw] at hle
  exact MonoidHom.mem_ker.1 (hle (Subgroup.mem_top x))

end General

/-! ### Stabilization -/

/-- If `P` normally generates `𝒢`, then `(P, t₁, …, t_k)` normally generates `𝒢 ∗ F_k`. -/
theorem normallyGenerates_stab {P : Fin 2 → 𝒢} (hP : NormallyGenerates P) (k : ℕ) :
    NormallyGenerates (stab k P) := by
  set N : Subgroup (GF k) := Subgroup.normalClosure (Set.range (stab k P)) with hN
  have h1 : MonoidHom.range (incl k) ≤ N := by
    have h2 : (Subgroup.normalClosure (Set.range P)).map (incl k) ≤ N := by
      refine (Subgroup.map_normalClosure_le (Set.range P) (incl k)).trans ?_
      refine Subgroup.normalClosure_mono ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    unfold NormallyGenerates at hP
    rw [hP] at h2
    rw [MonoidHom.range_eq_map]
    exact h2
  have h3 : MonoidHom.range (Monoid.Coprod.inr : FreeGroup (Fin k) →* GF k) ≤ N := by
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of (Fin k), Subgroup.map_le_iff_le_comap,
      Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    show (Monoid.Coprod.inr (FreeGroup.of j) : GF k) ∈ N
    rw [hN]
    exact Subgroup.subset_normalClosure ⟨Sum.inr j, rfl⟩
  have h4 : (⊤ : Subgroup (GF k)) ≤ N := by
    rw [← Monoid.Coprod.range_inl_sup_range_inr]
    exact sup_le h1 h3
  exact top_le_iff.1 h4

/-- The same after an automorphism. -/
theorem NormallyGenerates.equiv {k : ℕ} {w : Fin 2 ⊕ Fin k → GF k} (hw : NormallyGenerates w)
    (φ : GF k ≃* GF k) : NormallyGenerates (fun i => φ (w i)) :=
  hw.map φ.toMonoidHom φ.surjective

end RelativeAC
