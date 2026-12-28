/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.TheoremB

/-!
# `𝒢` does not satisfy the generalized Andrews–Curtis conjecture

A. V. Borovik, A. Lubotzky and A. G. Myasnikov, *The finitary Andrews–Curtis conjecture* (arXiv:1103.1295, p. 4):

> We say that a group `G` satisfies the generalised Andrews–Curtis conjecture if for any `k ≥ max{d_G(G), 2}` tuples
> `U, V ∈ N_k(G)` are AC-equivalent in `G` if and only if their images are AC-equivalent in the abelianisation `Ab(G)`.
>
> Problem: Find a group `G` which does not satisfy the generalised Andrews–Curtis conjecture.

Here `N_k(G)` is the set of `k`-tuples which generate `G` as a normal subgroup, and `d_G(G)` is the least `k` for which
it is not empty. This is not their "relativised" conjecture, which concerns finite groups with operators.
-/

open Function

namespace RelativeAC

/-- `d_G(G)`: the least number of elements which generate `G` as a normal subgroup. (If there is no finite number,
the value is `0`; then no tuple normally generates, and `GeneralizedAC G` holds trivially.) -/
noncomputable def normalRank (G : Type*) [Group G] : ℕ :=
  sInf { n | ∃ w : Fin n → G, NormallyGenerates w }

/-- `G` satisfies the generalized Andrews–Curtis conjecture of Borovik, Lubotzky and Myasnikov. -/
def GeneralizedAC (G : Type*) [Group G] : Prop :=
  ∀ k : ℕ, max (normalRank G) 2 ≤ k → ∀ U V : Fin k → G, NormallyGenerates U → NormallyGenerates V →
    (ACEquivalent U V ↔
      ACEquivalent (fun i => Group.Abelianization.of (U i)) (fun i => Group.Abelianization.of (V i)))

theorem stab_update (k : ℕ) (w : Fin 2 → 𝒢) (i : Fin 2) (x : 𝒢) :
    stab k (update w i x) = update (stab k w) (Sum.inl i) (incl k x) := by
  funext l
  rcases l with l | l
  · by_cases h : l = i
    · subst h
      simp [stab]
    · have h' : (Sum.inl l : Fin 2 ⊕ Fin k) ≠ Sum.inl i := fun e => h (Sum.inl.inj e)
      simp [stab, h]
  · simp [stab]

/-- Equivalent pairs stay equivalent after stabilization. -/
theorem ACEquivalent.stab {w w' : Fin 2 → 𝒢} (h : ACEquivalent w w') (k : ℕ) :
    ACEquivalent (stab k w) (stab k w') := by
  induction h with
  | rel _ _ h =>
    refine .rel _ _ ?_
    cases h with
    | inv i =>
      rw [stab_update, map_inv]
      exact .inv _ (Sum.inl i)
    | mul i j hj =>
      rw [stab_update, map_mul]
      exact .mul _ (Sum.inl i) (Sum.inl j) fun e => hj (Sum.inl.inj e)
    | conj i g =>
      rw [stab_update, map_mul, map_mul, map_inv]
      exact .conj _ (Sum.inl i) (incl k g)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- **The group `𝒢` does not satisfy the generalized Andrews–Curtis conjecture.** -/
theorem not_generalizedAC : ¬ GeneralizedAC 𝒢 := by
  obtain ⟨⟨h1, h2⟩, hab, hne⟩ := theoremB
  intro h
  have hr : normalRank 𝒢 ≤ 2 := Nat.sInf_le ⟨P₁, h1⟩
  have h3 : ACEquivalent P₁ P₂ := (h 2 (max_le hr le_rfl) P₁ P₂ h1 h2).2 hab
  exact hne 0 (MulEquiv.refl _) (fun _ => rfl) (h3.stab 0)

end RelativeAC
