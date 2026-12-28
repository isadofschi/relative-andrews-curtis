/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Moves
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Our Andrews–Curtis moves agree with other formal definitions

`ACMove` and `ACEquivalent` in `Statement.lean` are for tuples in an arbitrary group. For `n`-tuples in the free
group of rank `n` we compare them with two published formal statements of the Andrews–Curtis conjecture.

* `FormalConjectures.Move`, `FormalConjectures.Equivalent`: from google-deepmind/formal-conjectures,
  `FormalConjectures/Wikipedia/AndrewsCurtis.lean` (Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
  They have a further move, the interchange of two entries.
* `SAIR.Step`, `SAIR.Reachable`: from SAIRcompetition/Andrews-Curtis, `competition/tools/lean/AC.lean`
  (Apache-2.0). There `Reachable` is the reflexive transitive
  closure of the moves, without inverse moves.

The definitions are copied, with changed names of namespaces and without the documentation strings. Main results:
`acEquivalent_iff_formalConjectures`, `acEquivalent_iff_sair`. Neither source has a relative version.
-/

open Function

namespace RelativeAC

/-! ### Moves in an arbitrary group -/

section
variable {ι H : Type*} [DecidableEq ι] [Group H]

/-- Finite sequences of moves, without inverse moves. -/
abbrev ACReachable : (ι → H) → (ι → H) → Prop := Relation.ReflTransGen ACMove

theorem ACReachable.of_move {w w' : ι → H} (h : ACMove w w') : ACReachable w w' :=
  Relation.ReflTransGen.single h

theorem ACReachable.symm {w w' : ι → H} (h : ACReachable w w') : ACReachable w' w := by
  induction h with
  | refl => exact .refl
  | tail _ hm ih => exact hm.reverse.trans ih

/-- Allowing inverse moves changes nothing. -/
theorem acEquivalent_iff_reachable {w w' : ι → H} : ACEquivalent w w' ↔ ACReachable w w' := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact .of_move h
    | refl _ => exact .refl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hm ih => exact .trans _ _ _ ih (.rel _ _ hm)

/-- A tuple with two changed entries. -/
def put (w : ι → H) (i j : ι) (x y : H) : ι → H := update (update w i x) j y

omit [Group H] in
theorem put_self {w : ι → H} {i j : ι} : put w i j (w i) (w j) = w := by
  rw [put, update_eq_self, update_eq_self]

theorem put_invR (w : ι → H) {i j : ι} (x y : H) :
    ACReachable (put w i j x y) (put w i j x y⁻¹) := by
  have h := ACMove.inv (put w i j x y) j
  rw [put, update_self, update_idem] at h
  exact .of_move h

theorem put_conjR (w : ι → H) {i j : ι} (x y g : H) :
    ACReachable (put w i j x y) (put w i j x (g * y * g⁻¹)) := by
  have h := ACMove.conj (put w i j x y) j g
  rw [put, update_self, update_idem] at h
  exact .of_move h

theorem put_mulR (w : ι → H) {i j : ι} (hij : i ≠ j) (x y : H) :
    ACReachable (put w i j x y) (put w i j x (y * x)) := by
  have h := ACMove.mul (put w i j x y) j i hij
  rw [put, update_self, update_of_ne hij, update_self, update_idem] at h
  exact .of_move h

theorem put_mulL (w : ι → H) {i j : ι} (hij : i ≠ j) (x y : H) :
    ACReachable (put w i j x y) (put w i j (x * y) y) := by
  have h := ACMove.mul (put w i j x y) i j hij.symm
  rw [put, update_self, update_of_ne hij, update_self, update_comm hij.symm, update_idem] at h
  exact .of_move h

/-- The interchange of two entries is a sequence of moves:
`(x, y) → (xy, y) → (xy, y⁻¹) → (xy, y⁻¹xy) → (xy, y⁻¹x⁻¹y) → (y, y⁻¹x⁻¹y) → (y, x⁻¹) → (y, x)`. -/
theorem reachable_swap (w : ι → H) (i j : ι) : ACReachable w (fun k => w (Equiv.swap i j k)) := by
  by_cases hij : i = j
  · subst hij
    simp only [Equiv.swap_self, Equiv.refl_apply]
    exact .refl
  have hs : (fun k => w (Equiv.swap i j k)) = put w i j (w j) (w i) := by
    funext k
    by_cases hj : k = j
    · subst hj
      rw [put, update_self, Equiv.swap_apply_right]
    · by_cases hi : k = i
      · subst hi
        rw [put, update_of_ne hj, update_self, Equiv.swap_apply_left]
      · rw [put, update_of_ne hj, update_of_ne hi, Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [hs]
  generalize hx : w i = x
  generalize hy : w j = y
  have h0 : ACReachable w (put w i j x y) := by
    rw [← hx, ← hy, put_self]
  have h1 := put_mulL w hij x y
  have h2 := put_invR w (i := i) (j := j) (x * y) y
  have h3 := put_mulR w hij (x * y) y⁻¹
  have h4 := put_invR w (i := i) (j := j) (x * y) (y⁻¹ * (x * y))
  have h5 := put_mulL w hij (x * y) (y⁻¹ * (x * y))⁻¹
  have e5 : x * y * (y⁻¹ * (x * y))⁻¹ = y := by simp [mul_assoc]
  rw [e5] at h5
  have h6 := put_conjR w (i := i) (j := j) y (y⁻¹ * (x * y))⁻¹ y
  have e6 : y * (y⁻¹ * (x * y))⁻¹ * y⁻¹ = x⁻¹ := by simp [mul_assoc]
  rw [e6] at h6
  have h7 := put_invR w (i := i) (j := j) y x⁻¹
  rw [inv_inv] at h7
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))))))

end

/-! ### Formal Conjectures -/

namespace FormalConjectures

abbrev RelatorTuple (n : ℕ) := Fin n → FreeGroup (Fin n)

inductive Move {n : ℕ} : RelatorTuple n → RelatorTuple n → Prop
  | invert (r : RelatorTuple n) (i : Fin n) :
      Move r (Function.update r i (r i)⁻¹)
  | multiply (r : RelatorTuple n) (i j : Fin n) (hij : i ≠ j) :
      Move r (Function.update r i (r i * r j))
  | swap (r : RelatorTuple n) (i j : Fin n) :
      Move r (fun k ↦ r (Equiv.swap i j k))
  | conjugate (r : RelatorTuple n) (i : Fin n) (w : FreeGroup (Fin n)) :
      Move r (Function.update r i (w * r i * w⁻¹))

def Equivalent {n : ℕ} : RelatorTuple n → RelatorTuple n → Prop :=
  Relation.EqvGen Move

end FormalConjectures

/-- On `n`-tuples in the free group of rank `n`, our relation is the one of Formal Conjectures. -/
theorem acEquivalent_iff_formalConjectures {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) :
    ACEquivalent r s ↔ FormalConjectures.Equivalent r s := by
  constructor
  · intro h
    induction h with
    | rel _ _ h =>
      refine .rel _ _ ?_
      cases h with
      | inv i => exact .invert _ i
      | mul i j hj => exact .multiply _ i j hj.symm
      | conj i g => exact .conjugate _ i g
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel _ _ h =>
      cases h with
      | invert i => exact .rel _ _ (.inv _ i)
      | multiply i j hij => exact .rel _ _ (.mul _ i j hij.symm)
      | swap i j => exact acEquivalent_iff_reachable.2 (reachable_swap _ i j)
      | conjugate i g => exact .rel _ _ (.conj _ i g)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ### The SAIR challenge -/

namespace SAIR

abbrev Word (n : ℕ) := FreeGroup (Fin n)

abbrev Relators (n : ℕ) := Fin n → Word n

inductive Step {n : ℕ} : Relators n → Relators n → Prop
  | inv (R : Relators n) (i : Fin n) :
      Step R (Function.update R i (R i)⁻¹)
  | mulRight (R : Relators n) (i j : Fin n) (h : i ≠ j) :
      Step R (Function.update R i (R i * R j))
  | conj (R : Relators n) (i : Fin n) (w : Word n) :
      Step R (Function.update R i (w * R i * w⁻¹))

def Reachable {n : ℕ} : Relators n → Relators n → Prop :=
  Relation.ReflTransGen Step

end SAIR

/-- On `n`-tuples in the free group of rank `n`, our relation is the one of the SAIR challenge. -/
theorem acEquivalent_iff_sair {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) :
    ACEquivalent r s ↔ SAIR.Reachable r s := by
  have h : ∀ a b : Fin n → FreeGroup (Fin n), ACMove a b ↔ SAIR.Step a b := by
    intro a b
    constructor
    · intro h
      cases h with
      | inv i => exact .inv _ i
      | mul i j hj => exact .mulRight _ i j hj.symm
      | conj i g => exact .conj _ i g
    · intro h
      cases h with
      | inv i => exact .inv _ i
      | mulRight i j hij => exact .mul _ i j hij.symm
      | conj i g => exact .conj _ i g
  rw [acEquivalent_iff_reachable]
  constructor
  · exact fun h' => Relation.ReflTransGen.mono (fun a b => (h a b).1) _ _ h'
  · exact fun h' => Relation.ReflTransGen.mono (fun a b => (h a b).2) _ _ h'

end RelativeAC
