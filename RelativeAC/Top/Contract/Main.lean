/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Contract.Words
import RelativeAC.Top.Example
import RelativeAC.Abelian
import RelativeAC.NormalGen
import Mathlib.Tactic.FinCases

/-!
# Theorem A: the complexes are contractible

`contractible_XEx₁`, `contractible_XEx₂`. The complex `X₁` is a wedge of four circles with cells along the words
`Ub⁻¹, U'd⁻¹, abc⁻¹, bd⁻¹`, where `U = U(a,b)`, `U' = U(c,d)`. Each word may be changed modulo the others:

* `U'd⁻¹` to `U`, since `c = ab`, `d = b` give `U'd⁻¹ = U(ab,b)b⁻¹ = U`;
* `Ub⁻¹` to `b⁻¹`; then `U` to `a`, since `U(a,1) = a`; then `abc⁻¹` to `c⁻¹` and `bd⁻¹` to `d⁻¹`.

The words of `X₂` are `Ub⁻¹, U'd⁻¹, b, d`, and the first two may be changed to `a`, `c`. The wedge with a disc on every
circle is contractible.
-/

open TauCeti Set

namespace RelativeAC

open Gen _root_.RelativeAC.Top.Contract

/-- The two relators. -/
def relWord : Fin 2 → FreeGroup Gen := ![wordU a.w b.w * b.w⁻¹, wordU c.w d.w * d.w⁻¹]

theorem relWord_injective : Function.Injective relWord := by
  let f : FreeGroup Gen →* Multiplicative ℤ :=
    FreeGroup.lift fun s => match s with
      | a => Multiplicative.ofAdd 1
      | _ => 1
  have h0 : f (relWord 0) = Multiplicative.ofAdd 1 := by
    change f (wordU a.w b.w * b.w⁻¹) = _
    rw [map_mul, map_inv, map_wordU, wordU_comm]
    simp [f, Gen.w]
  have h1 : f (relWord 1) = 1 := by
    change f (wordU c.w d.w * d.w⁻¹) = _
    rw [map_mul, map_inv, map_wordU, wordU_comm]
    simp [f, Gen.w]
  have h : relWord 0 ≠ relWord 1 := fun h => by
    have := h0.symm.trans ((congrArg f h).trans h1)
    exact absurd (congrArg Multiplicative.toAdd this) (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [rfl, (h hij).elim, (h hij.symm).elim, rfl]

theorem range_relWord : range relWord = relators := by
  ext g
  simp only [mem_range, Fin.exists_fin_two, relWord, relators, mem_insert_iff, mem_singleton_iff, eq_comm (b := g)]
  rfl

/-- The relators, numbered. -/
noncomputable def relEquiv : Fin 2 ≃ relators :=
  (Equiv.ofInjective relWord relWord_injective).trans (Set.equivOfEq range_relWord)

/-- `XEx w` is contractible if the complex with one vertex, an edge for each generator, and `2`-cells along the two
relators, `w 0` and `w 1` is contractible. -/
theorem contractible_XEx (w : Fin 2 → FreeGroup Gen)
    (h : ContractibleSpace (WordCx ![relWord 0, relWord 1, w 0, w 1])) : ContractibleSpace (XEx w).carrier := by
  refine contractible_iterated (fun r : relators => PresentationComplex.attachingLoop r.val)
    (fun i => PresentationComplex.attachingLoop (w i)) ?_
  let e : Fin 4 ≃ relators ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm.trans (relEquiv.sumCongr (Equiv.refl _))
  refine contractible_of_equiv _ e ?_
  have he : (fun k => Sum.elim (fun r : relators => PresentationComplex.attachingLoop r.val)
      (fun i => PresentationComplex.attachingLoop (w i)) (e k)) =
      fun k => PresentationComplex.attachingLoop (![relWord 0, relWord 1, w 0, w 1] k) := by
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact h

/-- If the words are the letters, in some order, the complex is contractible. -/
theorem contractible_letters (v : Fin 4 → FreeGroup Gen) (s : Fin 4 → Gen) (r : Gen → Fin 4) (h₁ : ∀ i, r (s i) = i)
    (h₂ : ∀ g, s (r g) = g) (h : ∀ i, v i = (s i).w) : ContractibleSpace (WordCx v) := by
  obtain rfl : v = fun i => (s i).w := funext h
  exact contractible_of_gens ⟨s, r, h₁, h₂⟩

theorem contractible_XEx₂ : ContractibleSpace (XEx words₂).carrier := by
  refine contractible_XEx _ ?_
  change ContractibleSpace (WordCx ![wordU a.w b.w * b.w⁻¹, wordU c.w d.w * d.w⁻¹, b.w, d.w])
  refine contractible_words _ 0 a.w (fun H _ f hf => ?_) ?_
  · have hb : f b.w = 1 := hf 2 (by decide)
    change f (wordU a.w b.w * b.w⁻¹) = f a.w
    rw [map_mul, map_inv, map_wordU, hb, wordU_one, inv_one, mul_one]
  refine contractible_words _ 1 c.w (fun H _ f hf => ?_) ?_
  · have hd : f d.w = 1 := hf 3 (by decide)
    change f (wordU c.w d.w * d.w⁻¹) = f c.w
    rw [map_mul, map_inv, map_wordU, hd, wordU_one, inv_one, mul_one]
  refine contractible_letters _ ![a, c, b, d] (fun g => match g with | a => 0 | b => 2 | c => 1 | d => 3)
    (by decide) (by rintro (_ | _ | _ | _) <;> rfl) fun i => ?_
  fin_cases i <;> rfl

theorem contractible_XEx₁ : ContractibleSpace (XEx words₁).carrier := by
  refine contractible_XEx _ ?_
  change ContractibleSpace
    (WordCx ![wordU a.w b.w * b.w⁻¹, wordU c.w d.w * d.w⁻¹, a.w * b.w * c.w⁻¹, b.w * d.w⁻¹])
  refine contractible_words _ 1 (wordU a.w b.w) (fun H _ f hf => ?_) ?_
  · have hc : f (a.w * b.w * c.w⁻¹) = 1 := hf 2 (by decide)
    have hd : f (b.w * d.w⁻¹) = 1 := hf 3 (by decide)
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at hc
    rw [map_mul, map_inv, mul_inv_eq_one] at hd
    change f (wordU c.w d.w * d.w⁻¹) = f (wordU a.w b.w)
    rw [map_mul, map_inv, map_wordU, map_wordU, ← hc, ← hd, wordU_mul, mul_inv_cancel_right]
  refine contractible_words _ 0 b.w⁻¹ (fun H _ f hf => ?_) ?_
  · have hU : f (wordU a.w b.w) = 1 := hf 1 (by decide)
    change f (wordU a.w b.w * b.w⁻¹) = f b.w⁻¹
    rw [map_mul, hU, one_mul]
  refine contractible_inv _ 0 ?_
  refine contractible_words _ 1 a.w (fun H _ f hf => ?_) ?_
  · have hb : f (b.w⁻¹)⁻¹ = 1 := hf 0 (by decide)
    rw [inv_inv] at hb
    change f (wordU a.w b.w) = f a.w
    rw [map_wordU, hb, wordU_one]
  refine contractible_words _ 2 c.w⁻¹ (fun H _ f hf => ?_) ?_
  · have hb : f (b.w⁻¹)⁻¹ = 1 := hf 0 (by decide)
    have ha : f a.w = 1 := hf 1 (by decide)
    rw [inv_inv] at hb
    change f (a.w * b.w * c.w⁻¹) = f c.w⁻¹
    rw [map_mul, map_mul, ha, hb, one_mul, one_mul]
  refine contractible_inv _ 2 ?_
  refine contractible_words _ 3 d.w⁻¹ (fun H _ f hf => ?_) ?_
  · have hb : f (b.w⁻¹)⁻¹ = 1 := hf 0 (by decide)
    rw [inv_inv] at hb
    change f (b.w * d.w⁻¹) = f d.w⁻¹
    rw [map_mul, hb, one_mul]
  refine contractible_inv _ 3 ?_
  refine contractible_letters _ ![b, a, c, d] (fun g => match g with | a => 1 | b => 0 | c => 2 | d => 3)
    (by decide) (by rintro (_ | _ | _ | _) <;> rfl) fun i => ?_
  fin_cases i
  · exact inv_inv b.w
  · rfl
  · exact inv_inv c.w
  · exact inv_inv d.w

end RelativeAC
