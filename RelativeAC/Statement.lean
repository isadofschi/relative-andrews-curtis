/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Relation

/-!
# The relative Andrews–Curtis conjecture is false, for contractible complexes: statement of Theorem B

This file contains definitions only (and two sanity checks). A reader who accepts the definitions
below as the intended ones needs to look at nothing else in order to know what `TheoremB` says.

* `𝒢 = ⟨a,b | U(a,b) = b⟩ ∗ ⟨c,d | U(c,d) = d⟩`, `U(x,y) = x y x⁻¹ y⁻¹ x y⁻¹ x⁻¹ y x`, given by one presentation on four
  letters. (The presentation of a free product is the union of the presentations, so no `Coprod` is
  needed for `𝒢` itself.)
* `GF k = 𝒢 ∗ F_k`, as `Monoid.Coprod 𝒢 (FreeGroup (Fin k))`. We use a coproduct, and not a presentation
  on `4 + k` letters, because "the automorphism is the identity on `𝒢`" is then literally a statement
  about the inclusion `Monoid.Coprod.inl`, which is injective (`Monoid.Coprod.inl_injective`).
* `ACMove`, `ACEquivalent`: Andrews–Curtis moves on tuples in an arbitrary group.
* `P₁`, `P₂`, `stab k P = (P, t₁, …, t_k)`.
-/

namespace RelativeAC

/-! ### The group `𝒢` -/

/-- The word `U(x,y) = x y x⁻¹ y⁻¹ x y⁻¹ x⁻¹ y x`, for elements of any group. -/
def wordU {H : Type*} [Group H] (x y : H) : H := x * y * x⁻¹ * y⁻¹ * x * y⁻¹ * x⁻¹ * y * x

/-- The four generators of `𝒢`. -/
inductive Gen
  | a | b | c | d
  deriving DecidableEq

/-- A generator as an element of the free group on the four letters. -/
abbrev Gen.w (s : Gen) : FreeGroup Gen := FreeGroup.of s

open Gen in
/-- The defining relators `U(a,b)b⁻¹`, `U(c,d)d⁻¹`. -/
def relators : Set (FreeGroup Gen) :=
  { wordU a.w b.w * b.w⁻¹,
    wordU c.w d.w * d.w⁻¹ }

/-- `𝒢 = ⟨a,b | U(a,b) = b⟩ ∗ ⟨c,d | U(c,d) = d⟩`.
(Each factor is the group of the figure-eight knot; this is not used.) -/
abbrev 𝒢 : Type := PresentedGroup relators

/-- A generator as an element of `𝒢`. -/
abbrev Gen.g (s : Gen) : 𝒢 := PresentedGroup.of s

/-! ### Andrews–Curtis moves in an arbitrary group -/

/-- One Andrews–Curtis move on a tuple `(wᵢ)` of elements of an arbitrary group `H`. The index type
`ι` is arbitrary; no order on it is used. -/
inductive ACMove {ι H : Type*} [DecidableEq ι] [Group H] : (ι → H) → (ι → H) → Prop
  /-- replace `wᵢ` by `wᵢ⁻¹` -/
  | inv (w : ι → H) (i : ι) : ACMove w (Function.update w i (w i)⁻¹)
  /-- replace `wᵢ` by `wᵢ wⱼ`, where `j ≠ i` -/
  | mul (w : ι → H) (i j : ι) (h : j ≠ i) : ACMove w (Function.update w i (w i * w j))
  /-- replace `wᵢ` by `g wᵢ g⁻¹`, where `g` is any element of `H` -/
  | conj (w : ι → H) (i : ι) (g : H) : ACMove w (Function.update w i (g * w i * g⁻¹))

/-- Two tuples are equivalent if a finite sequence of moves and inverse moves joins them. (Inverse
moves are compositions of moves, so allowing them changes nothing. For the negative statement in
`TheoremB` it can only make the statement stronger.) -/
def ACEquivalent {ι H : Type*} [DecidableEq ι] [Group H] (w w' : ι → H) : Prop :=
  Relation.EqvGen ACMove w w'

/-- The tuple `w` normally generates `H`. -/
def NormallyGenerates {ι H : Type*} [Group H] (w : ι → H) : Prop :=
  Subgroup.normalClosure (Set.range w) = ⊤

/-! ### Stabilization -/

/-- `𝒢 ∗ F_k`, where `F_k` is free on `t₁, …, t_k`. -/
abbrev GF (k : ℕ) : Type := Monoid.Coprod 𝒢 (FreeGroup (Fin k))

/-- The group structure, given explicitly: instance search may not solve the universe constraint
`max ?u ?v = 0`. -/
instance instGroupGF (k : ℕ) : Group (GF k) := Monoid.Coprod.instGroup.{0, 0}

/-- The inclusion `𝒢 → 𝒢 ∗ F_k`. -/
abbrev incl (k : ℕ) : 𝒢 →* GF k := Monoid.Coprod.inl

/-- The new free generator `tⱼ` in `𝒢 ∗ F_k`. -/
abbrev t {k : ℕ} (j : Fin k) : GF k := Monoid.Coprod.inr (FreeGroup.of j)

/-- The stabilized tuple `(P, t₁, …, t_k)`. The entries of `P` have the indices `Sum.inl i`, the new
entries have the indices `Sum.inr j`; this avoids arithmetic in `Fin (2 + k)`. -/
def stab (k : ℕ) (P : Fin 2 → 𝒢) : Fin 2 ⊕ Fin k → GF k :=
  Sum.elim (fun i => incl k (P i)) (fun j => t j)

/-! ### The two pairs -/

open Gen in
/-- `P₁ = (abc⁻¹, bd⁻¹)`. -/
def P₁ : Fin 2 → 𝒢 := ![a.g * b.g * c.g⁻¹, b.g * d.g⁻¹]

open Gen in
/-- `P₂ = (b, d)`. -/
def P₂ : Fin 2 → 𝒢 := ![b.g, d.g]

/-! ### Theorem B -/

/-- The pairs normally generate `𝒢`. -/
def BothNormallyGenerate : Prop := NormallyGenerates P₁ ∧ NormallyGenerates P₂

/-- The images of the pairs in `𝒢^ab` are equivalent by moves. (`𝒢^ab = ℤ²`, on `b` and `d`; the images are
`(2b - d, b - d)` and `(b, d)`.) -/
def SameAbelianImage : Prop :=
  ACEquivalent (fun i => Group.Abelianization.of (P₁ i)) (fun i => Group.Abelianization.of (P₂ i))

/-- For every `k ≥ 0` and every automorphism `φ` of `𝒢 ∗ F_k` which is the identity on `𝒢`, the tuples
`(P₁, t₁, …, t_k)` and `φ(P₂, t₁, …, t_k)` are not equivalent in `𝒢 ∗ F_k`. -/
def NeverEquivalent : Prop :=
  ∀ (k : ℕ) (φ : GF k ≃* GF k), (∀ x : 𝒢, φ (incl k x) = incl k x) →
    ¬ ACEquivalent (stab k P₁) (fun i => φ (stab k P₂ i))

/-- **Theorem B.** `P₁` and `P₂` normally generate `𝒢`, have equivalent images in `𝒢^ab`, and stay
inequivalent after any number of stabilizations and any automorphism over `𝒢`. -/
def TheoremB : Prop := BothNormallyGenerate ∧ SameAbelianImage ∧ NeverEquivalent

/-! ### Sanity checks -/

/-- Equivalence is not empty of content: conjugate tuples are equivalent. -/
theorem acEquivalent_conj {ι H : Type*} [DecidableEq ι] [Group H] (w : ι → H) (i : ι) (g : H) :
    ACEquivalent w (Function.update w i (g * w i * g⁻¹)) :=
  Relation.EqvGen.rel _ _ (ACMove.conj w i g)

/-- `𝒢` is really a subgroup of `𝒢 ∗ F_k`. -/
theorem incl_injective (k : ℕ) : Function.Injective (incl k) := Monoid.Coprod.inl_injective

end RelativeAC
