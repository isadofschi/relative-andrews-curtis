/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Statement
import Mathlib.Tactic.FinCases

/-!
# The images of `P₁` and `P₂` in the abelianization are equivalent

* `relations_gen`: the four letters satisfy the defining relations.
* `sameAbelianImage`: in an abelian group `U(x,y) = x`, so `a = b` and `c = d` in `𝒢^ab`, and
  `(2b - d, b - d) → (b, b - d) → (b, -d) → (b, d)` by moves.
-/

open Function

namespace RelativeAC

/-- The defining relations of `𝒢`, for four elements of a group. -/
structure Relations {H : Type*} [Group H] (a b c d : H) : Prop where
  ab : wordU a b = b
  cd : wordU c d = d

theorem map_wordU {H K : Type*} [Group H] [Group K] (f : H →* K) (x y : H) :
    f (wordU x y) = wordU (f x) (f y) := by
  simp only [wordU, map_mul, map_inv]

/-- The four generators of `𝒢` satisfy the defining relations. -/
theorem relations_gen : Relations Gen.a.g Gen.b.g Gen.c.g Gen.d.g where
  ab := by
    have h := PresentedGroup.one_of_mem (rels := relators)
      (x := wordU Gen.a.w Gen.b.w * Gen.b.w⁻¹) (by simp [relators])
    rw [map_mul, map_inv, map_wordU] at h
    exact mul_inv_eq_one.1 h
  cd := by
    have h := PresentedGroup.one_of_mem (rels := relators)
      (x := wordU Gen.c.w Gen.d.w * Gen.d.w⁻¹) (by simp [relators])
    rw [map_mul, map_inv, map_wordU] at h
    exact mul_inv_eq_one.1 h

/-- Relations are preserved by homomorphisms. -/
theorem Relations.map {H K : Type*} [Group H] [Group K] {a b c d : H}
    (h : Relations a b c d) (f : H →* K) : Relations (f a) (f b) (f c) (f d) where
  ab := by rw [← map_wordU, h.ab]
  cd := by rw [← map_wordU, h.cd]

/-- In a commutative group, `U(x,y) = x`. -/
theorem wordU_comm {A : Type*} [CommGroup A] (x y : A) : wordU x y = x := by
  have h : wordU x y = x * (x * x⁻¹) * (x * x⁻¹) * (y * y⁻¹) * (y * y⁻¹) := by
    simp only [wordU, mul_comm, mul_left_comm, mul_assoc]
  rw [h, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one, mul_one, mul_one]

theorem acEquivalent_of_comm {A : Type*} [CommGroup A] (b d : A) :
    ACEquivalent ![b * b * d⁻¹, b * d⁻¹] ![b, d] := by
  have h1 : ACEquivalent ![b, d] ![b, d⁻¹] := by
    have h := ACMove.inv ![b, d] 1
    have e : update ![b, d] 1 (![b, d] 1)⁻¹ = ![b, d⁻¹] := by
      funext i
      fin_cases i <;> rfl
    rw [e] at h
    exact .rel _ _ h
  have h2 : ACEquivalent ![b, d⁻¹] ![b, b * d⁻¹] := by
    have h := ACMove.mul ![b, d⁻¹] 1 0 (by decide)
    have e : update ![b, d⁻¹] 1 (![b, d⁻¹] 1 * ![b, d⁻¹] 0) = ![b, b * d⁻¹] := by
      funext i
      fin_cases i
      · rfl
      · exact mul_comm _ _
    rw [e] at h
    exact .rel _ _ h
  have h3 : ACEquivalent ![b, b * d⁻¹] ![b * b * d⁻¹, b * d⁻¹] := by
    have h := ACMove.mul ![b, b * d⁻¹] 0 1 (by decide)
    have e : update ![b, b * d⁻¹] 0 (![b, b * d⁻¹] 0 * ![b, b * d⁻¹] 1) = ![b * b * d⁻¹, b * d⁻¹] := by
      funext i
      fin_cases i
      · exact (mul_assoc _ _ _).symm
      · rfl
    rw [e] at h
    exact .rel _ _ h
  exact .symm _ _ (.trans _ _ _ h1 (.trans _ _ _ h2 h3))

/-- The images of `P₁` and `P₂` in `𝒢^ab` are equivalent. -/
theorem sameAbelianImage : SameAbelianImage := by
  have hr := relations_gen.map (Group.Abelianization.of (G := 𝒢))
  have h1 := hr.ab
  have h2 := hr.cd
  rw [wordU_comm] at h1 h2
  have h := acEquivalent_of_comm (Group.Abelianization.of Gen.b.g) (Group.Abelianization.of Gen.d.g)
  have e1 : (fun i => Group.Abelianization.of (P₁ i)) =
      ![Group.Abelianization.of Gen.b.g * Group.Abelianization.of Gen.b.g * (Group.Abelianization.of Gen.d.g)⁻¹,
        Group.Abelianization.of Gen.b.g * (Group.Abelianization.of Gen.d.g)⁻¹] := by
    funext i
    match i with
    | 0 =>
      show Group.Abelianization.of (Gen.a.g * Gen.b.g * Gen.c.g⁻¹) = _
      rw [map_mul, map_mul, map_inv, h1, h2]
      rfl
    | 1 =>
      show Group.Abelianization.of (Gen.b.g * Gen.d.g⁻¹) = _
      rw [map_mul, map_inv]
      rfl
  have e2 : (fun i => Group.Abelianization.of (P₂ i)) =
      ![Group.Abelianization.of Gen.b.g, Group.Abelianization.of Gen.d.g] := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  unfold SameAbelianImage
  rw [e1, e2]
  exact h

end RelativeAC
