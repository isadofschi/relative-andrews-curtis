/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Abelian
import RelativeAC.Moves

/-!
# `P₁` and `P₂` normally generate `𝒢`

In any group `U(ab,b) = U(a,b)·b`. Let `a, b, c, d` satisfy the relations of `𝒢`.

* If `c = ab` and `d = b`, then `U(a,b)·b = U(ab,b) = U(c,d) = d = b`, and `U(a,b) = b`; so `b = 1`, and `a = U(a,1) = 1`.
* If `b = d = 1`, then `a = U(a,1) = 1` and `c = U(c,1) = 1`.
-/

namespace RelativeAC

section ByHand

variable {H : Type*} [Group H] {a b c d : H}

theorem wordU_mul (a b : H) : wordU (a * b) b = wordU a b * b := by
  simp only [wordU, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem wordU_one (a : H) : wordU a 1 = a := by simp [wordU]

theorem eq_one_of_P₁ (hr : Relations a b c d) (h0 : a * b * c⁻¹ = 1) (h1 : b * d⁻¹ = 1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have hc : a * b = c := mul_inv_eq_one.1 h0
  have hd : b = d := mul_inv_eq_one.1 h1
  have h := hr.cd
  rw [← hc, ← hd, wordU_mul, hr.ab] at h
  have hb : b = 1 := by
    have h' : b * b = b * 1 := h.trans (mul_one b).symm
    exact mul_left_cancel h'
  have ha : a = 1 := by
    have h' := hr.ab
    rwa [hb, wordU_one] at h'
  exact ⟨ha, hb, by rw [← hc, ha, hb, one_mul], by rw [← hd, hb]⟩

theorem eq_one_of_P₂ (hr : Relations a b c d) (hb : b = 1) (hd : d = 1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have h1 := hr.ab
  have h2 := hr.cd
  rw [hb, wordU_one] at h1
  rw [hd, wordU_one] at h2
  exact ⟨h1, hb, h2, hd⟩

end ByHand

/-! ### Normal generation of `𝒢` -/

/-- If the generators lie in a normal subgroup `N`, then `N = 𝒢`. -/
theorem eq_top_of_gen_mem (N : Subgroup 𝒢) (h : ∀ s : Gen, s.g ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact PresentedGroup.generated_by relators N h x

/-- A pair normally generates `𝒢` if the generators become trivial in every quotient in which the pair is trivial. -/
theorem normallyGenerates_of {P : Fin 2 → 𝒢}
    (h : ∀ (N : Subgroup 𝒢) [N.Normal], (∀ i, QuotientGroup.mk' N (P i) = 1) →
      ∀ s : Gen, QuotientGroup.mk' N s.g = 1) : NormallyGenerates P := by
  refine eq_top_of_gen_mem _ fun s => ?_
  have hs := h (Subgroup.normalClosure (Set.range P))
    (fun i => (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i, rfl⟩)) s
  exact (QuotientGroup.eq_one_iff _).1 hs

theorem normallyGenerates_P₂ : NormallyGenerates P₂ := by
  refine normallyGenerates_of ?_
  intro N hNn hN
  have hr := relations_gen.map (QuotientGroup.mk' N)
  obtain ⟨ha, hb, hc, hd⟩ := eq_one_of_P₂ hr (hN 0) (hN 1)
  intro s
  cases s with
  | a => exact ha
  | b => exact hb
  | c => exact hc
  | d => exact hd

theorem normallyGenerates_P₁ : NormallyGenerates P₁ := by
  refine normallyGenerates_of ?_
  intro N hNn hN
  have hr := relations_gen.map (QuotientGroup.mk' N)
  have h0 : QuotientGroup.mk' N (Gen.a.g * Gen.b.g * Gen.c.g⁻¹) = 1 := hN 0
  have h1 : QuotientGroup.mk' N (Gen.b.g * Gen.d.g⁻¹) = 1 := hN 1
  rw [map_mul, map_mul, map_inv] at h0
  rw [map_mul, map_inv] at h1
  obtain ⟨ha, hb, hc, hd⟩ := eq_one_of_P₁ hr h0 h1
  intro s
  cases s with
  | a => exact ha
  | b => exact hb
  | c => exact hc
  | d => exact hd

/-- The first part of Theorem B. -/
theorem bothNormallyGenerate : BothNormallyGenerate := ⟨normallyGenerates_P₁, normallyGenerates_P₂⟩

end RelativeAC
