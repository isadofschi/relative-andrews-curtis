/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Pairs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# The cubic `s³ - 2s² - s + 1` and the zero of `(abc⁻¹, bd⁻¹)`

A zero is a solution of `c = ab`, `d = b`. Compare traces: `s' = s`, `s' = s² - n`, `n' = s`. As `(s', n')` lies on the
curve, `s³ - 2s² - s + 1 = 0`; and as `(s, n)` lies in the region, `0 ≤ s(2 - s)`. So `s` is the only root `s₀` in `(0,1)`.
-/

namespace RelativeAC

theorem exists_root : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ^ 3 - 2 * s ^ 2 - s + 1 = 0 := by
  have hc : ContinuousOn (fun s : ℝ => s ^ 3 - 2 * s ^ 2 - s + 1) (Set.Icc 0 1) := by fun_prop
  have h := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc
  obtain ⟨s, ⟨h0, h1⟩, hs⟩ := h (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  have hs' : s ^ 3 - 2 * s ^ 2 - s + 1 = 0 := hs
  refine ⟨s, lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, hs'⟩
  · rintro rfl
    norm_num at hs'
  · rintro rfl
    norm_num at hs'

theorem root_unique {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hs : s ^ 3 - 2 * s ^ 2 - s + 1 = 0)
    (ht0 : 0 < t) (ht1 : t < 1) (ht : t ^ 3 - 2 * t ^ 2 - t + 1 = 0) : s = t := by
  have h : (s - t) * (s ^ 2 + s * t + t ^ 2 - 2 * s - 2 * t - 1) = 0 := by linear_combination hs - ht
  rcases mul_eq_zero.1 h with h1 | h1
  · linarith
  · nlinarith [mul_pos hs0 ht0, mul_pos hs0 (sub_pos.2 hs1), mul_pos ht0 (sub_pos.2 ht1),
      mul_pos hs0 (sub_pos.2 ht1)]

/-- The root `s₀ ≈ 0.555`. -/
noncomputable def s₀ : ℝ := exists_root.choose
theorem s₀_pos : 0 < s₀ := exists_root.choose_spec.1
theorem s₀_lt : s₀ < 1 := exists_root.choose_spec.2.1
theorem s₀_root : s₀ ^ 3 - 2 * s₀ ^ 2 - s₀ + 1 = 0 := exists_root.choose_spec.2.2

/-- The coordinate `n` of the zero. -/
noncomputable def n₀ : ℝ := s₀ ^ 2 - s₀

theorem strict₀ : s₀ ^ 2 * (1 - n₀) < 1 - n₀ - n₀ ^ 2 := by
  have h : 1 - n₀ - n₀ ^ 2 - s₀ ^ 2 * (1 - n₀) = s₀ * (2 - s₀) := by
    unfold n₀
    linear_combination s₀_root
  have := mul_pos s₀_pos (show 0 < 2 - s₀ by linarith [s₀_lt])
  linarith

theorem region₀ : Region s₀ n₀ where
  lt := by
    unfold n₀
    nlinarith [s₀_pos, s₀_lt]
  le := strict₀.le

theorem curve₁ : s₀ ^ 2 * (1 - s₀) = 1 - s₀ - s₀ ^ 2 := by linear_combination -s₀_root

theorem region₁ : Region s₀ s₀ where
  lt := s₀_lt
  le := curve₁.le

/-- The zeros, in the coordinates `(s, n), (s', n')`. -/
theorem zero_unique {s n s' n' : ℝ} (h : Region s n) (hc : s' ^ 2 * (1 - n') = 1 - n' - n' ^ 2) (h' : n' < 1)
    (h1 : s' = s) (h2 : s' = s ^ 2 - n) (h3 : n' = s) : s = s₀ ∧ n = n₀ := by
  subst h1
  subst h3
  have hr : n' ^ 3 - 2 * n' ^ 2 - n' + 1 = 0 := by linear_combination -hc
  have hn : n = n' ^ 2 - n' := by linear_combination h2
  have hle := h.le
  have h4 : 0 ≤ n' * (2 - n') := by
    have e : 1 - n - n ^ 2 - n' ^ 2 * (1 - n) = n' * (2 - n') := by
      rw [hn]
      linear_combination hr
    linarith
  have h0 : 0 < n' := by
    refine lt_of_le_of_ne ?_ ?_
    · by_contra h5
      nlinarith [mul_pos (neg_pos.2 (not_le.1 h5)) (show 0 < 2 - n' by linarith)]
    · rintro rfl
      norm_num at hr
  have e := root_unique h0 h' hr s₀_pos s₀_lt s₀_root
  exact ⟨e, by rw [hn, e]; rfl⟩

end RelativeAC
