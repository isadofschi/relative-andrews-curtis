/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Family

/-!
# The two sheets `ℝ² → S²`

`S²` is written as `{(ρ, x) ∈ ℝ × ℝ² | ρ² + |x|² = 1}`. The two sheets are `x ↦ (±√(1 - |clip x|²), clip x)`; they agree
for `|x| ≥ 1`.
-/

namespace RelativeAC.Lift

/-- The sphere `S²`, with a distinguished axis. -/
abbrev S2 : Type := {p : ℝ × E2 // p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}

theorem norm_of_re {p : S2} (hp : p.1.1 = 0) : ‖p.1.2‖ = 1 := by
  have h := p.2
  rw [hp] at h
  have h0 := norm_nonneg p.1.2
  nlinarith

/-- The height `√(1 - |clip x|²)`. -/
noncomputable def height (x : E2) : ℝ := √(1 - ‖clip x‖ ^ 2)

theorem height_nonneg (x : E2) : 0 ≤ height x := Real.sqrt_nonneg _

theorem sq_height (x : E2) : height x ^ 2 = 1 - ‖clip x‖ ^ 2 :=
  Real.sq_sqrt (by linarith [sq_norm_clip_le x])

theorem height_of_le {x : E2} (hx : 1 ≤ ‖x‖) : height x = 0 := by
  unfold height
  rw [norm_clip_of_le hx]
  norm_num

theorem continuous_height : Continuous height := by
  unfold height
  exact (continuous_const.sub (continuous_clip.norm.pow 2)).sqrt

/-- The sheet `x ↦ (ε √(1 - |clip x|²), clip x)`, for `ε = ±1`. -/
noncomputable def sheet (ε : ℝ) (hε : ε ^ 2 = 1) (x : E2) : S2 :=
  ⟨(ε * height x, clip x), by
    show (ε * height x) ^ 2 + ‖clip x‖ ^ 2 = 1
    linear_combination height x ^ 2 * hε + sq_height x⟩

theorem continuous_sheet (ε : ℝ) (hε : ε ^ 2 = 1) : Continuous (sheet ε hε) :=
  ((continuous_const.mul continuous_height).prodMk continuous_clip).subtype_mk _

theorem sheet_eq_of_le (ε ε' : ℝ) (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) {x : E2} (hx : 1 ≤ ‖x‖) :
    sheet ε hε x = sheet ε' hε' x := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  show ε * height x = ε' * height x
  rw [height_of_le hx, mul_zero, mul_zero]

end RelativeAC.Lift
