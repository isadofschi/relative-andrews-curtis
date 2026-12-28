/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Unit quaternions, and the projection to the disc

`S3` is the unit sphere of `ℍ`, with the group structure of Mathlib; Mathlib gives charts on the sphere.
`clip : ℝ² → ℝ²` is the radial projection to the closed unit disc.
-/

open scoped Quaternion

namespace RelativeAC

/-- The unit quaternions `S³`. -/
abbrev S3 : Type := Metric.sphere (0 : ℍ[ℝ]) 1

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit circle. -/
abbrev S1 : Type := Metric.sphere (0 : E2) 1

/-! ### Explicit unit quaternions -/

theorem mem_S3 {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) : q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 : ‖q‖ * ‖q‖ = 1 := by rw [← Quaternion.normSq_eq_norm_mul_self, h]
  nlinarith [norm_nonneg q]

/-- The unit quaternion `x₀ + x₁i + x₂j + x₃k`. -/
noncomputable def mkS3 (x₀ x₁ x₂ x₃ : ℝ) (h : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1) : S3 :=
  ⟨(⟨x₀, x₁, x₂, x₃⟩ : ℍ[ℝ]), mem_S3 (by rw [Quaternion.normSq_def']; exact h)⟩

/-- `-1`. -/
noncomputable def qM : S3 := mkS3 (-1) 0 0 0 (by norm_num)
/-! ### `-1` is central -/

theorem coe_qM : (qM : S3).1 = -1 := by
  show (⟨-1, 0, 0, 0⟩ : ℍ[ℝ]) = -1
  apply Quaternion.ext <;> simp

theorem qM_mul (q : S3) : qM * q = q * qM := by
  apply Subtype.ext
  show qM.1 * q.1 = q.1 * qM.1
  rw [coe_qM]
  simp

theorem qM_ne_one : qM ≠ 1 := by
  intro h
  have h1 : qM.1.re = (1 : ℍ[ℝ]).re := congrArg (fun q : S3 => q.1.re) h
  rw [coe_qM] at h1
  norm_num at h1

/-- Conjugation does not see the sign of `h`. -/
theorem conj_qM_mul (h x : S3) : qM * h * x * (qM * h)⁻¹ = h * x * h⁻¹ := by
  have e : qM * h * x * (qM * h)⁻¹ = qM * (h * x * h⁻¹) * qM⁻¹ := by
    rw [mul_inv_rev]
    simp only [mul_assoc]
  rw [e, qM_mul, mul_inv_cancel_right]

/-! ### Components -/

theorem comp_sq (q : S3) : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
  have h : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h, one_mul]

theorem coe_inv_S3 (h : S3) : (h⁻¹).1 = star h.1 := by
  have h1 : h.1 * star h.1 = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 h.2]
    norm_num
  have h2 : h.1 * (h⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel h)
  have h0 : h.1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ h0 (h2.trans h1.symm)

/-! ### Conjugation -/

/-- The real part is invariant under conjugation. -/
theorem re_conj (p q : S3) : (p * q * p⁻¹).1.re = q.1.re := by
  have h : ∀ x y : ℍ[ℝ], (x * y).re = (y * x).re := by
    intro x y
    rw [Quaternion.re_mul, Quaternion.re_mul]
    ring
  have h1 : (p * q * p⁻¹).1.re = (p⁻¹ * (p * q)).1.re := h (p * q).1 (p⁻¹).1
  rw [h1, inv_mul_cancel_left]

/-! ### The projection to the disc -/

/-- Radial projection of `ℝ²` to the closed unit disc. -/
noncomputable def clip (x : E2) : E2 := (max 1 ‖x‖)⁻¹ • x

theorem one_max_pos (x : E2) : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem norm_clip (x : E2) : ‖clip x‖ = (max 1 ‖x‖)⁻¹ * ‖x‖ := by
  rw [clip, norm_smul, norm_inv, Real.norm_of_nonneg (one_max_pos x).le]

theorem norm_clip_le (x : E2) : ‖clip x‖ ≤ 1 := by
  rw [norm_clip, inv_mul_le_iff₀ (one_max_pos x), mul_one]
  exact le_max_right _ _

theorem norm_clip_of_le {x : E2} (hx : 1 ≤ ‖x‖) : ‖clip x‖ = 1 := by
  rw [norm_clip, max_eq_right hx]
  have h : 0 < ‖x‖ := by linarith
  exact inv_mul_cancel₀ h.ne'

theorem clip_of_norm_le {x : E2} (hx : ‖x‖ ≤ 1) : clip x = x := by
  rw [clip, max_eq_left hx, inv_one, one_smul]

theorem clip_clip (x : E2) : clip (clip x) = clip x := clip_of_norm_le (norm_clip_le x)

theorem continuous_clip : Continuous clip := by
  unfold clip
  exact ((continuous_const.max continuous_norm).inv₀ fun x => (one_max_pos x).ne').smul continuous_id

theorem continuous_clip_apply (i : Fin 2) : Continuous fun x : E2 => clip x i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_clip

theorem sum_sq_clip (x : E2) : clip x 0 ^ 2 + clip x 1 ^ 2 = ‖clip x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem sq_norm_clip_le (x : E2) : ‖clip x‖ ^ 2 ≤ 1 := by
  have h1 := norm_clip_le x
  have h2 := norm_nonneg (clip x)
  nlinarith

/-! ### Continuity -/

/-- Continuity of a quaternion valued map, by components. -/
theorem continuous_quat_mk {X : Type*} [TopologicalSpace X] (f₀ f₁ f₂ f₃ : X → ℝ)
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun x => (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ]) := by
  have hq : ∀ a b c d : ℝ, (⟨a, b, c, d⟩ : ℍ[ℝ]) =
      (a : ℍ[ℝ]) + b • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + c • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
        d • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
    intro a b c d
    apply Quaternion.ext <;> simp
  have h : (fun x => (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ])) = fun x =>
      (f₀ x : ℍ[ℝ]) + f₁ x • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + f₂ x • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
        f₃ x • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) :=
    funext fun x => hq _ _ _ _
  rw [h]
  exact (((Quaternion.continuous_coe.comp h₀).add (h₁.smul continuous_const)).add
    (h₂.smul continuous_const)).add (h₃.smul continuous_const)

end RelativeAC
