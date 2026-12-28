/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Quaternions
import RelativeAC.Abelian

/-!
# The family of pairs of unit quaternions

For real numbers `s, n` let `A = (s/2, y, z, 0)`, `B = (s/2, r, 0, 0)` with `r = √(1 - s²/4)`, `r y = n/2 - s²/4`,
`z = √(1 - s²/4 - y²)`. If `s²(1-n) ≤ 1 - n - n²` and `n < 1` (this is the region `D`), these are unit quaternions with
`2 Re A = 2 Re B = s`, `2 Re (AB⁻¹) = n`, `r, z > 0`.

* `wordU_eq`: on the curve `s²(1-n) = 1 - n - n²` the relation `U(A,B) = B` holds.
* The region is a disc: `n = (√5 v₁ - 1)/2`, `s = √5 v₀ / (2 √(1-n))` for `|v| ≤ 1`, and the curve is `|v| = 1`.
  With `clip`, `qA` and `qB` are defined on `ℝ²`.
* `Region.eq_one_or_qM`: only `±1` commute with `A` and `B`.
* `exists_conj`: `(AB, B)(s, n)` is conjugate to `(A, B)(s, s)` if `n = s² - s`.
-/

open scoped Quaternion

namespace RelativeAC

/-! ### The region -/

/-- The region `D`. -/
structure Region (s n : ℝ) : Prop where
  lt : n < 1
  le : s ^ 2 * (1 - n) ≤ 1 - n - n ^ 2

/-- `r = √(1 - s²/4)`. -/
noncomputable def pR (s : ℝ) : ℝ := √(1 - s ^ 2 / 4)
/-- `y = (n/2 - s²/4)/r`. -/
noncomputable def pY (s n : ℝ) : ℝ := (n / 2 - s ^ 2 / 4) / pR s
/-- `z = √(1 - s²/4 - y²)`. -/
noncomputable def pZ (s n : ℝ) : ℝ := √(1 - s ^ 2 / 4 - pY s n ^ 2)

/-- The value of `a`, as a quaternion. -/
noncomputable def pA (s n : ℝ) : ℍ[ℝ] := ⟨s / 2, pY s n, pZ s n, 0⟩
/-- The value of `b`, as a quaternion. -/
noncomputable def pB (s : ℝ) : ℍ[ℝ] := ⟨s / 2, pR s, 0, 0⟩

namespace Region

variable {s n : ℝ}

theorem sq_le (h : Region s n) : s ^ 2 ≤ 1 := by
  have h1 := h.lt
  have h2 := h.le
  by_contra h3
  have h4 : 0 < (s ^ 2 - 1) * (1 - n) := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg n]

theorem rad_pos (h : Region s n) : 0 < 1 - s ^ 2 / 4 := by linarith [h.sq_le]

theorem pR_pos (h : Region s n) : 0 < pR s := Real.sqrt_pos.2 h.rad_pos

theorem pR_sq (h : Region s n) : pR s ^ 2 = 1 - s ^ 2 / 4 := Real.sq_sqrt h.rad_pos.le

theorem pR_mul_pY (h : Region s n) : pR s * pY s n = n / 2 - s ^ 2 / 4 :=
  mul_div_cancel₀ _ h.pR_pos.ne'

theorem rad_pos' (h : Region s n) : 0 < 1 - s ^ 2 / 4 - pY s n ^ 2 := by
  have h1 := h.lt
  have h2 := h.le
  have h3 : 0 < 2 + n - s ^ 2 := by
    by_contra h4
    have h5 : (2 + n - s ^ 2) * (1 - n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h4) (by linarith)
    nlinarith
  have h4 : 0 < pR s ^ 2 * (1 - s ^ 2 / 4 - pY s n ^ 2) := by
    have e : pR s ^ 2 * (1 - s ^ 2 / 4 - pY s n ^ 2) = (2 - n) * (2 + n - s ^ 2) / 4 := by
      have e1 := h.pR_sq
      have e2 := h.pR_mul_pY
      linear_combination (1 - s ^ 2 / 4) * e1 - (pR s * pY s n + (n / 2 - s ^ 2 / 4)) * e2
    rw [e]
    have := mul_pos (show 0 < 2 - n by linarith) h3
    linarith
  exact pos_of_mul_pos_right h4 (sq_nonneg _)

theorem pZ_pos (h : Region s n) : 0 < pZ s n := Real.sqrt_pos.2 h.rad_pos'

theorem pZ_sq (h : Region s n) : pZ s n ^ 2 = 1 - s ^ 2 / 4 - pY s n ^ 2 :=
  Real.sq_sqrt h.rad_pos'.le

theorem pA_mem (h : Region s n) : pA s n ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := mem_S3 (by
  rw [Quaternion.normSq_def']
  show (s / 2) ^ 2 + pY s n ^ 2 + pZ s n ^ 2 + 0 ^ 2 = 1
  linear_combination h.pZ_sq)

theorem pB_mem (h : Region s n) : pB s ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := mem_S3 (by
  rw [Quaternion.normSq_def']
  show (s / 2) ^ 2 + pR s ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
  linear_combination h.pR_sq)

/-- The value of `a`. -/
noncomputable def A (h : Region s n) : S3 := ⟨pA s n, h.pA_mem⟩
/-- The value of `b`. -/
noncomputable def B (h : Region s n) : S3 := ⟨pB s, h.pB_mem⟩

end Region

/-! ### The relation -/

theorem wordU_eq_of_comm {H : Type*} [Group H] {a b : H}
    (h : a * (b * a⁻¹ * (b⁻¹ * a)) = b * a⁻¹ * (b⁻¹ * a) * b) : wordU a b = b := by
  have e : wordU a b = a * (b * a⁻¹ * (b⁻¹ * a)) * (b * a⁻¹ * (b⁻¹ * a) * b)⁻¹ * b := by
    unfold wordU
    group
  rw [e, h, mul_inv_cancel, one_mul]

theorem rel_aux {x r y z n : ℝ} (h1 : x ^ 2 + r ^ 2 = 1) (h2 : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (h3 : r * y = n / 2 - x ^ 2) (h4 : 4 * x ^ 2 * (1 - n) = 1 - n - n ^ 2) :
    (⟨x, y, z, 0⟩ : ℍ[ℝ]) * ((⟨x, r, 0, 0⟩ : ℍ[ℝ]) * star (⟨x, y, z, 0⟩ : ℍ[ℝ]) *
        (star (⟨x, r, 0, 0⟩ : ℍ[ℝ]) * (⟨x, y, z, 0⟩ : ℍ[ℝ]))) =
      (⟨x, r, 0, 0⟩ : ℍ[ℝ]) * star (⟨x, y, z, 0⟩ : ℍ[ℝ]) *
        (star (⟨x, r, 0, 0⟩ : ℍ[ℝ]) * (⟨x, y, z, 0⟩ : ℍ[ℝ])) * (⟨x, r, 0, 0⟩ : ℍ[ℝ]) := by
  have e1 : (⟨x, r, 0, 0⟩ : ℍ[ℝ]) * star (⟨x, y, z, 0⟩ : ℍ[ℝ]) =
      ⟨n / 2, x * (r - y), -(x * z), -(r * z)⟩ := by
    apply Quaternion.ext
    · simp
      linear_combination h3
    · simp; ring
    · simp
    · simp
  have e2 : star (⟨x, r, 0, 0⟩ : ℍ[ℝ]) * (⟨x, y, z, 0⟩ : ℍ[ℝ]) =
      ⟨n / 2, -(x * (r - y)), x * z, -(r * z)⟩ := by
    apply Quaternion.ext
    · simp
      linear_combination h3
    · simp; ring
    · simp
    · simp
  have hz : z ^ 2 = r ^ 2 - y ^ 2 := by linear_combination h2 - h1
  have e3 : (⟨n / 2, x * (r - y), -(x * z), -(r * z)⟩ : ℍ[ℝ]) *
      ⟨n / 2, -(x * (r - y)), x * z, -(r * z)⟩ =
      ⟨-(n * r * (r + y)), 2 * x * r * z ^ 2, 2 * x * (r - y) * r * z, -(n * r * z)⟩ := by
    apply Quaternion.ext
    · simp
      linear_combination (x ^ 2 - r ^ 2) * hz + (-3 * x ^ 2 + 3 * n / 2 + r * y) * h3 +
        (3 * x ^ 2 + n - r ^ 2 - 1) * h1 + h4
    all_goals simp; ring
  rw [e1, e2, e3]
  apply Quaternion.ext
  · simp
    ring
  · simp
    linear_combination (-(n * r)) * hz
  · simp
    ring
  · simp
    linear_combination (-(2 * x * r * z)) * hz

/-- On the curve the relation holds. -/
theorem Region.wordU_eq {s n : ℝ} (h : Region s n) (hc : s ^ 2 * (1 - n) = 1 - n - n ^ 2) :
    wordU h.A h.B = h.B := by
  refine wordU_eq_of_comm (Subtype.ext ?_)
  show pA s n * (pB s * (h.A⁻¹).1 * ((h.B⁻¹).1 * pA s n)) =
    pB s * (h.A⁻¹).1 * ((h.B⁻¹).1 * pA s n) * pB s
  rw [coe_inv_S3, coe_inv_S3]
  exact rel_aux (x := s / 2) (r := pR s) (y := pY s n) (z := pZ s n) (n := n) (by linear_combination h.pR_sq) (by linear_combination h.pZ_sq)
    (by linear_combination h.pR_mul_pY) (by linear_combination hc)

/-! ### Traces -/

section Traces

variable {s n : ℝ}

theorem re_pA : (pA s n).re = s / 2 := rfl
theorem re_pB : (pB s).re = s / 2 := rfl

theorem Region.re_A_mul_B (h : Region s n) : (h.A * h.B).1.re = (s ^ 2 - n) / 2 := by
  show (pA s n * pB s).re = _
  rw [Quaternion.re_mul]
  show s / 2 * (s / 2) - pY s n * pR s - pZ s n * 0 - 0 * 0 = _
  linear_combination -h.pR_mul_pY

theorem Region.re_A_mul_inv_B (h : Region s n) : (h.A * h.B⁻¹).1.re = n / 2 := by
  show (pA s n * (h.B⁻¹).1).re = _
  rw [coe_inv_S3, Quaternion.re_mul]
  simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  show s / 2 * (s / 2) - pY s n * (-pR s) - pZ s n * (-0) - 0 * (-0) = _
  linear_combination h.pR_mul_pY

theorem Region.B_ne_one (h : Region s n) : h.B ≠ 1 := by
  intro h1
  have h2 : pR s = (1 : ℍ[ℝ]).imI := congrArg (fun q : S3 => q.1.imI) h1
  rw [Quaternion.imI_one] at h2
  exact h.pR_pos.ne' h2

/-- Only `±1` commute with `A` and `B`. -/
theorem Region.eq_one_or_qM (h : Region s n) {q : S3} (hA : q * h.A = h.A * q)
    (hB : q * h.B = h.B * q) : q = 1 ∨ q = qM := by
  have eA : q.1 * pA s n = pA s n * q.1 := congrArg Subtype.val hA
  have eB : q.1 * pB s = pB s * q.1 := congrArg Subtype.val hB
  have b2 := congrArg (fun q : ℍ[ℝ] => q.imJ) eB
  have b3 := congrArg (fun q : ℍ[ℝ] => q.imK) eB
  have a3 := congrArg (fun q : ℍ[ℝ] => q.imK) eA
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, pA, pB] at a3 b2 b3
  have hr := h.pR_pos.ne'
  have hz := h.pZ_pos.ne'
  have q3 : q.1.imK = 0 := by
    have : pR s * q.1.imK = 0 := by linear_combination b2 / 2
    exact (mul_eq_zero.1 this).resolve_left hr
  have q2 : q.1.imJ = 0 := by
    have : pR s * q.1.imJ = 0 := by linear_combination -b3 / 2
    exact (mul_eq_zero.1 this).resolve_left hr
  have q1 : q.1.imI = 0 := by
    have : pZ s n * q.1.imI = 0 := by linear_combination a3 / 2 + pY s n * q2
    exact (mul_eq_zero.1 this).resolve_left hz
  have h1 := comp_sq q
  rw [q1, q2, q3] at h1
  have h2 : (q.1.re - 1) * (q.1.re + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    apply Subtype.ext
    apply Quaternion.ext
    · show q.1.re = (1 : ℍ[ℝ]).re
      rw [Quaternion.re_one]
      linarith
    · exact q1
    · exact q2
    · exact q3
  · right
    apply Subtype.ext
    apply Quaternion.ext
    · show q.1.re = -1
      linarith
    · exact q1
    · exact q2
    · exact q3

end Traces

/-! ### The conjugating element at the zero -/

theorem conj_aux {x r y z y' c e : ℝ} (h1 : x ^ 2 + r ^ 2 = 1) (hy : y' = x * (r + y))
    (hc : 2 * c ^ 2 = 1 + x) (he : 2 * c * e = r) (hc0 : c ≠ 0)
    (ht : x = x ^ 2 - r * y) :
    (⟨c, -e, 0, 0⟩ : ℍ[ℝ]) * ⟨x, y', z, 0⟩ = (⟨x, y, z, 0⟩ : ℍ[ℝ]) * ⟨x, r, 0, 0⟩ * ⟨c, -e, 0, 0⟩ := by
  have e1 : x * c + r * e = c := by
    refine mul_left_cancel₀ hc0 ?_
    linear_combination (x - 1) / 2 * hc + r / 2 * he + h1 / 2
  have e2 : r * c - x * e = e := by
    refine mul_left_cancel₀ hc0 ?_
    linear_combination r / 2 * hc - (x + 1) / 2 * he
  subst hy
  apply Quaternion.ext
  · simp
    linear_combination c * ht
  · simp
    linear_combination -e * ht
  · simp
    linear_combination -z * e1
  · simp
    linear_combination z * e2

/-- If `n = s² - s`, then `(AB, B)(s, n)` is conjugate to `(A, B)(s, s)`. -/
theorem exists_conj {s n : ℝ} (h : Region s n) (h' : Region s s) (hn : n = s ^ 2 - s) :
    ∃ q : S3, q * h'.A * q⁻¹ = h.A * h.B ∧ q * h'.B * q⁻¹ = h.B := by
  have hs : 0 < (1 + s / 2) / 2 := by nlinarith [h.sq_le]
  set c := √((1 + s / 2) / 2) with hcdef
  have hc0 : c ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hc : 2 * c ^ 2 = 1 + s / 2 := by rw [hcdef, Real.sq_sqrt hs.le]; ring
  set e := pR s / (2 * c) with hedef
  have he : 2 * c * e = pR s := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hc0)
  have hr := h.pR_pos.ne'
  have r2 := h.pR_sq
  have ry := h.pR_mul_pY
  have ry' := h'.pR_mul_pY
  have hy : pY s s = s / 2 * (pR s + pY s n) := by
    refine mul_left_cancel₀ hr ?_
    linear_combination ry' - s / 2 * r2 - s / 2 * ry - s / 4 * hn
  have hyy : pY s s = -pY s n := by
    refine mul_left_cancel₀ hr ?_
    linear_combination ry' + ry + hn / 2
  have hz : pZ s s = pZ s n := by
    unfold pZ
    rw [hyy, neg_sq]
  have hm : (⟨c, -e, 0, 0⟩ : ℍ[ℝ]) ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := mem_S3 (by
    rw [Quaternion.normSq_def']
    show c ^ 2 + (-e) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    have : c ^ 2 * (c ^ 2 + e ^ 2) = c ^ 2 * 1 := by
      linear_combination (c ^ 2 / 2 + (1 + s / 2) / 4 - 1 / 2) * hc + (2 * c * e + pR s) / 4 * he + r2 / 4
    linear_combination mul_left_cancel₀ (pow_ne_zero 2 hc0) this)
  refine ⟨⟨_, hm⟩, ?_, ?_⟩
  · refine mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)
    show (⟨c, -e, 0, 0⟩ : ℍ[ℝ]) * ⟨s / 2, pY s s, pZ s s, 0⟩ =
      (⟨s / 2, pY s n, pZ s n, 0⟩ : ℍ[ℝ]) * ⟨s / 2, pR s, 0, 0⟩ * ⟨c, -e, 0, 0⟩
    rw [hz]
    exact conj_aux (by linear_combination r2) hy hc he hc0 (by linear_combination ry + hn / 2)
  · refine mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)
    show (⟨c, -e, 0, 0⟩ : ℍ[ℝ]) * ⟨s / 2, pR s, 0, 0⟩ = (⟨s / 2, pR s, 0, 0⟩ : ℍ[ℝ]) * ⟨c, -e, 0, 0⟩
    apply Quaternion.ext <;> simp <;> ring

/-! ### The region as a disc -/

theorem sqrt_five_sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem sqrt_five_pos : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
theorem sqrt_five_lt : √(5 : ℝ) < 3 := by nlinarith [sqrt_five_sq, sqrt_five_pos]

/-- The coordinate `n`. -/
noncomputable def nF (v : E2) : ℝ := (√5 * clip v 1 - 1) / 2
/-- The coordinate `s`. -/
noncomputable def sF (v : E2) : ℝ := √5 * clip v 0 / (2 * √(1 - nF v))

theorem one_sub_nF_pos (v : E2) : 0 < 1 - nF v := by
  have h1 := sum_sq_clip v
  have h2 := sq_norm_clip_le v
  have h3 : clip v 1 ≤ 1 := by nlinarith [sq_nonneg (clip v 0)]
  have h4 := sqrt_five_pos
  have h5 := sqrt_five_lt
  unfold nF
  nlinarith

theorem sF_sq (v : E2) : sF v ^ 2 * (1 - nF v) = 5 / 4 * clip v 0 ^ 2 := by
  have h := one_sub_nF_pos v
  unfold sF
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h.le, sqrt_five_sq]
  field_simp
  ring

theorem nF_eq (v : E2) : 1 - nF v - nF v ^ 2 = 5 / 4 * (1 - clip v 1 ^ 2) := by
  unfold nF
  linear_combination -(clip v 1 ^ 2) / 4 * sqrt_five_sq

theorem region (v : E2) : Region (sF v) (nF v) where
  lt := by linarith [one_sub_nF_pos v]
  le := by
    rw [sF_sq, nF_eq]
    linarith [sum_sq_clip v, sq_norm_clip_le v]

theorem on_curve {v : E2} (hv : 1 ≤ ‖v‖) :
    sF v ^ 2 * (1 - nF v) = 1 - nF v - nF v ^ 2 := by
  have h := sum_sq_clip v
  rw [norm_clip_of_le hv] at h
  rw [sF_sq, nF_eq]
  linear_combination 5 / 4 * h

theorem norm_lt_one_of_ne {v : E2} (h : sF v ^ 2 * (1 - nF v) ≠ 1 - nF v - nF v ^ 2) : ‖v‖ < 1 := by
  by_contra h1
  exact h (on_curve (not_lt.1 h1))

/-- The point of the plane with coordinates `s, n`. -/
noncomputable def toE2 (s n : ℝ) : E2 := !₂[2 * s * √(1 - n) / √5, (2 * n + 1) / √5]

theorem toE2_sF_nF (v : E2) : toE2 (sF v) (nF v) = clip v := by
  have h := (Real.sqrt_pos.2 (one_sub_nF_pos v)).ne'
  have h5 := sqrt_five_pos.ne'
  ext i
  fin_cases i
  · show 2 * sF v * √(1 - nF v) / √5 = clip v 0
    unfold sF
    field_simp
  · show (2 * nF v + 1) / √5 = clip v 1
    rw [show 2 * nF v + 1 = √5 * clip v 1 by unfold nF; ring]
    field_simp

theorem norm_toE2 {s n : ℝ} (h : n < 1) :
    ‖toE2 s n‖ ^ 2 = 1 + 4 / 5 * (s ^ 2 * (1 - n) - (1 - n - n ^ 2)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  show (2 * s * √(1 - n) / √5) ^ 2 + ((2 * n + 1) / √5) ^ 2 = _
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith), sqrt_five_sq]
  ring

theorem Region.clip_toE2 {s n : ℝ} (h : Region s n) : clip (toE2 s n) = toE2 s n := by
  refine clip_of_norm_le ?_
  have h1 := norm_toE2 (s := s) h.lt
  have h2 := h.le
  have h3 := norm_nonneg (toE2 s n)
  nlinarith

theorem Region.nF_toE2 {s n : ℝ} (h : Region s n) : nF (toE2 s n) = n := by
  unfold nF
  rw [h.clip_toE2]
  show (√5 * ((2 * n + 1) / √5) - 1) / 2 = n
  rw [mul_div_cancel₀ _ sqrt_five_pos.ne']
  ring

theorem Region.sF_toE2 {s n : ℝ} (h : Region s n) : sF (toE2 s n) = s := by
  have h1 := (Real.sqrt_pos.2 (show 0 < 1 - n by linarith [h.lt])).ne'
  have h5 := sqrt_five_pos.ne'
  unfold sF
  rw [h.nF_toE2, h.clip_toE2]
  show √5 * (2 * s * √(1 - n) / √5) / (2 * √(1 - n)) = s
  field_simp

/-! ### The letters `a`, `b` on the plane -/

/-- The value of `a` at `v`. -/
noncomputable def qA (v : E2) : S3 := (region v).A
/-- The value of `b` at `v`. -/
noncomputable def qB (v : E2) : S3 := (region v).B

theorem nF_clip (v : E2) : nF (clip v) = nF v := by unfold nF; rw [clip_clip]
theorem sF_clip (v : E2) : sF (clip v) = sF v := by unfold sF; rw [clip_clip, nF_clip]

theorem qA_clip (v : E2) : qA (clip v) = qA v := by
  refine Subtype.ext ?_
  show pA (sF (clip v)) (nF (clip v)) = pA (sF v) (nF v)
  rw [sF_clip, nF_clip]

theorem qB_clip (v : E2) : qB (clip v) = qB v := by
  refine Subtype.ext ?_
  show pB (sF (clip v)) = pB (sF v)
  rw [sF_clip]

theorem wordU_q {v : E2} (hv : 1 ≤ ‖v‖) : wordU (qA v) (qB v) = qB v :=
  (region v).wordU_eq (on_curve hv)

theorem qB_ne_one (v : E2) : qB v ≠ 1 := (region v).B_ne_one

theorem continuous_nF : Continuous nF :=
  ((continuous_const.mul (continuous_clip_apply 1)).sub continuous_const).div_const 2

theorem continuous_sF : Continuous sF :=
  (continuous_const.mul (continuous_clip_apply 0)).div
    (continuous_const.mul (continuous_const.sub continuous_nF).sqrt)
    fun v => mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (one_sub_nF_pos v)).ne'

theorem continuous_pR : Continuous fun v => pR (sF v) :=
  (continuous_const.sub ((continuous_sF.pow 2).div_const 4)).sqrt

theorem continuous_pY : Continuous fun v => pY (sF v) (nF v) :=
  ((continuous_nF.div_const 2).sub ((continuous_sF.pow 2).div_const 4)).div continuous_pR
    fun v => (region v).pR_pos.ne'

theorem continuous_pZ : Continuous fun v => pZ (sF v) (nF v) :=
  ((continuous_const.sub ((continuous_sF.pow 2).div_const 4)).sub (continuous_pY.pow 2)).sqrt

theorem continuous_qA : Continuous qA := by
  have h : Continuous fun v : E2 => pA (sF v) (nF v) :=
    continuous_quat_mk _ _ _ _ (continuous_sF.div_const 2) continuous_pY continuous_pZ
      continuous_const
  exact h.subtype_mk fun v => (qA v).2

theorem continuous_qB : Continuous qB := by
  have h : Continuous fun v : E2 => pB (sF v) :=
    continuous_quat_mk _ _ _ _ (continuous_sF.div_const 2) continuous_pR continuous_const
      continuous_const
  exact h.subtype_mk fun v => (qB v).2

end RelativeAC
