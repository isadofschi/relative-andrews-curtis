/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Interface
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The cube retracts to its boundary without the open lower face

`rim m` is the boundary of the cube `Cube (m+1)` without the open lower face. The projection from the point
`(0,…,0,-2)` below the cube is a retraction `ret : Cube (m+1) → rim m`; since the cube is convex, the straight-line homotopy
`contr` joins the identity to it, relative to `rim m`.

By invariance of domain (TauCeti) a homeomorphism of the cube preserves the boundary sphere (`homeo_mem_sphere`).
-/

open Set Metric Topology unitInterval

noncomputable section

namespace RelativeAC.Top

variable {m : ℕ}

theorem homeo_mem_sphere (h : Cube (m + 1) ≃ₜ Cube (m + 1)) (x : Cube (m + 1)) :
    (h x).1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 ↔ x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 := by
  have := h.coe_apply_mem_frontier_iff (E := Fin (m + 1) → ℝ) (F := Fin (m + 1) → ℝ) rfl x
  rwa [frontier_closedBall _ one_ne_zero] at this

/-- The first `m` coordinates. -/
abbrev ini (x : Fin (m + 1) → ℝ) : Fin m → ℝ := fun i => x i.castSucc

theorem norm_le_iff' {x : Fin (m + 1) → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ‖ini x‖ ≤ r ∧ |x (Fin.last m)| ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr, Fin.forall_fin_succ']
  rfl

theorem norm_eq_max (x : Fin (m + 1) → ℝ) : ‖x‖ = max ‖ini x‖ |x (Fin.last m)| := by
  refine le_antisymm ((norm_le_iff' (le_max_of_le_left (norm_nonneg _))).2 ⟨le_max_left _ _, le_max_right _ _⟩) ?_
  have := (norm_le_iff' (norm_nonneg x)).1 le_rfl
  exact max_le this.1 this.2

theorem ini_lowerFace (t : Fin m → ℝ) : ini (lowerFace t) = t := by
  ext i; simp [ini, lowerFace]

theorem last_lowerFace (t : Fin m → ℝ) : lowerFace t (Fin.last m) = -1 := by simp [lowerFace]

theorem eq_lowerFace {x : Fin (m + 1) → ℝ} (h : x (Fin.last m) = -1) : x = lowerFace (ini x) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [last_lowerFace, h]
  · exact (congrFun (ini_lowerFace (ini x)) i).symm

/-- The boundary of the cube without the open lower face. -/
def rim (m : ℕ) : Set (Cube (m + 1)) :=
  {x | x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 ∧ ¬∃ t ∈ ball (0 : Fin m → ℝ) 1, x.1 = lowerFace t}

theorem cube_bounds (x : Cube (m + 1)) : ‖ini x.1‖ ≤ 1 ∧ -1 ≤ x.1 (Fin.last m) ∧ x.1 (Fin.last m) ≤ 1 := by
  have h : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  have := (norm_le_iff' zero_le_one).1 h
  exact ⟨this.1, abs_le.1 this.2⟩

theorem mem_rim_iff (x : Cube (m + 1)) : x ∈ rim m ↔ ‖ini x.1‖ = 1 ∨ x.1 (Fin.last m) = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := cube_bounds x
  constructor
  · rintro ⟨hs, hl⟩
    rw [mem_sphere_zero_iff_norm, norm_eq_max] at hs
    by_contra! hc
    have h₄ : ‖ini x.1‖ < 1 := lt_of_le_of_ne h₁ hc.1
    have h₅ : |x.1 (Fin.last m)| = 1 := by
      rcases max_choice ‖ini x.1‖ |x.1 (Fin.last m)| with h | h
      · rw [h] at hs; exact absurd hs hc.1
      · rwa [h] at hs
    rcases (abs_eq zero_le_one).1 h₅ with h | h
    · exact hc.2 h
    · exact hl ⟨ini x.1, mem_ball_zero_iff.2 h₄, eq_lowerFace h⟩
  · intro h
    have hab : |x.1 (Fin.last m)| ≤ 1 := abs_le.2 ⟨h₂, h₃⟩
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_eq_max]
      rcases h with h | h
      · rw [h]; exact max_eq_left hab
      · rw [h, abs_one]; exact max_eq_right h₁
    · rintro ⟨t, ht, hx⟩
      rcases h with h | h
      · rw [hx, ini_lowerFace] at h
        exact absurd h (mem_ball_zero_iff.1 ht).ne
      · rw [hx, last_lowerFace] at h
        norm_num at h

/-- The factor of the central projection. -/
def fac (x : Fin (m + 1) → ℝ) : ℝ := max ‖ini x‖ ((x (Fin.last m) + 2) / 3)

theorem continuous_fac : Continuous (fac (m := m)) := by unfold fac ini; fun_prop

theorem fac_bounds (x : Cube (m + 1)) : 0 < fac x.1 ∧ fac x.1 ≤ 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := cube_bounds x
  exact ⟨lt_max_of_lt_right (by linarith), max_le h₁ (by linarith)⟩

/-- The central projection from `(0,…,0,-2)`. -/
def retFun (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc ((fac x)⁻¹ • ini x) ((fac x)⁻¹ * (x (Fin.last m) + 2) - 2)

theorem ini_retFun (x : Fin (m + 1) → ℝ) : ini (retFun x) = (fac x)⁻¹ • ini x := by
  ext i; simp [ini, retFun]

theorem last_retFun (x : Fin (m + 1) → ℝ) : retFun x (Fin.last m) = (fac x)⁻¹ * (x (Fin.last m) + 2) - 2 := by
  simp [retFun]

theorem norm_ini_retFun (x : Cube (m + 1)) : ‖ini (retFun x.1)‖ = (fac x.1)⁻¹ * ‖ini x.1‖ := by
  rw [ini_retFun, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (fac_bounds x).1.le)]

theorem retFun_mem (x : Cube (m + 1)) : retFun x.1 ∈ Cube (m + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := cube_bounds x
  obtain ⟨h₄, h₅⟩ := fac_bounds x
  have h₆ : ‖ini x.1‖ ≤ fac x.1 := le_max_left _ _
  have h₇ : (x.1 (Fin.last m) + 2) / 3 ≤ fac x.1 := le_max_right _ _
  rw [mem_closedBall_zero_iff, norm_le_iff' zero_le_one, norm_ini_retFun, last_retFun, abs_le,
    inv_mul_eq_div, inv_mul_eq_div, div_le_one h₄]
  refine ⟨h₆, ?_, ?_⟩
  · have : 1 ≤ (x.1 (Fin.last m) + 2) / fac x.1 := by rw [one_le_div h₄]; linarith
    linarith
  · have : (x.1 (Fin.last m) + 2) / fac x.1 ≤ 3 := by rw [div_le_iff₀ h₄]; linarith
    linarith

theorem retFun_mem_rim (x : Cube (m + 1)) : (⟨retFun x.1, retFun_mem x⟩ : Cube (m + 1)) ∈ rim m := by
  obtain ⟨h₄, h₅⟩ := fac_bounds x
  rw [mem_rim_iff]
  change ‖ini (retFun x.1)‖ = 1 ∨ retFun x.1 (Fin.last m) = 1
  rw [norm_ini_retFun, last_retFun]
  rcases max_choice ‖ini x.1‖ ((x.1 (Fin.last m) + 2) / 3) with h | h
  · left
    have h' : fac x.1 = ‖ini x.1‖ := h
    rw [← h']; exact inv_mul_cancel₀ h₄.ne'
  · right
    have h' : x.1 (Fin.last m) + 2 = 3 * fac x.1 := by unfold fac; rw [h]; ring
    rw [h', mul_comm 3, inv_mul_cancel_left₀ h₄.ne']; norm_num

theorem retFun_eq (x : Cube (m + 1)) (hx : x ∈ rim m) : retFun x.1 = x.1 := by
  obtain ⟨h₁, h₂, h₃⟩ := cube_bounds x
  have h : fac x.1 = 1 := by
    refine le_antisymm (fac_bounds x).2 ?_
    rcases (mem_rim_iff x).1 hx with h | h
    · exact h ▸ le_max_left _ _
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [h]; norm_num
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [last_retFun, h]; ring
  · have := congrFun (ini_retFun x.1) i
    simpa [h] using this

theorem continuous_retFun : Continuous fun x : Cube (m + 1) => retFun x.1 := by
  have h : Continuous fun x : Cube (m + 1) => (fac x.1)⁻¹ :=
    (continuous_fac.comp continuous_subtypeVal).inv₀ fun x => (fac_bounds x).1.ne'
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [last_retFun]
    exact (h.mul (((continuous_apply _).comp continuous_subtypeVal).add continuous_const)).sub continuous_const
  · have (x : Cube (m + 1)) : retFun x.1 i.castSucc = (fac x.1)⁻¹ * x.1 i.castSucc := congrFun (ini_retFun x.1) i
    simp only [this]
    exact h.mul ((continuous_apply _).comp continuous_subtypeVal)

/-- The retraction to the boundary without the open lower face. -/
def ret : C(Cube (m + 1), rim m) := ⟨fun x => ⟨⟨retFun x.1, retFun_mem x⟩, retFun_mem_rim x⟩,
  (continuous_retFun.subtype_mk _).subtype_mk _⟩

theorem ret_eq (x : Cube (m + 1)) (hx : x ∈ rim m) : (ret x).1 = x := Subtype.ext (retFun_eq x hx)

/-- The straight-line homotopy from the identity to `ret`. -/
def contr : C(I × Cube (m + 1), Cube (m + 1)) where
  toFun p := ⟨(1 - p.1.1) • p.2.1 + p.1.1 • (ret p.2).1.1,
    convex_closedBall _ _ p.2.2 (ret p.2).1.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem contr_zero (x : Cube (m + 1)) : contr (0, x) = x := Subtype.ext (by simp [contr])

theorem contr_one (x : Cube (m + 1)) : contr (1, x) = (ret x).1 := Subtype.ext (by simp [contr])

theorem contr_rim (t : I) (x : Cube (m + 1)) (hx : x ∈ rim m) : contr (t, x) = x := by
  refine Subtype.ext ?_
  change (1 - t.1) • x.1 + t.1 • (ret x).1.1 = x.1
  rw [ret_eq x hx, ← add_smul]; simp

end RelativeAC.Top
