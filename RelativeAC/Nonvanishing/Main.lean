/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Degree
import RelativeAC.Nonvanishing.TwoPoints
import RelativeAC.Nonvanishing.Manifold
import RelativeAC.Nonvanishing.LocalInj

/-!
# The invariant of `P₁` does not vanish

`f_{W₁}(h, (v, γ), τ) = (a b c⁻¹, b d⁻¹, τ)`. Its fibre over `1` is `{(±h₀, (v₀, γ₀), 1)}` (`fibre_fW_W₁`). Near
`(h₀, (v₀, γ₀), 1)` it is injective (`exists_injOn_fW_W₁`), so it is a local homeomorphism there, by invariance of domain.
It is invariant under `h ↦ -h`, which is homotopic to the identity. So the degree is `±2`
(`localDegree_of_two_points`).
-/

open TauCeti Module Topology
open scoped Quaternion unitInterval

namespace RelativeAC

/-! ### The map -/

theorem fW_W₁_fst {k : ℕ} (y : Y k) : fW (W₁ k) y (Sum.inl 0) =
    qA y.2.1.1 * qB y.2.1.1 * (y.1 * qA y.2.1.2.1 * y.1⁻¹)⁻¹ := by
  show evW y (FreeGroup.of (Sum.inl Gen.a) * FreeGroup.of (Sum.inl Gen.b) *
    (FreeGroup.of (Sum.inl Gen.c))⁻¹) = _
  rw [map_mul, map_mul, map_inv, evW_inl, evW_inl, evW_inl]
  rfl

theorem fW_W₁_snd {k : ℕ} (y : Y k) : fW (W₁ k) y (Sum.inl 1) =
    qB y.2.1.1 * (y.1 * qB y.2.1.2.1 * y.1⁻¹)⁻¹ := by
  show evW y (FreeGroup.of (Sum.inl Gen.b) * (FreeGroup.of (Sum.inl Gen.d))⁻¹) = _
  rw [map_mul, map_inv, evW_inl, evW_inl]
  rfl

theorem fW_W₁_inr {k : ℕ} (y : Y k) (j : Fin k) : fW (W₁ k) y (Sum.inr j) = y.2.2 j := evW_inr y j

/-! ### Traces -/

theorem re_qA (v : E2) : (qA v).1.re = sF v / 2 := rfl
theorem re_qB (v : E2) : (qB v).1.re = sF v / 2 := rfl

/-- `Re (cd⁻¹) = n(γ)/2` for `c = h A(γ) h⁻¹`, `d = h B(γ) h⁻¹`. -/
theorem re_c_mul_inv_d (h : S3) (γ : E2) :
    (h * qA γ * h⁻¹ * (h * qB γ * h⁻¹)⁻¹).1.re = nF γ / 2 := by
  have e : h * qA γ * h⁻¹ * (h * qB γ * h⁻¹)⁻¹ = h * (qA γ * (qB γ)⁻¹) * h⁻¹ := by group
  rw [e, re_conj]
  exact (region γ).re_A_mul_inv_B

theorem eq_toE2 {v : E2} (hv : ‖v‖ ≤ 1) : v = toE2 (sF v) (nF v) := by
  rw [toE2_sF_nF, clip_of_norm_le hv]

theorem qA_toE2 {s n : ℝ} (h : Region s n) : qA (toE2 s n) = h.A := by
  refine Subtype.ext ?_
  show pA (sF (toE2 s n)) (nF (toE2 s n)) = pA s n
  rw [h.sF_toE2, h.nF_toE2]

theorem qB_toE2 {s n : ℝ} (h : Region s n) : qB (toE2 s n) = h.B := by
  refine Subtype.ext ?_
  show pB (sF (toE2 s n)) = pB s
  rw [h.sF_toE2]

/-- Two elements which conjugate `(A, B)` to the same pair agree up to sign. -/
theorem eq_or_eq_qM_mul {h h' : S3} {γ : E2} (hA : h * qA γ * h⁻¹ = h' * qA γ * h'⁻¹)
    (hB : h * qB γ * h⁻¹ = h' * qB γ * h'⁻¹) : h = h' ∨ h = qM * h' := by
  have key : ∀ x : S3, h * x * h⁻¹ = h' * x * h'⁻¹ → h'⁻¹ * h * x = x * (h'⁻¹ * h) := by
    intro x hx
    calc h'⁻¹ * h * x = h'⁻¹ * (h * x * h⁻¹) * h := by group
      _ = h'⁻¹ * (h' * x * h'⁻¹) * h := by rw [hx]
      _ = x * (h'⁻¹ * h) := by group
  rcases (region γ).eq_one_or_qM (key _ hA) (key _ hB) with h1 | h1
  · left
    exact (inv_mul_eq_one.1 h1).symm
  · right
    rw [qM_mul]
    exact inv_mul_eq_iff_eq_mul.1 h1

/-! ### The fibre -/

/-- The value of `v` at the zero. -/
noncomputable def v₀ : E2 := toE2 s₀ n₀

/-- The value of `γ` at the zero. -/
noncomputable def γ₀ : S1 := ⟨toE2 s₀ s₀, mem_sphere_zero_iff_norm.2 (by
  have h := norm_toE2 (s := s₀) s₀_lt
  rw [curve₁, sub_self, mul_zero, add_zero] at h
  have h0 := norm_nonneg (toE2 s₀ s₀)
  nlinarith)⟩

theorem norm_v₀ : ‖v₀‖ < 1 := by
  refine norm_lt_one_of_ne ?_
  unfold v₀
  rw [region₀.sF_toE2, region₀.nF_toE2]
  exact strict₀.ne

theorem exists_h₀ : ∃ q : S3, q * qA γ₀.1 * q⁻¹ = qA v₀ * qB v₀ ∧ q * qB γ₀.1 * q⁻¹ = qB v₀ := by
  unfold v₀
  show ∃ q : S3, q * qA (toE2 s₀ s₀) * q⁻¹ = _ ∧ q * qB (toE2 s₀ s₀) * q⁻¹ = _
  rw [qA_toE2 region₀, qB_toE2 region₀, qA_toE2 region₁, qB_toE2 region₁]
  exact exists_conj region₀ region₁ rfl

/-- The value of `h` at the zero. -/
noncomputable def h₀ : S3 := exists_h₀.choose

/-- The zero `(h₀, (v₀, γ₀), 1)`. -/
noncomputable def basePt (k : ℕ) : Y k := (h₀, (v₀, γ₀), 1)

/-- Continuity of `(z, h, w) ↦ (γ(z) h, w)`, for arbitrary spaces. -/
theorem continuous_mul_fst {H Z W : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace Z] [TopologicalSpace W] {γ : Z → H} (hγ : Continuous γ) :
    Continuous fun p : Z × (H × W) => (γ p.1 * p.2.1, p.2.2) := by fun_prop

/-- `(h, x, τ) ↦ (g h, x, τ)`. -/
noncomputable def leftMul (k : ℕ) (g : S3) : C(Y k, Y k) :=
  ⟨fun y => (g * y.1, y.2), ((continuous_const_mul g).comp continuous_fst).prodMk continuous_snd⟩

theorem fW_W₁_comp_leftMul (k : ℕ) : (fW (W₁ k)).comp (leftMul k qM) = fW (W₁ k) := by
  ext1 y
  show fW (W₁ k) (qM * y.1, y.2) = fW (W₁ k) y
  funext i
  match i with
  | Sum.inl 0 => rw [fW_W₁_fst, fW_W₁_fst, conj_qM_mul]
  | Sum.inl 1 => rw [fW_W₁_snd, fW_W₁_snd, conj_qM_mul]
  | Sum.inr j => rw [fW_W₁_inr, fW_W₁_inr]

theorem fW_W₁_basePt (k : ℕ) : fW (W₁ k) (basePt k) = 1 := by
  obtain ⟨h1, h2⟩ := exists_h₀.choose_spec
  funext i
  match i with
  | Sum.inl 0 =>
    rw [fW_W₁_fst]
    exact mul_inv_eq_one.2 h1.symm
  | Sum.inl 1 =>
    rw [fW_W₁_snd]
    exact mul_inv_eq_one.2 h2.symm
  | Sum.inr j => exact fW_W₁_inr _ j

/-- A zero has the coordinates `v₀, γ₀`, and `τ = 1`. -/
theorem zero_coords {k : ℕ} {y : Y k} (hy : fW (W₁ k) y = 1) : y.2.1.1 = v₀ ∧ y.2.1.2 = γ₀ ∧ y.2.2 = 1 := by
  have hc : qA y.2.1.1 * qB y.2.1.1 = y.1 * qA y.2.1.2.1 * y.1⁻¹ :=
    mul_inv_eq_one.1 ((fW_W₁_fst y).symm.trans (congrFun hy _))
  have hd : qB y.2.1.1 = y.1 * qB y.2.1.2.1 * y.1⁻¹ :=
    mul_inv_eq_one.1 ((fW_W₁_snd y).symm.trans (congrFun hy _))
  have t1 := congrArg (fun q : S3 => q.1.re) hc
  have t2 := congrArg (fun q : S3 => q.1.re) hd
  have t3 := re_c_mul_inv_d y.1 y.2.1.2.1
  rw [← hc, ← hd, mul_inv_cancel_right, re_qA] at t3
  simp only [re_conj, re_qA, re_qB] at t1 t2
  have t1' : (sF y.2.1.1 ^ 2 - nF y.2.1.1) / 2 = sF y.2.1.2.1 / 2 :=
    (region y.2.1.1).re_A_mul_B.symm.trans t1
  have hcur := on_curve (norm_S1 y.2.1.2).ge
  obtain ⟨e1, e2⟩ := zero_unique (region y.2.1.1) hcur (region y.2.1.2.1).lt (by linarith) (by linarith) (by linarith)
  have hv : ‖y.2.1.1‖ < 1 := by
    refine norm_lt_one_of_ne ?_
    rw [e1, e2]
    exact strict₀.ne
  refine ⟨?_, Subtype.ext ?_, funext fun j => (fW_W₁_inr y j).symm.trans (congrFun hy _)⟩
  · rw [eq_toE2 hv.le, e1, e2]
    rfl
  · rw [eq_toE2 (norm_S1 y.2.1.2).le]
    show _ = toE2 s₀ s₀
    congr 1 <;> linarith

theorem fibre_fW_W₁ (k : ℕ) :
    fW (W₁ k) ⁻¹' ({1} : Set (X k)) = {basePt k, leftMul k qM (basePt k)} := by
  ext y
  constructor
  · intro hy
    have hy' : fW (W₁ k) y = 1 := hy
    obtain ⟨hv, hγ, hτ⟩ := zero_coords hy'
    have hc : qA y.2.1.1 * qB y.2.1.1 = y.1 * qA y.2.1.2.1 * y.1⁻¹ :=
      mul_inv_eq_one.1 ((fW_W₁_fst y).symm.trans (congrFun hy' _))
    have hd : qB y.2.1.1 = y.1 * qB y.2.1.2.1 * y.1⁻¹ :=
      mul_inv_eq_one.1 ((fW_W₁_snd y).symm.trans (congrFun hy' _))
    rw [hv, hγ] at hc hd
    obtain ⟨h1, h2⟩ := exists_h₀.choose_spec
    have h2' : y.2 = (basePt k).2 := Prod.ext (Prod.ext hv hγ) hτ
    rcases eq_or_eq_qM_mul (hc.symm.trans h1.symm) (hd.symm.trans h2.symm) with hh | hh
    · left
      exact Prod.ext hh h2'
    · right
      exact Prod.ext hh h2'
  · rintro (hy | hy)
    · rw [hy]
      exact fW_W₁_basePt k
    · have hy' : y = leftMul k qM (basePt k) := hy
      rw [hy']
      exact (DFunLike.congr_fun (fW_W₁_comp_leftMul k) (basePt k)).trans (fW_W₁_basePt k)

/-! ### The map is a local homeomorphism at the zero -/

/-- `y ↦ ((s, n), (u, v))` with `u = (abc⁻¹)⁻¹`, `v = (bd⁻¹)⁻¹`. -/
noncomputable def coords {k : ℕ} (y : Y k) : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ]) :=
  ((sF y.2.1.1, nF y.2.1.1), ((fW (W₁ k) y (Sum.inl 0))⁻¹.1, (fW (W₁ k) y (Sum.inl 1))⁻¹.1))

theorem continuous_coords (k : ℕ) : Continuous (coords (k := k)) := by
  have h1 : Continuous fun y : Y k => y.2.1.1 := continuous_fst.comp (continuous_fst.comp continuous_snd)
  have h2 (i : Idx k) : Continuous fun y : Y k => (fW (W₁ k) y i)⁻¹.1 :=
    continuous_subtypeVal.comp ((continuous_apply i).comp (fW (W₁ k)).continuous).inv
  exact ((continuous_sF.comp h1).prodMk (continuous_nF.comp h1)).prodMk ((h2 _).prodMk (h2 _))

theorem coords_basePt (k : ℕ) : coords (basePt k) = ((s₀, n₀), (1, 1)) := by
  unfold coords
  rw [fW_W₁_basePt]
  show ((sF (toE2 s₀ n₀), nF (toE2 s₀ n₀)), (((1 : S3)⁻¹).1, ((1 : S3)⁻¹).1)) = _
  rw [region₀.sF_toE2, region₀.nF_toE2, inv_one]
  rfl

/-- The two equations hold on all of `Y k`. -/
theorem eqs_coords {k : ℕ} (y : Y k) : eqs (coords y) = 0 := by
  set c := y.1 * qA y.2.1.2.1 * y.1⁻¹ with hc
  set d := y.1 * qB y.2.1.2.1 * y.1⁻¹ with hd
  have e1 : (fW (W₁ k) y (Sum.inl 0))⁻¹ * (qA y.2.1.1 * qB y.2.1.1) = c := by
    rw [fW_W₁_fst, ← hc]
    group
  have e2 : (fW (W₁ k) y (Sum.inl 1))⁻¹ * qB y.2.1.1 = d := by
    rw [fW_W₁_snd, ← hd]
    group
  have e3 : (fW (W₁ k) y (Sum.inl 0))⁻¹ * qA y.2.1.1 * (fW (W₁ k) y (Sum.inl 1))⁻¹⁻¹ = c * d⁻¹ := by
    rw [fW_W₁_fst, fW_W₁_snd, ← hc, ← hd]
    group
  have f1 : ((fW (W₁ k) y (Sum.inl 0))⁻¹.1 * ((qA y.2.1.1).1 * (qB y.2.1.1).1)).re = sF y.2.1.2.1 / 2 :=
    (congrArg (fun q : S3 => q.1.re) e1).trans (by rw [hc]; exact re_conj _ _)
  have f2 : ((fW (W₁ k) y (Sum.inl 1))⁻¹.1 * (qB y.2.1.1).1).re = sF y.2.1.2.1 / 2 :=
    (congrArg (fun q : S3 => q.1.re) e2).trans (by rw [hd]; exact re_conj _ _)
  have f3 : ((fW (W₁ k) y (Sum.inl 0))⁻¹.1 * (qA y.2.1.1).1 * star (fW (W₁ k) y (Sum.inl 1))⁻¹.1).re =
      nF y.2.1.2.1 / 2 := by
    rw [← coe_inv_S3]
    exact (congrArg (fun q : S3 => q.1.re) e3).trans (re_c_mul_inv_d _ _)
  show (2 * ((fW (W₁ k) y (Sum.inl 0))⁻¹.1 * ((qA y.2.1.1).1 * (qB y.2.1.1).1)).re -
      2 * ((fW (W₁ k) y (Sum.inl 1))⁻¹.1 * (qB y.2.1.1).1).re,
    crv (2 * ((fW (W₁ k) y (Sum.inl 1))⁻¹.1 * (qB y.2.1.1).1).re)
      (2 * ((fW (W₁ k) y (Sum.inl 0))⁻¹.1 * (qA y.2.1.1).1 * star (fW (W₁ k) y (Sum.inl 1))⁻¹.1).re)) = 0
  rw [f1, f2, f3, sub_self, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
  refine Prod.ext rfl ?_
  show crv _ _ = 0
  unfold crv
  rw [on_curve (norm_S1 y.2.1.2).ge, sub_self]

/-- `f` is injective near the zero. -/
theorem exists_injOn_fW_W₁ (k : ℕ) :
    ∃ O : Set (Y k), IsOpen O ∧ basePt k ∈ O ∧ Set.InjOn (fW (W₁ k)) O := by
  obtain ⟨O, hO, hinj⟩ := eqs_injective
  have hO' : coords ⁻¹' O ∈ 𝓝 (basePt k) := by
    refine (continuous_coords k).continuousAt.preimage_mem_nhds ?_
    rw [coords_basePt]
    exact hO
  have hv : {y : Y k | ‖y.2.1.1‖ < 1} ∈ 𝓝 (basePt k) := by
    have h1 : Continuous fun y : Y k => ‖y.2.1.1‖ :=
      (continuous_fst.comp (continuous_fst.comp continuous_snd)).norm
    exact (isOpen_lt h1 continuous_const).mem_nhds norm_v₀
  have hr : {y : Y k | 0 < (h₀⁻¹ * y.1).1.re} ∈ 𝓝 (basePt k) := by
    have h1 : Continuous fun y : Y k => (h₀⁻¹ * y.1).1.re :=
      Quaternion.continuous_re.comp (continuous_subtypeVal.comp ((continuous_const_mul h₀⁻¹).comp continuous_fst))
    refine (isOpen_lt continuous_const h1).mem_nhds ?_
    show 0 < (h₀⁻¹ * h₀).1.re
    rw [inv_mul_cancel]
    show (0 : ℝ) < (1 : ℍ[ℝ]).re
    rw [Quaternion.re_one]
    exact one_pos
  obtain ⟨U, hU, hUo, hUp⟩ := mem_nhds_iff.1 (Filter.inter_mem hO' (Filter.inter_mem hv hr))
  refine ⟨U, hUo, hUp, ?_⟩
  intro y hy z hz hyz
  obtain ⟨y1, y2, y3⟩ := hU hy
  obtain ⟨z1, z2, z3⟩ := hU hz
  have h1 : coords y = coords z := by
    refine hinj _ y1 _ z1 ?_ ((eqs_coords y).trans (eqs_coords z).symm)
    unfold coords
    rw [hyz]
  have hs : sF y.2.1.1 = sF z.2.1.1 := congrArg (fun q : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ]) => q.1.1) h1
  have hn : nF y.2.1.1 = nF z.2.1.1 := congrArg (fun q : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ]) => q.1.2) h1
  have hve : y.2.1.1 = z.2.1.1 := by
    rw [eq_toE2 (le_of_lt y2), eq_toE2 (le_of_lt z2), hs, hn]
  have hc : y.1 * qA y.2.1.2.1 * y.1⁻¹ = z.1 * qA z.2.1.2.1 * z.1⁻¹ := by
    have h := congrFun hyz (Sum.inl 0)
    rw [fW_W₁_fst, fW_W₁_fst, hve] at h
    exact inv_injective (mul_left_cancel h)
  have hd : y.1 * qB y.2.1.2.1 * y.1⁻¹ = z.1 * qB z.2.1.2.1 * z.1⁻¹ := by
    have h := congrFun hyz (Sum.inl 1)
    rw [fW_W₁_snd, fW_W₁_snd, hve] at h
    exact inv_injective (mul_left_cancel h)
  have hγ : y.2.1.2 = z.2.1.2 := by
    refine Subtype.ext ?_
    have t1 := congrArg (fun q : S3 => q.1.re) hc
    have t2 := re_c_mul_inv_d y.1 y.2.1.2.1
    rw [hc, hd, re_c_mul_inv_d] at t2
    simp only [re_conj, re_qA] at t1
    rw [eq_toE2 (norm_S1 y.2.1.2).le, eq_toE2 (norm_S1 z.2.1.2).le]
    congr 1 <;> linarith
  have hτ : y.2.2 = z.2.2 := funext fun j => by
    rw [← fW_W₁_inr, ← fW_W₁_inr, hyz]
  have h2 : y.2 = z.2 := Prod.ext (Prod.ext hve hγ) hτ
  rw [hγ] at hc hd
  rcases eq_or_eq_qM_mul hc hd with hh | hh
  · exact Prod.ext hh h2
  · exfalso
    have y3' : 0 < (h₀⁻¹ * y.1).1.re := y3
    have z3' : 0 < (h₀⁻¹ * z.1).1.re := z3
    rw [hh, ← mul_assoc, ← qM_mul, mul_assoc] at y3'
    have e : (qM * (h₀⁻¹ * z.1)).1.re = -(h₀⁻¹ * z.1).1.re := by
      show (qM.1 * (h₀⁻¹ * z.1).1).re = _
      rw [coe_qM, neg_one_mul, Quaternion.re_neg]
    rw [e] at y3'
    linarith

theorem isLocalHomeomorphOn_fW_W₁ (k : ℕ) : IsLocalHomeomorphOn (fW (W₁ k)) {basePt k} := by
  obtain ⟨O, hO, hp, hinj⟩ := exists_injOn_fW_W₁ k
  have h := hO.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := EY k) (F := EX k)
    (fW (W₁ k)).continuous.continuousOn hinj ((finrank_EY k).trans (finrank_EX k).symm)
  refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 ?_
  rintro x rfl
  exact ⟨O, hO.mem_nhds hp, h⟩

/-! ### `h ↦ -h` is homotopic to the identity -/

noncomputable def homotopyLeftMul (k : ℕ) (g : S3) (γ : Path 1 g) :
    (ContinuousMap.id (Y k)).Homotopy (leftMul k g) where
  toFun p := (γ p.1 * p.2.1, p.2.2)
  continuous_toFun := continuous_mul_fst γ.continuous
  map_zero_left y := by
    show (γ 0 * y.1, y.2) = y
    rw [γ.source, one_mul]
  map_one_left y := by
    show (γ 1 * y.1, y.2) = (g * y.1, y.2)
    rw [γ.target]

theorem isCompact_fibre_homotopyLeftMul (k : ℕ) (g : S3) (γ : Path 1 g) (p : Y k) :
    IsCompact (homotopyLeftMul k g γ ⁻¹' {p}) := by
  have hc : IsCompact ((Set.univ : Set I) ×ˢ
      ((Set.univ : Set S3) ×ˢ ({p.2} : Set ((E2 × S1) × (Fin k → S3))))) :=
    isCompact_univ.prod (isCompact_univ.prod isCompact_singleton)
  refine hc.of_isClosed_subset
    (isClosed_singleton.preimage (homotopyLeftMul k g γ).continuous) fun q hq => ?_
  have hq' : homotopyLeftMul k g γ q = p := hq
  have h2 := congrArg (fun r : Y k => r.2) hq'
  exact ⟨Set.mem_univ _, Set.mem_univ _, h2⟩

/-! ### Conclusion -/

/-- The local degree of `f_{W₁}` at `1` is `±2`, for all orientations. -/
theorem localDegree_W₁ (k : ℕ) (o : HomologicalOrientation (Y k) (EY k) (dimY k))
    (o' : HomologicalOrientation (X k) (EX k) (dimY k)) :
    o.localDegree o' (finrank_EY k) (fW (W₁ k)) 1 = 2 ∨
      o.localDegree o' (finrank_EY k) (fW (W₁ k)) 1 = -2 := by
  have γ : Path (1 : S3) qM := PathConnectedSpace.somePath 1 qM
  refine localDegree_of_two_points o o' (finrank_EY k) (finrank_EX k) (fW (W₁ k)) (leftMul k qM)
    (fW_W₁_comp_leftMul k) (fibre_fW_W₁ k) ?_ (isLocalHomeomorphOn_fW_W₁ k) ?_
    (homotopyLeftMul k qM γ) (isCompact_fibre_homotopyLeftMul k qM γ _)
  · intro h
    have h1 : h₀ = qM * h₀ := congrArg Prod.fst h
    exact qM_ne_one (mul_eq_right.1 h1.symm)
  · ext y
    constructor
    · intro hy
      have hy' : (qM * y.1, y.2) = (qM * (basePt k).1, (basePt k).2) := hy
      have h1 : qM * y.1 = qM * (basePt k).1 := (Prod.mk.inj hy').1
      have h2 : y.2 = (basePt k).2 := (Prod.mk.inj hy').2
      exact Prod.ext (mul_left_cancel h1) h2
    · intro hy
      exact congrArg (leftMul k qM) hy

/-- The invariant of `(P₁, t₁, …, t_k)` does not vanish. -/
theorem p₁Nonvanishing : P₁Nonvanishing := by
  intro k
  obtain ⟨o⟩ := nonempty_orientation_Y k
  obtain ⟨o'⟩ := nonempty_orientation_X k
  refine not_van_of_localDegree_ne_zero o o' (finrank_EY k) (finrank_EX k)
    (preimage_subset_K (isLift_W₁ k) (normallyGenerates_stab normallyGenerates_P₁ k)) ?_
  rcases localDegree_W₁ k o o' with h | h <;> rw [h] <;> norm_num

end RelativeAC
