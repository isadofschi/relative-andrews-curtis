/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Lift.Abstract
import RelativeAC.Lift.Reduce
import RelativeAC.Lift.Letters

/-!
# Independence of the lift

`liftIndependence : LiftIndependence`. Let `W` be a lift of a normally generating tuple `w`, and let `u` be
another lift of `w i`. On `P = S³ × (S² × S¹) × (S³)^k` let `F(h, (ρ, x), γ, τ)` be `f_W(h, (x, γ), τ)` with the `i`-th
entry replaced by the value of `u` if `ρ < 0`. The two sheets `ℝ² → S²` carry `F` to `f_W` and to `f_{W'}`, where
`W' = update W i u`. The entries `j ≠ i` of `F` are values of one word `W j` on all of `P`; contracting the
letters (move `x` and `γ` to `0`, and `(c, d)` to `(1, 1)`) makes them functions of `τ` alone. So `F` factors up to homotopy
through `S³ × (S³)^k`, whose homology vanishes in degree `3k + 6`.
-/

open Function TauCeti

namespace RelativeAC.Lift

/-- `S³ × (S² × S¹) × (S³)^k`. -/
abbrev P (k : ℕ) : Type := S3 × (S2 × S1) × (Fin k → S3)

/-- The projection `(h, (ρ, x), γ, τ) ↦ (h, (x, γ), τ)`. -/
def pr {k : ℕ} (p : P k) : Y k := (p.1, (p.2.1.1.1.2, p.2.1.2), p.2.2)

theorem continuous_disc (k : ℕ) : Continuous fun p : P k => p.2.1.1.1.2 :=
  continuous_snd.comp (continuous_subtypeVal.comp (continuous_fst.comp (continuous_fst.comp continuous_snd)))

theorem continuous_height' (k : ℕ) : Continuous fun p : P k => p.2.1.1.1.1 :=
  continuous_fst.comp (continuous_subtypeVal.comp (continuous_fst.comp (continuous_fst.comp continuous_snd)))

theorem continuous_circle (k : ℕ) : Continuous fun p : P k => p.2.1.2 :=
  continuous_snd.comp (continuous_fst.comp continuous_snd)

theorem continuous_pr (k : ℕ) : Continuous (pr : P k → Y k) :=
  continuous_fst.prodMk (((continuous_disc k).prodMk (continuous_circle k)).prodMk
    (continuous_snd.comp continuous_snd))

/-! ### The glued entry -/

/-- The value of `v` for `ρ ≥ 0`, of `u` for `ρ < 0`. -/
noncomputable def entry {k : ℕ} (v u : Word k) (p : P k) : S3 :=
  if 0 ≤ p.2.1.1.1.1 then evW (pr p) v else evW (pr p) u

theorem continuous_entry {k : ℕ} {v u : Word k} (hvu : proj k v = proj k u) :
    Continuous (entry v u) := by
  have hre : Continuous fun p : P k => p.2.1.1.1.1 := continuous_height' k
  refine Continuous.if_le ((continuous_evW v).comp (continuous_pr k))
    ((continuous_evW u).comp (continuous_pr k)) continuous_const hre fun p hp => ?_
  have hn : 1 ≤ ‖(pr p).2.1.1‖ := (norm_of_re hp.symm).ge
  show evW (pr p) v = evW (pr p) u
  rw [← evG_proj (pr p) hn, ← evG_proj (pr p) hn, hvu]

/-- The glued map `F : P → X`. -/
noncomputable def glued {k : ℕ} (W : Idx k → Word k) (i : Idx k) (u : Word k)
    (hu : proj k (W i) = proj k u) : C(P k, X k) where
  toFun p := update (fW W (pr p)) i (entry (W i) u p)
  continuous_toFun :=
    Continuous.update (f := fun p : P k => fW W (pr p)) ((fW W).continuous.comp (continuous_pr k)) i
      (continuous_entry hu)

/-! ### The homotopy -/

/-- The words `W j` with the letters contracted: a function of `τ`. -/
noncomputable def endMap {k : ℕ} (W : Idx k → Word k) (i : Idx k) : C(S3 × (Fin k → S3), X k) where
  toFun q := update (fun j => evL (qA 0) (qB 0) 1 1 q.2 (W j)) i q.1
  continuous_toFun := by
    have h : Continuous fun q : S3 × (Fin k → S3) => fun j => evL (qA 0) (qB 0) 1 1 q.2 (W j) :=
      continuous_pi fun j => continuous_evL continuous_const continuous_const continuous_const
        continuous_const continuous_snd (W j)
    exact h.update i continuous_fst

/-- `p ↦ (F_i(p), τ)`. -/
noncomputable def toTarget {k : ℕ} {v u : Word k} (hvu : proj k v = proj k u) :
    C(P k, S3 × (Fin k → S3)) :=
  ⟨fun p => (entry v u p, p.2.2),
    (continuous_entry hvu).prodMk (continuous_snd.comp continuous_snd)⟩

/-- The path `h·g((1-s)γ)·g(0)⁻¹·p(s)·h⁻¹` from `h g(γ) h⁻¹` to `1`, for a path `p` from `g(0)` to `1`. -/
noncomputable def shrink (g : E2 → S3) (p : Path (g 0) 1) (h : S3) (γ : E2) (s : unitInterval) : S3 :=
  h * (g ((1 - (s : ℝ)) • γ) * (g 0)⁻¹ * p s) * h⁻¹

theorem shrink_zero (g : E2 → S3) (p : Path (g 0) 1) (h : S3) (γ : E2) :
    shrink g p h γ 0 = h * g γ * h⁻¹ := by
  unfold shrink
  rw [p.source, Set.Icc.coe_zero, sub_zero, one_smul, inv_mul_cancel_right]

theorem shrink_one (g : E2 → S3) (p : Path (g 0) 1) (h : S3) (γ : E2) : shrink g p h γ 1 = 1 := by
  unfold shrink
  rw [p.target, Set.Icc.coe_one, sub_self, zero_smul, mul_inv_cancel, mul_one, mul_one, mul_inv_cancel]

/-- Continuity of `shrink`, for an arbitrary topological group (to keep elaboration cheap). -/
theorem continuous_shrink_aux {H Q : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace Q] {h g p : Q → H} (hh : Continuous h) (hg : Continuous g) (hp : Continuous p) (u : H) :
    Continuous fun q => h q * (g q * u * p q) * (h q)⁻¹ := by fun_prop

/-- The value of `W j` at time `s` of the contraction. -/
noncomputable def contr {k : ℕ} (γA : Path (qA 0) 1) (γB : Path (qB 0) 1) (w : Word k)
    (q : unitInterval × P k) : S3 :=
  evL (qA ((1 - (q.1 : ℝ)) • q.2.2.1.1.1.2)) (qB ((1 - (q.1 : ℝ)) • q.2.2.1.1.1.2))
    (shrink qA γA q.2.1 q.2.2.1.2.1 q.1) (shrink qB γB q.2.1 q.2.2.1.2.1 q.1) q.2.2.2 w

theorem continuous_contr {k : ℕ} (γA : Path (qA 0) 1) (γB : Path (qB 0) 1) (w : Word k) :
    Continuous (contr (k := k) γA γB w) := by
  have hs : Continuous fun q : unitInterval × P k => q.1 := continuous_fst
  have hh : Continuous fun q : unitInterval × P k => q.2.1 := continuous_fst.comp continuous_snd
  have hv : Continuous fun q : unitInterval × P k => q.2.2.1.1.1.2 := (continuous_disc k).comp continuous_snd
  have hγ : Continuous fun q : unitInterval × P k => q.2.2.1.2.1 :=
    continuous_subtypeVal.comp ((continuous_circle k).comp continuous_snd)
  have ht : Continuous fun q : unitInterval × P k => q.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hr : Continuous fun q : unitInterval × P k => 1 - (q.1 : ℝ) :=
    continuous_const.sub (continuous_subtypeVal.comp hs)
  exact continuous_evL (continuous_qA.comp (hr.smul hv)) (continuous_qB.comp (hr.smul hv))
    (continuous_shrink_aux hh (continuous_qA.comp (hr.smul hγ)) (γA.continuous.comp hs) _)
    (continuous_shrink_aux hh (continuous_qB.comp (hr.smul hγ)) (γB.continuous.comp hs) _) ht w

theorem contr_zero {k : ℕ} (γA : Path (qA 0) 1) (γB : Path (qB 0) 1) (w : Word k) (p : P k) :
    contr γA γB w (0, p) = evW (pr p) w := by
  rw [evW_eq_evL]
  show evL (qA ((1 - ((0 : unitInterval) : ℝ)) • p.2.1.1.1.2)) (qB ((1 - ((0 : unitInterval) : ℝ)) • p.2.1.1.1.2))
    (shrink qA γA p.1 p.2.1.2.1 0) (shrink qB γB p.1 p.2.1.2.1 0) p.2.2 w =
      evL (qA p.2.1.1.1.2) (qB p.2.1.1.1.2) (p.1 * qA p.2.1.2.1 * p.1⁻¹) (p.1 * qB p.2.1.2.1 * p.1⁻¹) p.2.2 w
  rw [shrink_zero, shrink_zero, Set.Icc.coe_zero, sub_zero, one_smul]

theorem contr_one {k : ℕ} (γA : Path (qA 0) 1) (γB : Path (qB 0) 1) (w : Word k) (p : P k) :
    contr γA γB w (1, p) = evL (qA 0) (qB 0) 1 1 p.2.2 w := by
  show evL (qA ((1 - ((1 : unitInterval) : ℝ)) • p.2.1.1.1.2)) (qB ((1 - ((1 : unitInterval) : ℝ)) • p.2.1.1.1.2))
    (shrink qA γA p.1 p.2.1.2.1 1) (shrink qB γB p.1 p.2.1.2.1 1) p.2.2 w = _
  rw [shrink_one, shrink_one, Set.Icc.coe_one, sub_self, zero_smul]

/-- `F` factors up to homotopy through `S³ × (S³)^k`. -/
theorem glued_homotopic {k : ℕ} (W : Idx k → Word k) (i : Idx k) (u : Word k)
    (hu : proj k (W i) = proj k u) :
    (glued W i u hu).Homotopic ((endMap W i).comp (toTarget hu)) := by
  have := pathConnectedSpace_S3
  let γA : Path (qA 0) 1 := PathConnectedSpace.somePath _ _
  let γB : Path (qB 0) 1 := PathConnectedSpace.somePath _ _
  have hc : Continuous fun q : unitInterval × P k => fun j => contr γA γB (W j) q :=
    continuous_pi fun j => continuous_contr γA γB (W j)
  refine ⟨{ toFun := fun q => update (fun j => contr γA γB (W j) q) i (entry (W i) u q.2)
            continuous_toFun := hc.update i ((continuous_entry hu).comp continuous_snd)
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩
  · show update (fun j => contr γA γB (W j) (0, p)) i (entry (W i) u p) =
      update (fW W (pr p)) i (entry (W i) u p)
    exact congrArg (fun f : X k => update f i (entry (W i) u p)) (funext fun j => contr_zero γA γB (W j) p)
  · show update (fun j => contr γA γB (W j) (1, p)) i (entry (W i) u p) =
      update (fun j => evL (qA 0) (qB 0) 1 1 p.2.2 (W j)) i (entry (W i) u p)
    exact congrArg (fun f : X k => update f i (entry (W i) u p)) (funext fun j => contr_one γA γB (W j) p)

/-! ### The sheets -/

/-- The sheet `(h, (x, γ), τ) ↦ (h, (ε√(1 - |clip x|²), clip x), γ, τ)`. -/
noncomputable def sheetMap (k : ℕ) (ε : ℝ) (hε : ε ^ 2 = 1) : C(Y k, P k) where
  toFun y := (y.1, (sheet ε hε y.2.1.1, y.2.1.2), y.2.2)
  continuous_toFun := by
    have h1 : Continuous fun y : Y k => y.2.1.1 := continuous_fst.comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun y : Y k => y.2.1.2 := continuous_snd.comp (continuous_fst.comp continuous_snd)
    have h3 : Continuous fun y : Y k => y.2.2 := continuous_snd.comp continuous_snd
    exact continuous_fst.prodMk ((((continuous_sheet ε hε).comp h1).prodMk h2).prodMk h3)

theorem evW_pr_sheetMap {k : ℕ} (ε : ℝ) (hε : ε ^ 2 = 1) (y : Y k) (w : Word k) :
    evW (pr (sheetMap k ε hε y)) w = evW y w :=
  evW_clip y.1 y.2.1.1 y.2.1.2 y.2.2 w

/-- The set `ρ ≠ 0`. -/
def offEquator (k : ℕ) : Set (P k) := {p | p.2.1.1.1.1 ≠ 0}

theorem sheetMap_preimage (k : ℕ) (ε : ℝ) (hε : ε ^ 2 = 1) :
    sheetMap k ε hε ⁻¹' offEquator k ⊆ K k := by
  intro y hy
  by_contra hx
  have hx' : 1 ≤ ‖y.2.1.1‖ := (not_le.1 hx).le
  refine hy ?_
  show ε * height y.2.1.1 = 0
  rw [height_of_le hx', mul_zero]

/-- The upper sheet carries `F` to `f_W`. -/
theorem glued_upper {k : ℕ} (W : Idx k → Word k) (i : Idx k) (u : Word k)
    (hu : proj k (W i) = proj k u) (h1 : (1 : ℝ) ^ 2 = 1) :
    fW W = (glued W i u hu).comp (sheetMap k 1 h1) := by
  ext1 y
  have hre : 0 ≤ (sheetMap k 1 h1 y).2.1.1.1.1 := by
    show 0 ≤ 1 * height y.2.1.1
    rw [one_mul]
    exact height_nonneg _
  show fW W y = update (fW W (pr (sheetMap k 1 h1 y))) i (entry (W i) u (sheetMap k 1 h1 y))
  have he : entry (W i) u (sheetMap k 1 h1 y) = evW y (W i) := by
    unfold entry
    rw [ite_eq_left hre, evW_pr_sheetMap]
  rw [he]
  funext l
  by_cases hl : l = i
  · rw [hl, update_self, fW_apply]
  · rw [update_of_ne hl, fW_apply, fW_apply, evW_pr_sheetMap]

/-- The lower sheet carries `F` to `f_{W'}`. -/
theorem glued_lower {k : ℕ} (W : Idx k → Word k) (i : Idx k) (u : Word k)
    (hu : proj k (W i) = proj k u) (h1 : (-1 : ℝ) ^ 2 = 1) :
    fW (update W i u) = (glued W i u hu).comp (sheetMap k (-1) h1) := by
  ext1 y
  have he : entry (W i) u (sheetMap k (-1) h1 y) = evW y u := by
    unfold entry
    by_cases hre : 0 ≤ (sheetMap k (-1) h1 y).2.1.1.1.1
    · have h0 : (sheetMap k (-1) h1 y).2.1.1.1.1 = 0 := by
        refine le_antisymm ?_ hre
        show -1 * height y.2.1.1 ≤ 0
        linarith [height_nonneg y.2.1.1]
      have hn : 1 ≤ ‖(pr (sheetMap k (-1) h1 y)).2.1.1‖ := (norm_of_re h0).ge
      rw [ite_eq_left hre, ← evG_proj _ hn, hu, evG_proj _ hn, evW_pr_sheetMap]
    · rw [ite_eq_right hre, evW_pr_sheetMap]
  show fW (update W i u) y =
    update (fW W (pr (sheetMap k (-1) h1 y))) i (entry (W i) u (sheetMap k (-1) h1 y))
  rw [he, fW_update]
  refine congrArg (fun f : X k => update f i (evW y u)) (funext fun l => ?_)
  rw [fW_apply, fW_apply, evW_pr_sheetMap]

/-! ### Conclusion -/

/-- Changing the lift of one entry does not change the induced map. -/
theorem localHomologyMap_fW_update {k : ℕ} {w : Idx k → GF k} (hw : NormallyGenerates w)
    (W : Idx k → Word k) (i : Idx k) (u : Word k) (hW : IsLift W w) (hu : proj k u = w i)
    (h : fW W ⁻¹' ({1} : Set (X k)) ⊆ K k) (h' : fW (update W i u) ⁻¹' ({1} : Set (X k)) ⊆ K k) :
    localHomologyMap coeffZ (fW W) h (dimY k) =
      localHomologyMap coeffZ (fW (update W i u)) h' (dimY k) := by
  have hu' : proj k (W i) = proj k u := (hW i).trans hu.symm
  have hp : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hF : glued W i u hu' ⁻¹' ({1} : Set (X k)) ⊆ offEquator k := by
    intro p hp1 h0
    have hn : 1 ≤ ‖(pr p).2.1.1‖ := (norm_of_re h0).ge
    refine fW_ne_one hW hw hn ?_
    have hg : update (fW W (pr p)) i (entry (W i) u p) = 1 := hp1
    have he : entry (W i) u p = fW W (pr p) i := ite_eq_left (le_of_eq h0.symm)
    rw [he, update_eq_self] at hg
    exact hg
  exact localHomologyMap_eq_of_glued coeffZ (sheetMap k 1 hp) (sheetMap k (-1) hm)
    (sheetMap_preimage k 1 hp) (sheetMap_preimage k (-1) hm)
    (fun y hy => by
      have hx : 1 ≤ ‖y.2.1.1‖ := (not_le.1 hy).le
      show ((y.1, (sheet 1 hp y.2.1.1, y.2.1.2), y.2.2) : P k) = (y.1, (sheet (-1) hm y.2.1.1, y.2.1.2), y.2.2)
      rw [sheet_eq_of_le 1 (-1) hp hm hx])
    (glued W i u hu') hF (toTarget hu') (endMap W i) (glued_homotopic W i u hu') (3 * k + 5)
    (isZero_homology_target k (by omega) coeffZ) (fW W) (fW (update W i u)) (glued_upper W i u hu' hp)
    (glued_lower W i u hu' hm) h h'

end RelativeAC.Lift

namespace RelativeAC

/-- The invariant does not depend on the lift. -/
theorem liftIndependence : LiftIndependence :=
  Lift.van_of_lifts fun k w hw W i u hW hu hV h' => by
    have h := preimage_subset_K hW hw
    rw [← Lift.localHomologyMap_fW_update hw W i u hW hu h h']
    exact hV h

end RelativeAC
