/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Cells.Basic
import RelativeAC.Top.Cells.GenClass
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The boundary class of a 2-cell, read in the punctured cell

* `infCyc_square`: the boundary of the square has infinite cyclic fundamental group; `halfEquiv`: `s ↦ s/2` is a homotopy
  equivalence from the unit sphere to the punctured open ball.
* `AttachedCell.image_bdryClass`: let `x` be the centre of the cell. The inclusion `Z → Y ∖ x` maps the boundary classes onto
  the classes of the inclusion of the punctured open cell `(Y ∖ Z) ∖ x → Y ∖ x`. The right side does not mention the
  characteristic map.
* `AttachedCell.recentre`: the centre can be moved to any point of the open cell without a change of the attaching map, by
  `v ↦ v + (1 - ‖v‖) a`.
* `cellClassStatement` (I1).
-/

open Set Metric Topology unitInterval TauCeti

namespace RelativeAC.Top

/-! ### The boundary of the square and the punctured ball -/

theorem infCyc_circle : InfCyc Circle :=
  ⟨inferInstance, fun t => ⟨Circle.fundamentalGroupMulEquiv t⟩⟩

theorem infCyc_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) : InfCyc (sphere (0 : E) 1) :=
  infCyc_circle.of_homotopyEquiv
    ((sphereHomeomorphOfFinrankEq (F := ℂ) (hE.trans Complex.finrank_real_complex.symm)).trans
      Circle.homeomorphSphere.symm).toHomotopyEquiv

theorem infCyc_square : InfCyc (sphere (0 : Fin 2 → ℝ) 1) := infCyc_sphere (by simp)

/-- Scaling `sphere 0 1 → sphere 0 (1/2)`. -/
noncomputable def halfHomeo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    sphere (0 : E) 1 ≃ₜ sphere (0 : E) (1 / 2) where
  toFun s := ⟨(1 / 2 : ℝ) • (s : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere s]
    norm_num⟩
  invFun s := ⟨(2 : ℝ) • (s : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere s]
    norm_num⟩
  left_inv s := Subtype.ext (by simp [smul_smul])
  right_inv s := Subtype.ext (by simp [smul_smul])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `s ↦ s/2`, as a homotopy equivalence from the unit sphere to the punctured open unit ball. -/
noncomputable def halfEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.HomotopyEquiv (sphere (0 : E) 1) (ball (0 : E) 1 \ {0} : Set E) :=
  (halfHomeo E).toHomotopyEquiv.trans
    (((convex_ball (0 : E) 1).starConvex (mem_ball_self one_pos)).sphereHomotopyEquiv
      (by norm_num) (sphere_subset_ball (by norm_num)))

variable {X : Type} [TopologicalSpace X] [T2Space X] {Z Y : Set X} {n : ℕ} {Φ : (Fin n → ℝ) → X}

namespace AttachedCell

/-! ### The punctured open cell -/

/-- `Φ` as a homeomorphism from the punctured open cube to the punctured open cell. -/
noncomputable def punctCellHomeo (h : AttachedCell Z Y Φ) :
    (ball (0 : Fin n → ℝ) 1 \ {0} : Set _) ≃ₜ ((Y \ Z) \ {Φ 0} : Set X) where
  toFun v := ⟨Φ v, by
    rw [← h.cell_eq]
    exact ⟨⟨v, v.2.1, rfl⟩, fun e => v.2.2 (h.injOn v.2.1 (mem_ball_self one_pos) e)⟩⟩
  invFun x := ⟨h.cellHomeo.symm ⟨x, by
      rw [h.cell_eq]
      exact x.2.1⟩, Subtype.mem _, fun e => x.2.2 (by
      have h1 := h.coe_cellHomeo (h.cellHomeo.symm ⟨x, by
        rw [h.cell_eq]
        exact x.2.1⟩)
      rw [Homeomorph.apply_symm_apply] at h1
      rw [mem_singleton_iff] at e
      rw [e] at h1
      exact h1)⟩
  left_inv v := by
    have h1 : (⟨Φ v, ⟨v, v.2.1, rfl⟩⟩ : (Φ '' ball 0 1 : Set X)) = h.cellHomeo ⟨v, v.2.1⟩ := rfl
    apply Subtype.ext
    show ((h.cellHomeo.symm ⟨Φ v, _⟩ : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) = v
    rw [h1, Homeomorph.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    show Φ (h.cellHomeo.symm ⟨x, _⟩ : ball (0 : Fin n → ℝ) 1) = x
    rw [← h.coe_cellHomeo, Homeomorph.apply_symm_apply]
  continuous_toFun := by
    have h1 : Continuous fun v : (ball (0 : Fin n → ℝ) 1 \ {0} : Set _) => Φ v :=
      (h.continuousOn.mono (sdiff_subset.trans ball_subset_closedBall)).domRestrict
    exact h1.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtypeVal.comp (h.cellHomeo.symm.continuous.comp ?_)) _
    exact continuous_subtypeVal.subtype_mk _

/-- `s ↦ Φ(s/2)`: a homotopy equivalence from the sphere to the punctured open cell. -/
noncomputable def halfCell (h : AttachedCell Z Y Φ) :
    ContinuousMap.HomotopyEquiv (sphere (0 : Fin n → ℝ) 1) ((Y \ Z) \ {Φ 0} : Set X) :=
  (halfEquiv _).trans h.punctCellHomeo.toHomotopyEquiv

theorem coe_halfCell (h : AttachedCell Z Y Φ) (s : sphere (0 : Fin n → ℝ) 1) :
    (h.halfCell.toFun s : X) = Φ ((1 / 2 : ℝ) • (s : Fin n → ℝ)) := rfl

omit [T2Space X] in
theorem half_mem (_ : AttachedCell Z Y Φ) (t : I) (s : sphere (0 : Fin n → ℝ) 1) :
    (1 - (t : ℝ) / 2) • (s : Fin n → ℝ) ∈ closedBall (0 : Fin n → ℝ) 1 ∧
      (1 - (t : ℝ) / 2) • (s : Fin n → ℝ) ≠ 0 := by
  have h0 := t.2.1
  have h1 := t.2.2
  have h2 : ‖(1 - (t : ℝ) / 2) • (s : Fin n → ℝ)‖ = 1 - (t : ℝ) / 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere s, Real.norm_of_nonneg (by linarith), mul_one]
  constructor
  · rw [mem_closedBall_zero_iff, h2]
    linarith
  · rw [← norm_pos_iff, h2]
    linarith

omit [T2Space X] in
theorem punctCell_subset (h : AttachedCell Z Y Φ) : (Y \ Z) \ {Φ 0} ⊆ punct Y Φ :=
  h.cell_eq ▸ sdiff_subset_sdiff_left h.cell_subset

/-- The homotopy `(t, s) ↦ Φ((1 - t/2) s)` in `Y ∖ {Φ 0}`. -/
noncomputable def collar (h : AttachedCell Z Y Φ) : C(I × sphere (0 : Fin n → ℝ) 1, punct Y Φ) where
  toFun p := ⟨Φ ((1 - (p.1 : ℝ) / 2) • (p.2 : Fin n → ℝ)),
    h.apply_mem_punct (h.half_mem p.1 p.2).1 (h.half_mem p.1 p.2).2⟩
  continuous_toFun := by
    have h1 : Continuous fun p : I × sphere (0 : Fin n → ℝ) 1 =>
        (1 - (p.1 : ℝ) / 2) • (p.2 : Fin n → ℝ) := by fun_prop
    exact (h.continuousOn.comp_continuous h1 fun p => (h.half_mem p.1 p.2).1).subtype_mk _

/-- In `Y ∖ {Φ 0}`, the attaching map is homotopic to `s ↦ Φ(s/2)`. -/
theorem bdry_homotopic (h : AttachedCell Z Y Φ) :
    ((inclusionMap h.subset_punct).comp h.bdry).Homotopic
      ((inclusionMap h.punctCell_subset).comp h.halfCell.toFun) := by
  refine ⟨{ toContinuousMap := h.collar, map_zero_left := fun s => ?_, map_one_left := fun s => ?_ }⟩
  · apply Subtype.ext
    have e : (1 - ((0 : I) : ℝ) / 2) • (s : Fin n → ℝ) = s := by simp
    exact congrArg Φ e
  · apply Subtype.ext
    have e : (1 - ((1 : I) : ℝ) / 2) • (s : Fin n → ℝ) = (1 / 2 : ℝ) • (s : Fin n → ℝ) := by
      norm_num
    exact (congrArg Φ e).trans (h.coe_halfCell s).symm

/-! ### The classes in the punctured cell -/

/-- The punctured open 2-cell has infinite cyclic fundamental group. -/
theorem infCyc_punctCell {Φ : (Fin 2 → ℝ) → X} (h : AttachedCell Z Y Φ) :
    InfCyc ((Y \ Z) \ {Φ 0} : Set X) := infCyc_square.of_homotopyEquiv h.halfCell.symm

theorem pathConnectedSpace_punct (h : AttachedCell Z Y Φ) [PathConnectedSpace Z] :
    PathConnectedSpace (punct Y Φ) := h.punctEquiv.pathConnectedSpace

theorem bijective_piMap_punct (h : AttachedCell Z Y Φ) (z : Z) : Function.Bijective (piMap h.subset_punct z) :=
  h.punctEquiv.fundamentalGroup_map_bijective z

/-- Main step of `bdryClass_eq_bdryClass`, the independence of the characteristic map. -/
theorem image_bdryClass {Φ : (Fin 2 → ℝ) → X} (h : AttachedCell Z Y Φ) [PathConnectedSpace Z] {x : X}
    (hx : Φ 0 = x) (hZ : Z ⊆ Y \ {x}) (hC : (Y \ Z) \ {x} ⊆ Y \ {x}) (z : Z) :
    piMap hZ z '' h.bdryClass z = genClass (inclusionMap hC) (Set.inclusion hZ z) := by
  subst hx
  have := h.pathConnectedSpace_punct
  rw [bdryClass_eq]
  refine (genClass_map infCyc_square h.bdry (inclusionMap hZ) z (h.bijective_piMap_punct z).2).symm.trans ?_
  refine (genClass_eq_of_homotopic h.bdry_homotopic _).trans ?_
  exact genClass_comp h.infCyc_punctCell infCyc_square _ h.halfCell.toFun
    (fun s => (h.halfCell.fundamentalGroup_map_bijective s).2) _

end AttachedCell

/-! ### Moving the centre -/

/-- `v ↦ v + (1 - ‖v‖) a`. -/
noncomputable def shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a v : E) : E := v + (1 - ‖v‖) • a

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}

theorem shift_zero : shift a 0 = a := by simp [shift]

theorem shift_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) : shift a v = v := by simp [shift, hv]

theorem continuous_shift : Continuous (shift a) := by
  unfold shift
  fun_prop

theorem norm_shift_le {v : E} (hv : ‖v‖ ≤ 1) : ‖shift a v‖ ≤ ‖v‖ + (1 - ‖v‖) * ‖a‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]

theorem shift_injective (ha : ‖a‖ < 1) : Function.Injective (shift a) := by
  intro v w e
  have h1 : v - w = (‖v‖ - ‖w‖) • a := by
    have h0 : v + (1 - ‖v‖) • a = w + (1 - ‖w‖) • a := e
    calc v - w = (v + (1 - ‖v‖) • a) - w - (1 - ‖v‖) • a := by module
      _ = (‖v‖ - ‖w‖) • a := by
        rw [h0]
        module
  have h2 : ‖v - w‖ ≤ ‖v - w‖ * ‖a‖ := by
    conv_lhs => rw [h1, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le v w) (norm_nonneg a)
  have h3 : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- `shift a` maps the open ball onto itself: solve `v = y - (1 - ‖v‖) a` by the contraction principle. -/
theorem exists_shift_eq [CompleteSpace E] (ha : ‖a‖ < 1) {y : E} (hy : ‖y‖ < 1) :
    ∃ v : E, ‖v‖ < 1 ∧ shift a v = y := by
  have hc : ContractingWith ⟨‖a‖, norm_nonneg a⟩ fun v : E => y - (1 - ‖v‖) • a := by
    refine ⟨ha, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    have h1 : y - (1 - ‖v‖) • a - (y - (1 - ‖w‖) • a) = (‖v‖ - ‖w‖) • a := by module
    rw [dist_eq_norm, dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v w) (norm_nonneg a)
  have h1 : y - (1 - ‖ContractingWith.fixedPoint _ hc‖) • a = ContractingWith.fixedPoint _ hc :=
    hc.fixedPoint_isFixedPt
  set v := ContractingWith.fixedPoint _ hc
  have h2 : shift a v = y := by
    rw [shift]
    exact (sub_eq_iff_eq_add.1 h1).symm
  refine ⟨v, not_le.1 fun hv => ?_, h2⟩
  have h3 : ‖v‖ ≤ ‖y‖ + (‖v‖ - 1) * ‖a‖ := by
    have h4 : v = y + (‖v‖ - 1) • a := by
      conv_lhs => rw [← h1]
      module
    calc ‖v‖ = ‖y + (‖v‖ - 1) • a‖ := congrArg _ h4
      _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (by linarith)])
  nlinarith

end Shift

omit [T2Space X] in
/-- The centre of the cell can be moved without a change of the attaching map. -/
theorem AttachedCell.recentre (h : AttachedCell Z Y Φ) {a : Fin n → ℝ} (ha : a ∈ ball (0 : Fin n → ℝ) 1) :
    AttachedCell Z Y (Φ ∘ shift a) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hb : MapsTo (shift a) (ball (0 : Fin n → ℝ) 1) (ball 0 1) := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    have := norm_shift_le (a := a) hv.le
    nlinarith
  have hcb : MapsTo (shift a) (closedBall (0 : Fin n → ℝ) 1) (closedBall 0 1) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv ⊢
    have := norm_shift_le (a := a) hv
    nlinarith
  have him : (Φ ∘ shift a) '' ball 0 1 = Φ '' ball 0 1 := by
    rw [image_comp]
    refine congrArg _ (Subset.antisymm hb.image_subset fun y hy => ?_)
    obtain ⟨v, hv, e⟩ := exists_shift_eq ha' (mem_ball_zero_iff.1 hy)
    exact ⟨v, mem_ball_zero_iff.2 hv, e⟩
  exact
    { isClosed := h.isClosed
      continuousOn := h.continuousOn.comp continuous_shift.continuousOn hcb
      injOn := h.injOn.comp (shift_injective ha').injOn hb
      disjoint := him ▸ h.disjoint
      mapsTo := fun v hv => by
        show Φ (shift a v) ∈ Z
        rw [shift_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hv)]
        exact h.mapsTo hv
      eq_union := him ▸ h.eq_union }

omit [T2Space X] in
theorem AttachedCell.bdry_recentre (h : AttachedCell Z Y Φ) {a : Fin n → ℝ}
    (ha : a ∈ ball (0 : Fin n → ℝ) 1) : (h.recentre ha).bdry = h.bdry := by
  ext s
  show Φ (shift a s) = Φ s
  rw [shift_of_norm_eq_one (norm_eq_of_mem_sphere s)]

/-- The boundary classes do not depend on the characteristic map. -/
theorem bdryClass_eq_bdryClass {Φ Ψ : (Fin 2 → ℝ) → X} (hΦ : AttachedCell Z Y Φ) (hΨ : AttachedCell Z Y Ψ)
    [PathConnectedSpace Z] (z : Z) : hΦ.bdryClass z = hΨ.bdryClass z := by
  have h0 : Φ 0 ∈ Ψ '' ball 0 1 := by
    rw [hΨ.cell_eq, ← hΦ.cell_eq]
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  obtain ⟨a, ha, e⟩ := h0
  have h1 : (hΨ.recentre ha).bdryClass z = hΨ.bdryClass z := by
    rw [bdryClass_eq, bdryClass_eq, hΨ.bdry_recentre ha]
  have h2 : (Ψ ∘ shift a) 0 = Φ 0 := by
    show Ψ (shift a 0) = Φ 0
    rw [shift_zero, e]
  have hZ : Z ⊆ Y \ {Φ 0} := hΦ.subset_punct
  have hC : (Y \ Z) \ {Φ 0} ⊆ Y \ {Φ 0} := sdiff_subset_sdiff_left sdiff_subset
  rw [← h1]
  exact (hΦ.bijective_piMap_punct z).1.image_injective
    ((hΦ.image_bdryClass rfl hZ hC z).trans ((hΨ.recentre ha).image_bdryClass h2 hZ hC z).symm)

/-- The statement I1 of `Interface.lean`: the boundary classes of a `2`-cell. -/
theorem cellClassStatement : CellClassStatement := by
  intro X _ _ Z Y Φ Ψ hΦ hΨ z hZ
  exact ⟨genClass_nonempty infCyc_square _ _, bdryClass_eq_bdryClass hΦ hΨ z,
    fun g hg g' => mem_genClass_iff infCyc_square hg g'⟩

end RelativeAC.Top
