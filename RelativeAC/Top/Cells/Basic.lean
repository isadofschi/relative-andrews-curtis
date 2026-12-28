/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Interface
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Homotopy.Equiv

/-!
# Attached cells: topology

Let `h : AttachedCell Z Y Φ` in a Hausdorff space, for a cell of any dimension `n`.

* `AttachedCell.isClosed_total`: `Y` is closed. `AttachedCell.isOpen_cell`: the open cell is open in `Y`.
* `AttachedCell.cellHomeo`: `Φ` is a homeomorphism from the open cube onto the open cell; `isOpenEmbedding_cell`: it is an
  open embedding into `Y`.
* `AttachedCell.continuous_glue`: gluing. Let `S ⊆ Y` be any subset and `P` any space (e.g. a point, or `[0,1]`). A map on
  `S × P` is continuous if it is continuous on `(Z ∩ S) × P` and, after composition with `Φ`, on
  `{v in the closed cube, Φ v ∈ S} × P`.
* `AttachedCell.deform`: the radial homotopy on `punct Y Φ = Y ∖ {Φ 0}` from the identity to a retraction onto `Z`, rel `Z`;
  `AttachedCell.punctEquiv`: the inclusion `Z → Y ∖ {Φ 0}` is a homotopy equivalence.
-/

open Set Metric Topology unitInterval

namespace RelativeAC.Top

/-! ### Gluing along two closed maps -/

/-- A map is continuous if it is continuous after composition with two closed maps which cover its source. -/
theorem continuous_of_two_closedMaps {A B T W : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace W] {a : A → T} {b : B → T} (ha : IsClosedMap a)
    (hb : IsClosedMap b) (hab : ∀ t, t ∈ range a ∨ t ∈ range b) {f : T → W} (hfa : Continuous (f ∘ a))
    (hfb : Continuous (f ∘ b)) : Continuous f := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have h : f ⁻¹' C = a '' ((f ∘ a) ⁻¹' C) ∪ b '' ((f ∘ b) ⁻¹' C) := by
    ext t
    constructor
    · intro ht
      rcases hab t with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨x, ht, rfl⟩
      · exact Or.inr ⟨x, ht, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact hx
      · exact hx
  rw [h]
  exact (ha _ (hC.preimage hfa)).union (hb _ (hC.preimage hfb))

/-- Restriction of a proper map over a subset of the target. -/
theorem isProperMap_restrict {V X : Type*} [TopologicalSpace V] [TopologicalSpace X] {C : Set V} {G : V → X}
    (hG : IsProperMap fun v : C => G v) (S : Set X) :
    IsProperMap fun v : {v : V // v ∈ C ∧ G v ∈ S} => (⟨G v.1, v.2.2⟩ : S) := by
  let φ : {v : V // v ∈ C ∧ G v ∈ S} ≃ₜ ((fun v : C => G v) ⁻¹' S : Set C) :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (hG.restrictPreimage S).comp φ.isProperMap

variable {X : Type} [TopologicalSpace X] [T2Space X] {Z Y : Set X} {n : ℕ} {Φ : (Fin n → ℝ) → X}

namespace AttachedCell

/-! ### Point set facts -/

theorem isProperMap_char (h : AttachedCell Z Y Φ) :
    IsProperMap fun v : closedBall (0 : Fin n → ℝ) 1 => Φ v :=
  haveI : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  h.continuousOn.domRestrict.isProperMap

omit [T2Space X] in
theorem subset_total (h : AttachedCell Z Y Φ) : Z ⊆ Y := by
  rw [h.eq_union]
  exact subset_union_left

omit [T2Space X] in
theorem cell_subset (h : AttachedCell Z Y Φ) : Φ '' ball 0 1 ⊆ Y := by
  rw [h.eq_union]
  exact subset_union_right

omit [T2Space X] in
theorem cell_notMem (h : AttachedCell Z Y Φ) {v : Fin n → ℝ} (hv : v ∈ ball (0 : Fin n → ℝ) 1) : Φ v ∉ Z :=
  fun hZ => disjoint_left.1 h.disjoint hZ ⟨v, hv, rfl⟩

omit [T2Space X] in
theorem mem_total (h : AttachedCell Z Y Φ) {v : Fin n → ℝ} (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) :
    Φ v ∈ Y := by
  rcases (mem_closedBall.1 hv).lt_or_eq with h1 | h1
  · exact h.cell_subset ⟨v, h1, rfl⟩
  · exact h.subset_total (h.mapsTo h1)

omit [T2Space X] in
theorem mem_ball_of_notMem (h : AttachedCell Z Y Φ) {v : Fin n → ℝ}
    (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) (hZ : Φ v ∉ Z) : v ∈ ball (0 : Fin n → ℝ) 1 :=
  (mem_closedBall.1 hv).lt_or_eq.resolve_right fun h1 => hZ (h.mapsTo h1)

omit [T2Space X] in
/-- A point of the closed cube with the same image as a point of the open cube is that point. -/
theorem eq_of_apply_eq (h : AttachedCell Z Y Φ) {v w : Fin n → ℝ}
    (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) (hw : w ∈ ball (0 : Fin n → ℝ) 1) (e : Φ v = Φ w) : v = w :=
  h.injOn (h.mem_ball_of_notMem hv (e ▸ h.cell_notMem hw)) hw e

omit [T2Space X] in
theorem exists_of_mem (h : AttachedCell Z Y Φ) {x : X} (hx : x ∈ Y) :
    x ∈ Z ∨ ∃ v ∈ ball (0 : Fin n → ℝ) 1, Φ v = x := by
  rw [h.eq_union] at hx
  exact hx

omit [T2Space X] in
theorem cell_eq (h : AttachedCell Z Y Φ) : Φ '' ball 0 1 = Y \ Z := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨h.cell_subset ⟨v, hv, rfl⟩, h.cell_notMem hv⟩
  · rintro ⟨hY, hZ⟩
    exact (h.exists_of_mem hY).resolve_left hZ

omit [T2Space X] in
/-- The open cell is open in `Y`. -/
theorem isOpen_cell (h : AttachedCell Z Y Φ) : IsOpen ((↑) ⁻¹' (Φ '' ball 0 1) : Set Y) := by
  have e : ((↑) ⁻¹' (Φ '' ball 0 1) : Set Y) = ((↑) ⁻¹' Z : Set Y)ᶜ := by
    ext x
    rw [h.cell_eq]
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  rw [e]
  exact (h.isClosed.preimage continuous_subtypeVal).isOpen_compl

/-- `Y` is closed. -/
theorem isClosed_total (h : AttachedCell Z Y Φ) : IsClosed Y := by
  have e : Y = Z ∪ Φ '' closedBall 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rw [h.eq_union]
      exact union_subset_union_right _ (image_mono ball_subset_closedBall)
    · rintro x (hx | ⟨v, hv, rfl⟩)
      · exact h.subset_total hx
      · exact h.mem_total hv
  rw [e]
  exact h.isClosed.union ((isCompact_closedBall _ _).image_of_continuousOn h.continuousOn).isClosed

/-! ### Gluing -/

/-- **Gluing on a subset `S` of `Y`, with parameters in `P`.** -/
theorem continuous_glue (h : AttachedCell Z Y Φ) {P W : Type*} [TopologicalSpace P] [TopologicalSpace W]
    {S : Set X} (hS : S ⊆ Y) {f : S × P → W}
    (h₁ : Continuous fun p : {z : X // z ∈ Z ∧ z ∈ S} × P => f (⟨p.1.1, p.1.2.2⟩, p.2))
    (h₂ : Continuous fun p : {v : Fin n → ℝ // v ∈ closedBall (0 : Fin n → ℝ) 1 ∧ Φ v ∈ S} × P =>
      f (⟨Φ p.1.1, p.1.2.2⟩, p.2)) : Continuous f := by
  have hZ : IsProperMap fun z : Z => id (z : X) := h.isClosed.isClosedEmbedding_subtypeVal.isProperMap
  have ha := ((isProperMap_restrict hZ S).prodMap (Homeomorph.refl P).isProperMap).isClosedMap
  have hb := ((isProperMap_restrict h.isProperMap_char S).prodMap
    (Homeomorph.refl P).isProperMap).isClosedMap
  refine continuous_of_two_closedMaps ha hb ?_ h₁ h₂
  rintro ⟨⟨x, hx⟩, p⟩
  rcases h.exists_of_mem (hS hx) with hxZ | ⟨v, hv, rfl⟩
  · exact Or.inl ⟨(⟨x, hxZ, hx⟩, p), rfl⟩
  · exact Or.inr ⟨(⟨v, ball_subset_closedBall hv, hx⟩, p), rfl⟩

/-! ### The open cell -/

/-- `Φ` as a homeomorphism from the open cube onto the open cell. -/
noncomputable def cellHomeo (h : AttachedCell Z Y Φ) :
    ball (0 : Fin n → ℝ) 1 ≃ₜ (Φ '' ball 0 1 : Set X) := by
  have hc : Continuous fun v : ball (0 : Fin n → ℝ) 1 => (⟨Φ v, v, v.2, rfl⟩ : (Φ '' ball 0 1 : Set X)) :=
    (h.continuousOn.mono ball_subset_closedBall).domRestrict.subtype_mk _
  refine (Equiv.ofBijective _ ⟨?_, ?_⟩).toHomeomorphOfContinuousClosed hc ?_
  · intro v w e
    exact Subtype.ext (h.injOn v.2 w.2 (congrArg Subtype.val e))
  · rintro ⟨_, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  · -- over the open cell, the characteristic map on the closed cube is its restriction to the open cube
    have hp := isProperMap_restrict h.isProperMap_char (Φ '' ball 0 1)
    let φ : ball (0 : Fin n → ℝ) 1 ≃ₜ
        {v : Fin n → ℝ // v ∈ closedBall (0 : Fin n → ℝ) 1 ∧ Φ v ∈ Φ '' ball 0 1} :=
      { toFun := fun v => ⟨v, ball_subset_closedBall v.2, v, v.2, rfl⟩
        invFun := fun v => ⟨v, h.mem_ball_of_notMem v.2.1 (h.cell_eq ▸ v.2.2 : Φ v ∈ Y \ Z).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (hp.comp φ.isProperMap).isClosedMap

theorem coe_cellHomeo (h : AttachedCell Z Y Φ) (v : ball (0 : Fin n → ℝ) 1) : (h.cellHomeo v : X) = Φ v := rfl

/-- `Φ` is an open embedding of the open cube into `Y`. -/
theorem isOpenEmbedding_cell (h : AttachedCell Z Y Φ) :
    IsOpenEmbedding fun v : ball (0 : Fin n → ℝ) 1 =>
      (⟨Φ v, h.mem_total (ball_subset_closedBall v.2)⟩ : Y) := by
  let ψ : (Φ '' ball 0 1 : Set X) ≃ₜ ((↑) ⁻¹' (Φ '' ball 0 1) : Set Y) :=
    { toFun := fun x => ⟨⟨x, h.cell_subset x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact h.isOpen_cell.isOpenEmbedding_subtypeVal.comp
    (ψ.isOpenEmbedding.comp h.cellHomeo.isOpenEmbedding)

end AttachedCell

/-! ### The radial homotopy -/

/-- `((1-t) + t/‖v‖) v`: the point which moves from `v` to `v/‖v‖`. -/
noncomputable def radial (t : ℝ) (v : Fin n → ℝ) : Fin n → ℝ := ((1 - t) + t * ‖v‖⁻¹) • v

theorem radial_zero (v : Fin n → ℝ) : radial 0 v = v := by simp [radial]

theorem radial_one (v : Fin n → ℝ) : radial 1 v = ‖v‖⁻¹ • v := by simp [radial]

theorem norm_radial {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {v : Fin n → ℝ} (hv : v ≠ 0) :
    ‖radial t v‖ = (1 - t) * ‖v‖ + t := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h2 : 0 ≤ (1 - t) + t * ‖v‖⁻¹ :=
    add_nonneg (by linarith) (mul_nonneg h0 (inv_nonneg.2 hv'.le))
  rw [radial, norm_smul, Real.norm_of_nonneg h2]
  field_simp

theorem radial_of_norm_eq_one (t : ℝ) {v : Fin n → ℝ} (hv : ‖v‖ = 1) : radial t v = v := by
  simp [radial, hv]

theorem radial_ne_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {v : Fin n → ℝ} (hv : v ≠ 0) : radial t v ≠ 0 := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [← norm_pos_iff, norm_radial h0 h1 hv]
  rcases h0.lt_or_eq with h | h
  · nlinarith
  · rw [← h]
    linarith

theorem radial_mem_closedBall {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {v : Fin n → ℝ}
    (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) (hv0 : v ≠ 0) : radial t v ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall_zero_iff] at hv ⊢
  rw [norm_radial h0 h1 hv0]
  nlinarith

/-- `Y` without the centre of the cell. -/
def punct (Y : Set X) (Φ : (Fin n → ℝ) → X) : Set X := Y \ {Φ 0}

omit [TopologicalSpace X] [T2Space X] in
theorem punct_subset (Y : Set X) (Φ : (Fin n → ℝ) → X) : punct Y Φ ⊆ Y := sdiff_subset

namespace AttachedCell

omit [T2Space X] in
theorem subset_punct (h : AttachedCell Z Y Φ) : Z ⊆ punct Y Φ := fun x hx =>
  ⟨h.subset_total hx, fun e => h.cell_notMem (mem_ball_self one_pos) ((e : x = Φ 0) ▸ hx)⟩

omit [T2Space X] in
theorem apply_mem_punct (h : AttachedCell Z Y Φ) {v : Fin n → ℝ} (hv : v ∈ closedBall (0 : Fin n → ℝ) 1)
    (hv0 : v ≠ 0) : Φ v ∈ punct Y Φ :=
  ⟨h.mem_total hv, fun e => hv0 (h.eq_of_apply_eq hv (mem_ball_self one_pos) e)⟩

open scoped Classical in
/-- The radial homotopy as a function on `X`. -/
noncomputable def deformFun (_ : AttachedCell Z Y Φ) (t : ℝ) (x : X) : X :=
  if x ∈ Z then x else Φ (radial t (Function.invFunOn Φ (ball 0 1) x))

omit [T2Space X] in
theorem deformFun_of_mem (h : AttachedCell Z Y Φ) (t : ℝ) {x : X} (hx : x ∈ Z) : h.deformFun t x = x :=
  ite_eq_left hx

omit [T2Space X] in
theorem deformFun_apply (h : AttachedCell Z Y Φ) (t : ℝ) {v : Fin n → ℝ}
    (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) : h.deformFun t (Φ v) = Φ (radial t v) := by
  by_cases hZ : Φ v ∈ Z
  · have hs : ‖v‖ = 1 := by
      rcases (mem_closedBall.1 hv).lt_or_eq with h1 | h1
      · exact absurd hZ (h.cell_notMem h1)
      · rwa [dist_zero_right] at h1
    rw [h.deformFun_of_mem t hZ, radial_of_norm_eq_one t hs]
  · have hb := h.mem_ball_of_notMem hv hZ
    rw [deformFun, ite_eq_right hZ, h.injOn.leftInvOn_invFunOn hb]

omit [T2Space X] in
theorem deformFun_mem (h : AttachedCell Z Y Φ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {x : X}
    (hx : x ∈ punct Y Φ) : h.deformFun t x ∈ punct Y Φ := by
  rcases h.exists_of_mem hx.1 with hZ | ⟨v, hv, rfl⟩
  · rw [h.deformFun_of_mem t hZ]
    exact hx
  · have hv0 : v ≠ 0 := by
      rintro rfl
      exact hx.2 rfl
    have hv' := ball_subset_closedBall hv
    rw [h.deformFun_apply t hv']
    exact h.apply_mem_punct (radial_mem_closedBall h0 h1 hv' hv0) (radial_ne_zero h0 h1 hv0)

omit [T2Space X] in
theorem deformFun_zero (h : AttachedCell Z Y Φ) {x : X} (hx : x ∈ Y) : h.deformFun 0 x = x := by
  rcases h.exists_of_mem hx with hZ | ⟨v, hv, rfl⟩
  · exact h.deformFun_of_mem 0 hZ
  · rw [h.deformFun_apply 0 (ball_subset_closedBall hv), radial_zero]

omit [T2Space X] in
theorem deformFun_one_mem (h : AttachedCell Z Y Φ) {x : X} (hx : x ∈ punct Y Φ) : h.deformFun 1 x ∈ Z := by
  rcases h.exists_of_mem hx.1 with hZ | ⟨v, hv, rfl⟩
  · rw [h.deformFun_of_mem 1 hZ]
    exact hZ
  · have hv0 : v ≠ 0 := by
      rintro rfl
      exact hx.2 rfl
    rw [h.deformFun_apply 1 (ball_subset_closedBall hv)]
    refine h.mapsTo ?_
    rw [mem_sphere_zero_iff_norm, norm_radial zero_le_one le_rfl hv0]
    ring

/-- The radial homotopy on `Y ∖ {Φ 0}`. -/
noncomputable def deform (h : AttachedCell Z Y Φ) : C(punct Y Φ × I, punct Y Φ) where
  toFun p := ⟨h.deformFun p.2 p.1, h.deformFun_mem p.2.2.1 p.2.2.2 p.1.2⟩
  continuous_toFun := by
    refine h.continuous_glue (S := punct Y Φ) sdiff_subset ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      have e : (fun p : {z : X // z ∈ Z ∧ z ∈ punct Y Φ} × I => h.deformFun p.2 p.1.1) = fun p => p.1.1 :=
        funext fun p => h.deformFun_of_mem _ p.1.2.1
      exact e ▸ (continuous_subtypeVal.comp continuous_fst)
    · refine Continuous.subtype_mk ?_ _
      have e : (fun p : {v : Fin n → ℝ // v ∈ closedBall (0 : Fin n → ℝ) 1 ∧ Φ v ∈ punct Y Φ} × I =>
          h.deformFun p.2 (Φ p.1.1)) = fun p => Φ (radial p.2 p.1.1) :=
        funext fun p => h.deformFun_apply _ p.1.2.1
      have hne : ∀ p : {v : Fin n → ℝ // v ∈ closedBall (0 : Fin n → ℝ) 1 ∧ Φ v ∈ punct Y Φ} × I,
          p.1.1 ≠ 0 := by
        rintro ⟨⟨v, hv, hv'⟩, t⟩ (rfl : v = 0)
        exact hv'.2 rfl
      have hr : Continuous fun p : {v : Fin n → ℝ // v ∈ closedBall (0 : Fin n → ℝ) 1 ∧
          Φ v ∈ punct Y Φ} × I => radial (p.2 : ℝ) p.1.1 := by
        unfold radial
        have h1 : Continuous fun p : {v : Fin n → ℝ // v ∈ closedBall (0 : Fin n → ℝ) 1 ∧
            Φ v ∈ punct Y Φ} × I => ‖p.1.1‖⁻¹ :=
          (continuous_subtypeVal.comp continuous_fst).norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)
        fun_prop
      have hg := h.continuousOn.comp_continuous hr fun p =>
        radial_mem_closedBall p.2.2.1 p.2.2.2 p.1.2.1 (hne p)
      exact e ▸ hg

/-- The radial retraction `Y ∖ {Φ 0} → Z`. -/
noncomputable def retr (h : AttachedCell Z Y Φ) : C(punct Y Φ, Z) where
  toFun x := ⟨h.deformFun 1 x, h.deformFun_one_mem x.2⟩
  continuous_toFun := by
    have h1 : Continuous fun x : punct Y Φ => (h.deform (x, 1) : X) :=
      continuous_subtypeVal.comp (h.deform.continuous.comp (Continuous.prodMk_left 1))
    exact h1.subtype_mk _

theorem retr_of_mem (h : AttachedCell Z Y Φ) {x : punct Y Φ} (hx : x.1 ∈ Z) : h.retr x = ⟨x, hx⟩ :=
  Subtype.ext (h.deformFun_of_mem 1 hx)

theorem coe_retr_apply (h : AttachedCell Z Y Φ) {v : Fin n → ℝ} (hv : v ∈ closedBall (0 : Fin n → ℝ) 1)
    (hv0 : Φ v ∈ punct Y Φ) : (h.retr ⟨Φ v, hv0⟩ : X) = Φ (‖v‖⁻¹ • v) := by
  show h.deformFun 1 (Φ v) = _
  rw [h.deformFun_apply 1 hv, radial_one]

/-- The inclusion `Z → Y ∖ {Φ 0}` is a homotopy equivalence. -/
noncomputable def punctEquiv (h : AttachedCell Z Y Φ) : ContinuousMap.HomotopyEquiv Z (punct Y Φ) where
  toFun := inclusionMap h.subset_punct
  invFun := h.retr
  left_inv := by
    have e : h.retr.comp (inclusionMap h.subset_punct) = ContinuousMap.id Z :=
      ContinuousMap.ext fun z => h.retr_of_mem z.2
    rw [e]
  right_inv := ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p => h.deform (p.2, p.1)
      continuous_toFun := h.deform.continuous.comp continuous_swap
      map_zero_left := fun x => Subtype.ext (h.deformFun_zero x.2.1)
      map_one_left := fun _ => rfl }⟩

end AttachedCell

end RelativeAC.Top
