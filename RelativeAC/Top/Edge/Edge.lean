/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Edge.EdgePi
import RelativeAC.Top.Edge.Expansion

/-!
# A new edge which is a free face of a `2`-cell (I4)

The boundary `S` of the square arises from `rim 1` (three sides) by attaching the lower side. The rim is contractible, so
`Attach.edge_bijective` says that the loop `lower side · path in the rim` generates `π₁(S)`; no other information about
the circle is used. The characteristic map of the `2`-cell maps `S` to `Y`, the rim to `Z`, and the lower side is a
characteristic map of the new edge. So the image of the generator is a loop to which `Attach.edge_bijective` applies again,
now for `Z ⊆ Y`.
-/

open CategoryTheory Set Metric Topology

noncomputable section

namespace RelativeAC.Top

local notation "S₁" => sphere (0 : Fin 2 → ℝ) 1

/-! ### The boundary of the square -/

theorem lowerFace_mem (t : Cube 1) : lowerFace t.1 ∈ S₁ := by
  rw [mem_sphere_zero_iff_norm, norm_eq_max, ini_lowerFace, last_lowerFace, abs_neg, abs_one]
  exact max_eq_right (mem_closedBall_zero_iff.1 t.2)

/-- The lower side of the square. -/
def low : C(Cube 1, S₁) where
  toFun t := ⟨lowerFace t.1, lowerFace_mem t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [last_lowerFace]; exact continuous_const
    · have (x : Cube 1) : lowerFace x.1 i.castSucc = x.1 i := congrFun (ini_lowerFace x.1) i
      simp only [this]
      exact (continuous_apply _).comp continuous_subtypeVal

/-- A point of the boundary, as a point of the square. -/
def toCube : C(S₁, Cube 2) := ⟨fun x => ⟨x.1, sphere_subset_closedBall x.2⟩, by fun_prop⟩

/-- The inclusion of the other three sides. -/
def rimIncl : C(rim 1, S₁) := ⟨fun x => ⟨x.1.1, x.2.1⟩, by fun_prop⟩

theorem low_mem_rim {t : Cube 1} : toCube (low t) ∈ rim 1 ↔ t ∈ ends := by
  rw [mem_rim_iff]
  change ‖ini (lowerFace t.1)‖ = 1 ∨ lowerFace t.1 (Fin.last 1) = 1 ↔ _
  rw [ini_lowerFace, last_lowerFace, norm_cube_one]
  constructor
  · rintro (h | h)
    · exact h
    · norm_num at h
  · exact Or.inl

theorem low_injective : Function.Injective low := fun x y h => by
  have h' : lowerFace x.1 = lowerFace y.1 := congrArg Subtype.val h
  refine Subtype.ext ?_
  rw [← ini_lowerFace x.1, h', ini_lowerFace]

theorem exists_low {x : Cube 2} (hs : x.1 ∈ S₁) (hx : x ∉ rim 1) : ∃ t ∉ ends, toCube (low t) = x := by
  have h : ∃ t ∈ ball (0 : Fin 1 → ℝ) 1, x.1 = lowerFace t := by
    by_contra hc; exact hx ⟨hs, hc⟩
  obtain ⟨t, ht, hxt⟩ := h
  refine ⟨⟨t, ball_subset_closedBall ht⟩, fun hc => ?_, Subtype.ext hxt.symm⟩
  rw [mem_ends_iff] at hc
  exact (mem_ball_zero_iff.1 ht).ne (mem_sphere_zero_iff_norm.1 hc)

theorem rim_homotopyEquiv : Nonempty (ContinuousMap.HomotopyEquiv (rim 1) (Cube 2)) := by
  let j : C(rim 1, Cube 2) := ⟨Subtype.val, continuous_subtypeVal⟩
  refine ⟨⟨j, ret, ?_, ?_⟩⟩
  · have : (ret (m := 1)).comp j = ContinuousMap.id _ := by
      ext1 x; exact Subtype.ext (ret_eq x.1 x.2)
    rw [this]
  · exact ⟨ContinuousMap.Homotopy.symm ⟨contr, contr_zero, contr_one⟩⟩

instance : SimplyConnectedSpace (rim 1) := by
  have : ContractibleSpace (Cube 2) := (convex_closedBall (0 : Fin 2 → ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact rim_homotopyEquiv.some.simplyConnectedSpace

theorem attach_low : Attach rimIncl low ends := by
  have hr (x : S₁) : x ∈ range rimIncl ↔ toCube x ∈ rim 1 :=
    ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have hc : CompactSpace (rim 1) := by
    refine ⟨?_⟩
    have : range (ret (m := 1)) = univ := range_eq_univ.2 fun x => ⟨x.1, Subtype.ext (ret_eq x.1 x.2)⟩
    rw [← this]
    exact isCompact_range (ret (m := 1)).continuous
  refine ⟨?_, fun x hx => (hr _).2 (low_mem_rim.2 hx), fun x hx h => hx (low_mem_rim.1 ((hr _).1 h)),
    fun x _ y _ hxy => low_injective hxy, fun w => ?_⟩
  · refine rimIncl.continuous.isClosedEmbedding fun x y hxy => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun a : S₁ => a.1) hxy))
  · rw [hr]
    by_cases hw : toCube w ∈ rim 1
    · exact Or.inl hw
    · obtain ⟨t, -, ht⟩ := exists_low (x := toCube w) w.2 hw
      exact Or.inr ⟨t, Subtype.ext (congrArg (fun a : Cube 2 => a.1) ht)⟩

/-- The left and the right end of the lower side. -/
def endL : rim 1 := ⟨toCube (low (pt (-1))), low_mem_rim.2 (by change |co (pt (-1))| = 1; rw [co_pt (by simp)]; simp)⟩
def endR : rim 1 := ⟨toCube (low (pt 1)), low_mem_rim.2 (by change |co (pt 1)| = 1; rw [co_pt (by simp)]; simp)⟩

/-- The arrow along the interval. -/
def along : FundamentalGroupoid.mk (pt (-1)) ⟶ FundamentalGroupoid.mk (pt 1) :=
  (FundamentalGroupoid.nonempty_hom _ _).some

/-- The arrow back, in the rim. -/
def back : FundamentalGroupoid.mk endR ⟶ FundamentalGroupoid.mk endL := (FundamentalGroupoid.nonempty_hom _ _).some

/-- The arrow along the lower side. -/
def alongLow : FundamentalGroupoid.mk (rimIncl endL) ⟶ FundamentalGroupoid.mk (rimIncl endR) := EdgeData.inc low along

/-- The loop around the boundary of the square. -/
def around : FundamentalGroup S₁ (rimIncl endL) := .of (alongLow ≫ EdgeData.inc rimIncl back)

theorem lifts_inc {D Y : Type} [TopologicalSpace D] [TopologicalSpace Y] (φ : C(D, Y)) {x x' : D}
    (δ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x') : Lifts φ (EdgeData.inc φ δ) x x' :=
  ⟨rfl, rfl, δ, by simp⟩

theorem mem_zpowers_around (x : FundamentalGroup S₁ (rimIncl endL)) : x ∈ Subgroup.zpowers around := by
  have h := attach_low.edge_bijective (γ := alongLow) (lifts_inc low along) endL (𝟙 _) back
  have ha : (.of (EdgeData.inc rimIncl (𝟙 (FundamentalGroupoid.mk endL)) ≫ alongLow ≫ EdgeData.inc rimIncl back) :
      FundamentalGroup S₁ (rimIncl endL)) = around := by
    refine congrArg _ ?_
    have : EdgeData.inc rimIncl (𝟙 (FundamentalGroupoid.mk endL)) = 𝟙 _ := (FundamentalGroupoid.map rimIncl).map_id _
    rw [this, Category.id_comp]
  rw [ha] at h
  obtain ⟨w, rfl⟩ := h.2 x
  induction w using Monoid.Coprod.induction_on with
  | inl p =>
    rw [extend_inl, Subsingleton.elim p 1, map_one]
    exact one_mem _
  | inr q =>
    rw [Monoid.Coprod.lift_apply_inr]
    have : (FreeGroup.lift fun _ : Unit => around).range ≤ Subgroup.zpowers around := by
      refine FreeGroup.range_lift_le ?_
      rintro _ ⟨_, rfl⟩
      exact Subgroup.mem_zpowers _
    exact this ⟨q, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

/-! ### Attaching the edge, abstractly -/

section Abstract

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {i : C(Z, Y)} {χ : C(S₁, Y)} {χR : C(rim 1, Z)}

theorem pathConnectedSpace_of_edge (hY : Attach i (χ.comp low) ends) (hc : ∀ x, i (χR x) = χ (rimIncl x))
    [PathConnectedSpace Z] : PathConnectedSpace Y := by
  have h1 : i (χR endR) = (χ.comp low) (pt 1) := hc endR
  have hj (y : Y) : Joined (i (χR endR)) y := by
    rcases hY.cover y with ⟨z, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(PathConnectedSpace.somePath (χR endR) z).map i.continuous⟩
    · rw [h1]
      exact ⟨(PathConnectedSpace.somePath (pt 1) t).map (χ.comp low).continuous⟩
  exact ⟨⟨i (χR endR)⟩, fun x y => (hj x).symm.trans (hj y)⟩

/-- `Z` is a retract of `Y`: map the edge to the rim, and this to `Z`. -/
theorem pathConnectedSpace_of_edge' [T2Space Y] (hY : Attach i (χ.comp low) ends)
    (hc : ∀ x, i (χR x) = χ (rimIncl x)) [PathConnectedSpace Y] : PathConnectedSpace Z := by
  obtain ⟨G, hG, -⟩ := hY.exists_glue (P := Unit) (T := Z) ContinuousMap.snd
    ((χR.comp (ret.comp (toCube.comp low))).comp ContinuousMap.snd) (by
      intro p t z' ht hz
      refine hY.emb.injective ?_
      refine Eq.trans ?_ hz.symm
      refine (hc _).trans ?_
      have h₁ : (ret (toCube (low t))).1 = toCube (low t) := ret_eq _ (low_mem_rim.2 ht)
      have h₂ : rimIncl (ret (toCube (low t))) = low t := Subtype.ext (congrArg (fun a : Cube 2 => a.1) h₁)
      exact congrArg χ h₂)
  have hs : Function.Surjective fun y => G ((), y) := fun z' => ⟨i z', hG _ _⟩
  exact hs.pathConnectedSpace (by fun_prop)

theorem conj_apply {A : Type} [TopologicalSpace A] {a b : A} (p : Path a b) (x : FundamentalGroup A a) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p x =
      .of (inv (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) ≫ x.asHom ≫
        (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)) := by
  rw [← Groupoid.inv_eq_inv]; rfl

theorem exists_generator [T2Space Y] (hY : Attach i (χ.comp low) ends) (hc : ∀ x, i (χR x) = χ (rimIncl x))
    [PathConnectedSpace Z] (z : Z) : ∃ p : Path (χ (rimIncl endL)) (i z),
      Function.Bijective (extend (FundamentalGroup.map i z)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map χ _ around))) := by
  let α : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk (χR endL) := (FundamentalGroupoid.nonempty_hom _ _).some
  have eL := congrArg FundamentalGroupoid.mk (hc endL)
  have eR := congrArg FundamentalGroupoid.mk (hc endR)
  let γ : FundamentalGroupoid.mk (i (χR endL)) ⟶ FundamentalGroupoid.mk (i (χR endR)) :=
    eqToHom eL ≫ EdgeData.inc χ alongLow ≫ eqToHom eR.symm
  have hγ : Lifts (χ.comp low) γ (pt (-1)) (pt 1) := by
    refine ⟨(hc endL).symm, (hc endR).symm, along, ?_⟩
    have : EdgeData.inc (χ.comp low) along = EdgeData.inc χ alongLow := FundamentalGroupoid.map_comp_map χ low along
    rw [this]; rfl
  have hback : EdgeData.inc i (EdgeData.inc χR back) =
      eqToHom eR ≫ EdgeData.inc χ (EdgeData.inc rimIncl back) ≫ eqToHom eL.symm := by
    have h₁ : i.comp χR = χ.comp rimIncl := ContinuousMap.ext hc
    have h₂ : FundamentalGroupoid.map χR ⋙ FundamentalGroupoid.map i =
        FundamentalGroupoid.map rimIncl ⋙ FundamentalGroupoid.map χ := by
      rw [← FundamentalGroupoid.map_comp, h₁, FundamentalGroupoid.map_comp]
    exact Functor.congr_hom h₂ back
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (eqToHom eL.symm ≫ inv (EdgeData.inc i α) : FundamentalGroupoid.mk (χ (rimIncl endL)) ⟶ FundamentalGroupoid.mk (i z))
  refine ⟨p, ?_⟩
  have h := hY.edge_bijective hγ z α (EdgeData.inc χR back ≫ inv α)
  convert h using 2
  rw [conj_apply, hp]
  have h₁ : (FundamentalGroup.map χ _ around).asHom =
      EdgeData.inc χ alongLow ≫ EdgeData.inc χ (EdgeData.inc rimIncl back) := EdgeData.inc_comp χ _ _
  rw [h₁, EdgeData.inc_comp, EdgeData.inc_inv, hback]
  refine congrArg (extend (FundamentalGroup.map i z)) (congrArg (.of : _ → FundamentalGroup Y (i z)) ?_)
  simp [γ]

end Abstract

/-! ### The new edge -/

section Concrete

variable {X : Type} [TopologicalSpace X] {Z Y W : Set X} {Φ : (Fin 1 → ℝ) → X} {Ψ : (Fin 2 → ℝ) → X}

/-- The map from the boundary of the square to `Y`. -/
def bdMap (hD : AttachedCell Y W Ψ) (h : Cube 2 ≃ₜ Cube 2) : C(S₁, Y) :=
  ⟨fun x => ⟨Ψ (h (toCube x)), (mem_sphere_iff_mem hD h (toCube x)).1 x.2⟩,
    ((hD.continuousOn.domRestrict.comp h.continuous).comp toCube.continuous).subtype_mk _⟩

theorem rim_mem (hΦ : AttachedCell Z Y Φ) (hD : AttachedCell Y W Ψ) {h : Cube 2 ≃ₜ Cube 2}
    (hf : FreeFaceWith (Φ '' ball 0 1) Ψ h) (x : rim 1) : Ψ (h x.1) ∈ Z := by
  have hZW : Z ⊆ W := (hΦ.eq_union ▸ subset_union_left : Z ⊆ Y).trans (hD.eq_union ▸ subset_union_left)
  obtain ⟨z, hz⟩ := (attach_of_freeFace hΦ hD hf hZW).bd x.1 x.2
  have : (z : X) = Ψ (h x.1) := congrArg (fun a : W => a.1) hz
  exact this ▸ z.2

/-- The map from the rim to `Z`. -/
def rimMap (hΦ : AttachedCell Z Y Φ) (hD : AttachedCell Y W Ψ) {h : Cube 2 ≃ₜ Cube 2}
    (hf : FreeFaceWith (Φ '' ball 0 1) Ψ h) : C(rim 1, Z) :=
  ⟨fun x => ⟨Ψ (h x.1), rim_mem hΦ hD hf x⟩,
    ((hD.continuousOn.domRestrict.comp h.continuous).comp continuous_subtypeVal).subtype_mk _⟩

/-- The lower side is a characteristic map of the edge. -/
theorem attach_edge (hΦ : AttachedCell Z Y Φ) (hD : AttachedCell Y W Ψ) {h : Cube 2 ≃ₜ Cube 2}
    (hf : FreeFaceWith (Φ '' ball 0 1) Ψ h) (hZY : Z ⊆ Y) :
    Attach (inclusionMap hZY) ((bdMap hD h).comp low) ends := by
  have hr (y : Y) : y ∈ range (inclusionMap hZY) ↔ (y : X) ∈ Z :=
    ⟨by rintro ⟨z, rfl⟩; exact z.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
  have hU {t : Cube 1} (ht : t ∉ ends) : Ψ (h (toCube (low t))) ∈ Φ '' ball 0 1 :=
    (hf.mem_iff (toCube (low t)) (low t).2).2 ⟨t.1, not_ball fun hc => ht ((mem_ends_iff t).2 hc), rfl⟩
  refine ⟨⟨Topology.IsEmbedding.inclusion hZY, ?_⟩, fun t ht => ?_, fun t ht hc => ?_, fun t ht t' ht' htt => ?_,
    fun y => ?_⟩
  · have : range (inclusionMap hZY) = Subtype.val ⁻¹' Z := Set.ext hr
    rw [this]; exact hΦ.isClosed.preimage continuous_subtypeVal
  · exact (hr _).2 (rim_mem hΦ hD hf ⟨toCube (low t), low_mem_rim.2 ht⟩)
  · exact disjoint_left.1 hΦ.disjoint ((hr _).1 hc) (hU ht)
  · have h₁ : Ψ (h (toCube (low t))) = Ψ (h (toCube (low t'))) := congrArg (fun a : Y => a.1) htt
    have a₁ : (toCube (low t)).1 ∈ sphere (0 : Fin 2 → ℝ) 1 := (low t).2
    have a₂ : (toCube (low t')).1 ∈ sphere (0 : Fin 2 → ℝ) 1 := (low t').2
    have h₂ : toCube (low t) = toCube (low t') := (hf.uniq _ (hU ht)).unique ⟨a₁, rfl⟩ ⟨a₂, h₁.symm⟩
    exact low_injective (Subtype.ext (congrArg (fun a : Cube 2 => a.1) h₂))
  · rw [hr]
    obtain ⟨y, hy₀⟩ := y
    have hy : y ∈ Y := hy₀
    rw [hΦ.eq_union] at hy
    refine hy.imp id fun hy => ?_
    obtain ⟨x, ⟨hx, hxy⟩, -⟩ := hf.uniq _ hy
    have hx' : x ∉ rim 1 := fun hc => hc.2 ((hf.mem_iff x hx).1 (hxy ▸ hy))
    obtain ⟨t, -, rfl⟩ := exists_low hx hx'
    exact ⟨t, Subtype.ext hxy⟩

/-- A homeomorphism of the square, restricted to the boundary. -/
def bdHomeo (h : Cube 2 ≃ₜ Cube 2) : S₁ ≃ₜ S₁ where
  toFun x := ⟨h (toCube x), (homeo_mem_sphere h _).2 x.2⟩
  invFun x := ⟨h.symm (toCube x), (homeo_mem_sphere h.symm _).2 x.2⟩
  left_inv x := Subtype.ext (congrArg (fun a : Cube 2 => a.1) (h.symm_apply_apply (toCube x)))
  right_inv x := Subtype.ext (congrArg (fun a : Cube 2 => a.1) (h.apply_symm_apply (toCube x)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The image of the loop around the square is a boundary class. -/
theorem mem_bdryClass (hD : AttachedCell Y W Ψ) (h : Cube 2 ≃ₜ Cube 2) (y : Y)
    (p : Path (bdMap hD h (rimIncl endL)) y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (bdMap hD h) _ around) ∈
      hD.bdryClass y := by
  let k : C(S₁, S₁) := ⟨bdHomeo h, (bdHomeo h).continuous⟩
  have hk : Function.Surjective (FundamentalGroup.map k (rimIncl endL)) :=
    ((bdHomeo h).toHomotopyEquiv.fundamentalGroup_map_bijective (rimIncl endL)).2
  refine ⟨k (rimIncl endL), FundamentalGroup.map k _ around, p, fun x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hk x
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_around x)
    exact Subgroup.mem_zpowers_iff.2 ⟨n, (map_zpow _ _ _).symm⟩
  · refine congrArg _ ?_
    exact congrArg (.of : _ → FundamentalGroup Y _) (FundamentalGroupoid.map_comp_map hD.bdry k around.asHom)

end Concrete

/-- The statement I4 of `Interface.lean`: a new edge. -/
theorem edgeStatement : EdgeStatement := by
  intro X _ _ Z Y W Φ Ψ hΦ hD ⟨h, hf₁, hf₂⟩ hZY
  have hf : FreeFaceWith (Φ '' ball 0 1) Ψ h := ⟨hf₁, hf₂⟩
  have hY := attach_edge hΦ hD hf hZY
  have hc (x : rim 1) : inclusionMap hZY (rimMap hΦ hD hf x) = bdMap hD h (rimIncl x) := rfl
  refine ⟨⟨fun _ => pathConnectedSpace_of_edge hY hc, fun _ => pathConnectedSpace_of_edge' hY hc⟩, fun _ z => ?_⟩
  obtain ⟨p, hp⟩ := exists_generator hY hc z
  exact ⟨_, mem_bdryClass hD h _ p, hp⟩

end RelativeAC.Top
