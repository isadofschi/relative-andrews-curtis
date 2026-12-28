/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Cells.PunctCell
import RelativeAC.Top.Example

/-!
# Theorem A, part (i): the boundary loop of an attached square

The square is glued to a space along a loop `γ` on its left side `{0} × I`; the other three sides go to the base point.
`boundaryLoop` is the loop which runs up the left side and returns along the other three sides.

* `isGen_boundaryLoop`: it generates `π₁` of the boundary of the square. Its image under the map to the circle given by
  `t ↦ e^{2πit}` on the left side and `1` on the other sides is a generator.
* `map_boundaryLoop`: if a map is `γ` on the left side and constant on the other sides, then it carries the class of
  `boundaryLoop` to the class of `γ`.
-/

open Set Metric Topology unitInterval TauCeti

namespace RelativeAC.Top

/-- The square of the characteristic maps, `[-1,1]²`, and the square `I × I`. -/
noncomputable def sq : Cube 2 ≃ₜ I × I :=
  ((diskHomeomorphClosedBall.{0} 2).symm.trans (diskHomeomorphCube 2)).trans (Homeomorph.piFinTwo fun _ => I)

theorem sq_notMem_iff (x : Cube 2) : sq x ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 ↔ x.1 ∈ sphere (0 : Fin 2 → ℝ) 1 := by
  refine (piFinTwo_diskHomeomorphCube_notMem_iff _).trans ?_
  rw [← norm_diskHomeomorphClosedBall_eq_one_iff, mem_sphere_zero_iff_norm]
  have h : diskHomeomorphClosedBall.{0} 2 ((diskHomeomorphClosedBall.{0} 2).symm x) = x :=
    Homeomorph.apply_symm_apply _ _
  exact iff_of_eq (congrArg (fun y : Cube 2 => ‖y.1‖ = 1) h)

/-- A path in the boundary of `I × I`, as a path in the boundary of `[-1,1]²`. -/
noncomputable def bpath {a b : I × I} (l : Path a b) (hl : ∀ t, l t ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1) :
    C(I, sphere (0 : Fin 2 → ℝ) 1) :=
  ⟨fun t => ⟨(sq.symm (l t)).1, (sq_notMem_iff _).1 (by rw [Homeomorph.apply_symm_apply]; exact hl t)⟩, by fun_prop⟩

/-- The three sides which are collapsed. -/
def sides : Set (I × I) := { q | q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1 }

theorem sides_notMem {q : I × I} (hq : q ∈ sides) : q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := by
  rintro ⟨h1, h2⟩
  rcases hq with h | h | h
  · exact h1.2.ne h
  · exact h2.1.ne' h
  · exact h2.2.ne h

theorem joinedIn_sides : JoinedIn sides ((0 : I), (1 : I)) (0, 0) := by
  have h1 : JoinedIn sides ((0 : I), (1 : I)) (1, 1) :=
    ⟨⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩, fun t => Or.inr (Or.inr rfl)⟩
  have h2 : JoinedIn sides ((1 : I), (1 : I)) (1, 0) :=
    ⟨⟨⟨fun t => (1, unitInterval.symm t), by fun_prop⟩, by simp, by simp⟩, fun t => Or.inl rfl⟩
  have h3 : JoinedIn sides ((1 : I), (0 : I)) (0, 0) :=
    ⟨⟨⟨fun t => (unitInterval.symm t, 0), by fun_prop⟩, by simp, by simp⟩, fun t => Or.inr (Or.inl rfl)⟩
  exact (h1.trans h2).trans h3

/-- The left side. -/
def leftPath : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩

theorem leftPath_notMem (t : I) : leftPath t ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := fun h => h.1.1.ne rfl

/-- The starting point `(0,0)`. -/
noncomputable def corner : sphere (0 : Fin 2 → ℝ) 1 := bpath leftPath leftPath_notMem 0

noncomputable def corner' : sphere (0 : Fin 2 → ℝ) 1 := bpath leftPath leftPath_notMem 1

noncomputable def leftB : Path corner corner' := ⟨bpath leftPath leftPath_notMem, rfl, rfl⟩

noncomputable def restB : Path corner' corner :=
  ⟨bpath joinedIn_sides.somePath fun t => sides_notMem (joinedIn_sides.somePath_mem t),
    Subtype.ext (by simp [bpath, corner']), Subtype.ext (by simp [bpath, corner])⟩

/-- See the head of the file. -/
noncomputable def boundaryLoop : Path corner corner := leftB.trans restB

/-- If `b` is `γ` on the left side and constant on the other sides, then the image of `boundaryLoop`, transported to `z`,
is the class of `γ`. -/
theorem map_boundaryLoop {A : Type*} [TopologicalSpace A] (b : C(sphere (0 : Fin 2 → ℝ) 1, A)) {z : A} (γ : Path z z)
    (h0 : ∀ t, b (leftB t) = γ t) (h1 : ∀ t, b (restB t) = z) :
    ∃ p : Path (b corner) z, FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map b corner (FundamentalGroup.fromPath (.mk boundaryLoop))) =
        FundamentalGroup.fromPath (.mk γ) := by
  have hz : z = b corner := by
    have := h1 1
    rw [restB.target] at this
    exact this.symm
  subst hz
  refine ⟨Path.refl _, ?_⟩
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl, MulEquiv.refl_apply]
  have h2 : boundaryLoop.map b.continuous = γ.trans (Path.refl _) := by
    ext t
    rw [Path.map_coe, Function.comp_apply, boundaryLoop, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact h0 _
    · exact h1 _
  change FundamentalGroup.fromPath (.mk (boundaryLoop.map b.continuous)) = _
  rw [h2]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound ⟨Path.Homotopy.transRefl γ⟩)

theorem coe_leftB (t : I) : sq ⟨(leftB t).1, sphere_subset_closedBall (leftB t).2⟩ = (0, t) :=
  sq.apply_symm_apply _

theorem coe_restB (t : I) : sq ⟨(restB t).1, sphere_subset_closedBall (restB t).2⟩ ∈ sides := by
  have h : sq ⟨(restB t).1, sphere_subset_closedBall (restB t).2⟩ = joinedIn_sides.somePath t := sq.apply_symm_apply _
  exact h ▸ joinedIn_sides.somePath_mem t

section Attachment

variable {X ι : Type} [TopologicalSpace X] {x : X} (γ : ι → Path x x)

theorem cell_sides (i : ι) {q : I × I} (hq : q ∈ sides) :
    TwoCellAttachment.cell γ i q = TwoCellAttachment.incl γ x := by
  obtain ⟨s, t⟩ := q
  rcases hq with h | h | h
  · obtain rfl : s = 1 := h
    exact TwoCellAttachment.cell_apply_one i t
  · obtain rfl : t = 0 := h
    exact TwoCellAttachment.cell_source i s
  · obtain rfl : t = 1 := h
    exact TwoCellAttachment.cell_target i s

/-- The map from the boundary of the square to the circle: `t ↦ e^{2πit}` on the left side, `1` on the other sides. -/
theorem exists_circleMap : ∃ q : C(sphere (0 : Fin 2 → ℝ) 1, Circle),
    (∀ t, q (leftB t) = Circle.expLoop t) ∧ ∀ t, q (restB t) = 1 := by
  let γ : Unit → Path (1 : Circle) 1 := fun _ => Circle.expLoop
  have hemb : IsClosedEmbedding (TwoCellAttachment.incl γ) := TwoCellAttachment.isClosedEmbedding_incl
  let f : C(sphere (0 : Fin 2 → ℝ) 1, TwoCellAttachment γ) :=
    ⟨fun s => TwoCellAttachment.cell γ () (sq ⟨s.1, sphere_subset_closedBall s.2⟩), by fun_prop⟩
  have hf : ∀ s, f s ∈ range (TwoCellAttachment.incl γ) := fun s =>
    TwoCellAttachment.cell_mem_range_incl ((sq_notMem_iff _).2 s.2)
  let q : C(sphere (0 : Fin 2 → ℝ) 1, Circle) :=
    ⟨fun s => hemb.isEmbedding.toHomeomorph.symm ⟨f s, hf s⟩,
      hemb.isEmbedding.toHomeomorph.symm.continuous.comp (f.continuous.subtype_mk hf)⟩
  have hq : ∀ s, TwoCellAttachment.incl γ (q s) = f s := fun s =>
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨f s, hf s⟩)
  refine ⟨q, fun t => hemb.injective ?_, fun t => hemb.injective ?_⟩
  · rw [hq]
    change TwoCellAttachment.cell γ () (sq _) = _
    rw [coe_leftB]
    exact TwoCellAttachment.cell_apply_zero (γ := γ) () t
  · rw [hq]
    exact cell_sides γ () (coe_restB t)

end Attachment

/-- An element of an infinite cyclic group which is mapped to a generator of an infinite cyclic group is a generator. -/
theorem isGen_of_map {G H : Type*} [Group G] [Group H] (e : G ≃* Multiplicative ℤ) (e' : H ≃* Multiplicative ℤ)
    (f : G →* H) {u : G} (hu : IsGen (f u)) : IsGen u := by
  obtain ⟨u₀, hu₀⟩ := exists_isGen e
  obtain ⟨n, hn⟩ := hu₀ u
  have hn : u₀ ^ n = u := hn
  have h1 := toAdd_of_isGen (hu.map e'.toMonoidHom e'.surjective)
  have h2 : (e' (f u)).toAdd = n * (e' (f u₀)).toAdd := by
    rw [← hn, map_zpow, map_zpow, toAdd_zpow, smul_eq_mul]
  change (e' (f u)).toAdd = 1 ∨ (e' (f u)).toAdd = -1 at h1
  have h3 : n = 1 ∨ n = -1 := Int.isUnit_iff.1 (by
    have : IsUnit (n * (e' (f u₀)).toAdd) := by
      rw [← h2]
      exact Int.isUnit_iff.2 h1
    exact isUnit_of_mul_isUnit_left this)
  rcases h3 with rfl | rfl
  · rw [zpow_one] at hn
    exact hn ▸ hu₀
  · rw [zpow_neg_one] at hn
    exact hn ▸ hu₀.inv

theorem isGen_boundaryLoop : IsGen (FundamentalGroup.fromPath (.mk boundaryLoop) :
    FundamentalGroup (sphere (0 : Fin 2 → ℝ) 1) corner) := by
  obtain ⟨q, h0, h1⟩ := exists_circleMap
  obtain ⟨p, hp⟩ := map_boundaryLoop q Circle.expLoop h0 h1
  obtain ⟨e⟩ := infCyc_square.cyc corner
  refine isGen_of_map e (Circle.fundamentalGroupMulEquiv 1)
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (FundamentalGroup.map q corner)) ?_
  change IsGen (FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map q corner _))
  rw [hp]
  have h2 : IsGen (Multiplicative.ofAdd (1 : ℤ)) := fun x => ⟨x.toAdd, by
    change Multiplicative.ofAdd (1 : ℤ) ^ x.toAdd = x
    rw [← ofAdd_zsmul]; simp⟩
  have h3 := h2.map (Circle.fundamentalGroupMulEquiv 1).symm.toMonoidHom (MulEquiv.surjective _)
  change IsGen ((Circle.fundamentalGroupMulEquiv 1).symm _) at h3
  rwa [← Circle.fundamentalGroupMulEquiv_expLoop, MulEquiv.symm_apply_apply] at h3

end RelativeAC.Top
