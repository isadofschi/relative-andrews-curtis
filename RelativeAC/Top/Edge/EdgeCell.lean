/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Edge.Core
import RelativeAC.Top.Edge.Glue
import Mathlib.Analysis.Convex.Contractible

/-!
# The fundamental group after attaching a `1`-cell

`Y` arises from `Z` by gluing the interval `Cube 1 = [-1,1]` along its ends, with characteristic map `φ`. We construct the
cover needed in `Core.lean`: `A` is `Y` without the image of `[-1/2,1/2]`, `B` is the open edge. The deformation of `A` to
`Z` is the stretching `x ↦ (1+t)x`, cut off at `±1`. The result is `Attach.edge_bijective`.
-/

open CategoryTheory Set Metric Topology unitInterval

noncomputable section

namespace RelativeAC.Top

/-! ### Arrows which lift to a simply connected space -/

section Lifts

variable {D Y : Type} [TopologicalSpace D] [TopologicalSpace Y]

/-- The arrow `ε` is the image of an arrow from `x` to `x'`. -/
def Lifts (φ : C(D, Y)) {a b : Y} (ε : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) (x x' : D) : Prop :=
  ∃ (ha : φ x = a) (hb : φ x' = b) (δ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x'),
    ε = eqToHom (congrArg FundamentalGroupoid.mk ha.symm) ≫ EdgeData.inc φ δ ≫
      eqToHom (congrArg FundamentalGroupoid.mk hb)

variable {φ : C(D, Y)} {a b c : Y} {x x' x'' : D}

theorem Lifts.comp {ε : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b}
    {ε' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c} (h : Lifts φ ε x x') (h' : Lifts φ ε' x' x'') :
    Lifts φ (ε ≫ ε') x x'' := by
  obtain ⟨rfl, rfl, δ, rfl⟩ := h
  obtain ⟨-, rfl, δ', rfl⟩ := h'
  exact ⟨rfl, rfl, δ ≫ δ', by simp [EdgeData.inc_comp]⟩

theorem Lifts.inv {ε : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b} (h : Lifts φ ε x x') :
    Lifts φ (inv ε) x' x := by
  obtain ⟨rfl, rfl, δ, rfl⟩ := h
  exact ⟨rfl, rfl, CategoryTheory.inv δ, by simp [EdgeData.inc_inv]⟩

theorem Lifts.comp_eqToHom {ε : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b} (h : Lifts φ ε x x')
    (hb : b = c) : Lifts φ (ε ≫ eqToHom (congrArg FundamentalGroupoid.mk hb)) x x' := by
  subst hb; simpa using h

theorem Lifts.unique [SimplyConnectedSpace D] {ε ε' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b}
    (h : Lifts φ ε x x') (h' : Lifts φ ε' x x') : ε = ε' := by
  obtain ⟨ha, hb, δ, rfl⟩ := h
  obtain ⟨-, -, δ', rfl⟩ := h'
  rw [Subsingleton.elim (α := Path.Homotopic.Quotient x x') δ δ']

theorem lifts_path (γ : Path a b) (c : C(I, D)) (h : ∀ t, γ t = φ (c t)) :
    Lifts φ (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) (c 0) (c 1) := by
  obtain rfl : φ (c 0) = a := (h 0).symm.trans γ.source
  obtain rfl : φ (c 1) = b := (h 1).symm.trans γ.target
  let δ : Path (c 0) (c 1) := ⟨c, rfl, rfl⟩
  refine ⟨rfl, rfl, Path.Homotopic.Quotient.mk δ, ?_⟩
  have : γ = δ.map φ.continuous := Path.ext (funext h)
  subst this
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end Lifts

/-! ### The interval -/

/-- The coordinate on `Cube 1`. -/
def co (x : Cube 1) : ℝ := x.1 0

@[fun_prop] theorem continuous_co : Continuous co := (continuous_apply 0).comp continuous_subtypeVal

theorem norm_cube_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) (norm_le_pi_norm x 0)
  rw [Subsingleton.elim i 0]; exact le_rfl

theorem abs_co_le (x : Cube 1) : |co x| ≤ 1 := by
  have := mem_closedBall_zero_iff.1 x.2
  rwa [norm_cube_one] at this

/-- The point with coordinate `t`, cut off at `±1`. -/
def pt (t : ℝ) : Cube 1 := ⟨fun _ => max (-1) (min 1 t), by
  rw [mem_closedBall_zero_iff, norm_cube_one, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

@[fun_prop] theorem continuous_pt : Continuous pt := by unfold pt; fun_prop

theorem co_pt' (t : ℝ) : co (pt t) = max (-1) (min 1 t) := rfl

theorem co_pt {t : ℝ} (h : |t| ≤ 1) : co (pt t) = t := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [co_pt', min_eq_right h₂, max_eq_right h₁]

theorem co_injective : Function.Injective co := fun x y h => by
  refine Subtype.ext (funext fun i => ?_)
  rw [Subsingleton.elim i 0]; exact h

theorem pt_co (x : Cube 1) : pt (co x) = x := co_injective (co_pt (abs_co_le x))

theorem pt_of_one_le {t : ℝ} (h : 1 ≤ t) : pt t = pt 1 := co_injective (by
  rw [co_pt', co_pt', min_eq_left h, min_eq_left le_rfl])

theorem pt_of_le_neg_one {t : ℝ} (h : t ≤ -1) : pt t = pt (-1) := co_injective (by
  rw [co_pt', co_pt', min_eq_right (by linarith), min_eq_right (by norm_num), max_eq_left h, max_eq_left le_rfl])

/-- The ends of the interval. -/
def ends : Set (Cube 1) := {x | |co x| = 1}

theorem mem_ends_iff (x : Cube 1) : x ∈ ends ↔ x.1 ∈ sphere (0 : Fin 1 → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_cube_one]; rfl

theorem notMem_ends {x : Cube 1} (h : x ∉ ends) : |co x| < 1 := lt_of_le_of_ne (abs_co_le x) h

/-- The stretching of the interval. -/
def st (t : I) (x : Cube 1) : Cube 1 := pt ((1 + t.1) * co x)

theorem st_zero (x : Cube 1) : st 0 x = x := by simp [st, pt_co]

theorem st_pos (t : I) {x : Cube 1} (h : 1 / 2 < co x) : 1 / 2 < co (st t x) := by
  rw [st, co_pt', lt_max_iff, lt_min_iff]
  exact Or.inr ⟨by norm_num, by nlinarith [t.2.1]⟩

theorem st_neg (t : I) {x : Cube 1} (h : co x < -(1 / 2)) : co (st t x) < -(1 / 2) := by
  rw [st, co_pt', max_lt_iff, min_lt_iff]
  exact ⟨by norm_num, Or.inr (by nlinarith [t.2.1])⟩

theorem st_one_pos {x : Cube 1} (h : 1 / 2 < co x) : st 1 x = pt 1 :=
  pt_of_one_le (by simp only [Set.Icc.coe_one]; linarith)

theorem st_one_neg {x : Cube 1} (h : co x < -(1 / 2)) : st 1 x = pt (-1) :=
  pt_of_le_neg_one (by simp only [Set.Icc.coe_one]; linarith)

theorem st_ends (t : I) {x : Cube 1} (h : x ∈ ends) : st t x = x := by
  have h0 := t.2.1
  rcases (abs_eq zero_le_one).1 (h : |co x| = 1) with h | h
  · rw [← pt_co x, st, co_pt (abs_co_le x), h]; exact pt_of_one_le (by linarith)
  · rw [← pt_co x, st, co_pt (abs_co_le x), h]; exact pt_of_le_neg_one (by linarith)

theorem half_lt_abs {t : ℝ} : 1 / 2 < |t| ↔ 1 / 2 < t ∨ t < -(1 / 2) := by
  rw [lt_abs]; constructor <;> rintro (h | h)
  exacts [Or.inl h, Or.inr (by linarith), Or.inl h, Or.inr (by linarith)]

theorem st_half (t : I) {x : Cube 1} (h : 1 / 2 < |co x|) : 1 / 2 < |co (st t x)| := by
  rw [half_lt_abs] at h ⊢
  exact h.imp (st_pos t) (st_neg t)

theorem st_one_st (t : I) {x : Cube 1} (h : 1 / 2 < |co x|) : st 1 (st t x) = st 1 x := by
  rcases half_lt_abs.1 h with h | h
  · rw [st_one_pos h, st_one_pos (st_pos t h)]
  · rw [st_one_neg h, st_one_neg (st_neg t h)]

theorem st_one_mem {x : Cube 1} (h : 1 / 2 < |co x|) : st 1 x ∈ ends := by
  rcases half_lt_abs.1 h with h | h
  · rw [st_one_pos h]; change |co (pt 1)| = 1; rw [co_pt (by simp)]; simp
  · rw [st_one_neg h]; change |co (pt (-1))| = 1; rw [co_pt (by simp)]; simp

instance : SimplyConnectedSpace (Cube 1) :=
  have : ContractibleSpace (Cube 1) := (convex_closedBall (0 : Fin 1 → ℝ) 1).contractibleSpace ⟨0, by simp⟩
  inferInstance

/-! ### The cover -/

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {i : C(Z, Y)} {φ : C(Cube 1, Y)}

instance : CompactSpace (Cube 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

/-- `Y` without the middle part of the edge. -/
def setA (φ : C(Cube 1, Y)) : Set Y := {y | ∀ x, φ x = y → 1 / 2 < |co x|}

/-- The open edge. -/
def setB (i : C(Z, Y)) : Set Y := (range i)ᶜ

namespace Attach

variable (h : Attach i φ ends)
include h

theorem ends_of_mem {x : Cube 1} (hx : φ x ∈ range i) : x ∈ ends := by
  by_contra hc; exact h.off x hc hx

theorem mem_B {x : Cube 1} : φ x ∈ setB i ↔ x ∉ ends := ⟨fun hx hc => hx (h.bd x hc), fun hx => h.off x hx⟩

theorem i_mem_A (z : Z) : i z ∈ setA φ := fun x hx => by
  have : |co x| = 1 := h.ends_of_mem ⟨z, hx.symm⟩
  rw [this]; norm_num

theorem mem_A {x : Cube 1} : φ x ∈ setA φ ↔ 1 / 2 < |co x| := by
  refine ⟨fun hx => hx x rfl, fun hx y hy => ?_⟩
  by_cases hc : y ∈ ends
  · rw [show |co y| = 1 from hc]; norm_num
  · have hc' : x ∉ ends := h.mem_B.1 (hy ▸ h.mem_B.2 hc)
    rwa [h.inj y hc x hc' hy]

theorem isOpen_B : IsOpen (setB i) := h.emb.isClosed_range.isOpen_compl

omit [TopologicalSpace Z] h in
theorem isOpen_A [T2Space Y] : IsOpen (setA φ) := by
  have h₁ : setA φ = (φ '' {x | |co x| ≤ 1 / 2})ᶜ := by
    ext y
    simp only [setA, mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
    exact forall_congr' fun x => ⟨fun h h₁ h₂ => absurd (h h₂) (not_lt.2 h₁), fun h h₁ => by
      by_contra h₂; exact h (not_lt.1 h₂) h₁⟩
  rw [h₁]
  have : IsClosed {x : Cube 1 | |co x| ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  exact (this.isCompact.image φ.continuous).isClosed.isOpen_compl

theorem exists_of_mem_B {y : Y} (hy : y ∈ setB i) : ∃ x ∉ ends, φ x = y := by
  obtain ⟨x, rfl⟩ := (h.cover y).resolve_left hy
  exact ⟨x, h.mem_B.1 hy, rfl⟩

theorem cover' [T2Space Y] : interior (setA φ) ∪ interior (setB i) = univ := by
  rw [isOpen_A.interior_eq, h.isOpen_B.interior_eq]
  refine eq_univ_of_forall fun y => ?_
  by_cases hy : y ∈ range i
  · obtain ⟨z, rfl⟩ := hy
    exact Or.inl (h.i_mem_A z)
  · exact Or.inr hy

/-- The characteristic map is a homeomorphism from the open interval to the open edge. -/
theorem exists_homeo [T2Space Y] :
    ∃ ψ : ball (0 : Fin 1 → ℝ) 1 ≃ₜ setB i, ∀ x, (ψ x : Y) = φ ⟨x, ball_subset_closedBall x.2⟩ := by
  have hb {x : Cube 1} : x ∉ ends ↔ x.1 ∈ ball (0 : Fin 1 → ℝ) 1 := by
    rw [mem_ball_zero_iff, norm_cube_one]
    exact ⟨notMem_ends, fun hx => hx.ne⟩
  let a : ball (0 : Fin 1 → ℝ) 1 ≃ₜ φ ⁻¹' (setB i) :=
    { toFun := fun x => ⟨⟨x, ball_subset_closedBall x.2⟩, h.mem_B.2 (hb.2 x.2)⟩
      invFun := fun x => ⟨x.1.1, hb.1 (h.mem_B.1 x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcl : IsClosedMap ((setB i).restrictPreimage φ) := φ.continuous.isClosedMap.restrictPreimage _
  have hco : Continuous ((setB i).restrictPreimage φ) := φ.continuous.restrictPreimage
  have hbi : Function.Bijective ((setB i).restrictPreimage φ) := by
    constructor
    · intro x y hxy
      exact Subtype.ext (h.inj _ (h.mem_B.1 x.2) _ (h.mem_B.1 y.2) (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := h.exists_of_mem_B y.2
      exact ⟨⟨x, h.mem_B.2 hx⟩, Subtype.ext hxy⟩
  let b := (Equiv.ofBijective _ hbi).toHomeomorphOfContinuousClosed hco hcl
  exact ⟨a.trans b, fun _ => rfl⟩

theorem simplyConnected_B [T2Space Y] : SimplyConnectedSpace (setB i) := by
  obtain ⟨ψ, -⟩ := h.exists_homeo
  have : ContractibleSpace (ball (0 : Fin 1 → ℝ) 1) :=
    (convex_ball (0 : Fin 1 → ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (setB i) := ψ.symm.contractibleSpace
  infer_instance

/-- A continuous coordinate on the open edge. -/
theorem exists_coord [T2Space Y] : ∃ c : C(setB i, Cube 1), (∀ y, φ (c y) = y) ∧ ∀ y, c y ∉ ends := by
  obtain ⟨ψ, hψ⟩ := h.exists_homeo
  refine ⟨⟨fun y => ⟨(ψ.symm y).1, ball_subset_closedBall (ψ.symm y).2⟩, by fun_prop⟩, fun y => ?_, fun y => ?_⟩
  · refine (hψ _).symm.trans ?_
    rw [ψ.apply_symm_apply]
  · refine h.mem_B.1 ?_
    have : φ ⟨(ψ.symm y).1, ball_subset_closedBall (ψ.symm y).2⟩ = y := by
      refine (hψ _).symm.trans ?_
      rw [ψ.apply_symm_apply]
    exact this ▸ y.2

end Attach

end RelativeAC.Top
