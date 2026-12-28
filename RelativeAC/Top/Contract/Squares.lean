/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import TauCeti.AlgebraicTopology.FundamentalGroup.TwoCellAttachment
import Mathlib.Topology.Homotopy.Contractible

/-!
# Changing the attaching loops of 2-cells

Let `X ∪ γ` be a space `X` with one 2-cell attached along each loop `γ i`. We show that `X ∪ γ` is contractible if
`X ∪ γ'` is, where `γ'` arises from `γ` in one of the following ways:

* `contractible_of_homotopic`: one loop `g` is replaced by a loop `g'` which is homotopic to it in the space with the
  *other* cells attached;
* `contractible_of_symm`: one loop is reversed;
* `contractible_of_equiv`: the loops are indexed by another set.

It is enough to have maps `φ : X ∪ γ → X ∪ γ'`, `ψ : X ∪ γ' → X ∪ γ` with `ψ ∘ φ` homotopic to the identity
(`contractible_of_comp`). So neither homology nor Whitehead's theorem is used. (The complexes are in fact homotopy
equivalent.)

Maps out of `X ∪ γ` are given by squares (`IsSq`, `liftSq`): a map `K : I × I → Y` with `K(0,t) = f(γ t)` which is
constant on the other three sides.
-/

open TauCeti ContinuousMap Set
local notation "I" => unitInterval

namespace RelativeAC.Top.Contract

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {ι κ : Type}

theorem contractible_of_comp {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [ContractibleSpace B]
    (φ : C(A, B)) (ψ : C(B, A)) (h : (ψ.comp φ).Homotopic (ContinuousMap.id A)) : ContractibleSpace A := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨b, hb⟩ := id_nullhomotopic B
  refine ⟨ψ b, h.symm.trans ?_⟩
  have h1 : ((ContinuousMap.id B).comp φ).Homotopic ((ContinuousMap.const B b).comp φ) := hb.comp (.refl φ)
  have h2 : (ψ.comp ((ContinuousMap.id B).comp φ)).Homotopic (ψ.comp ((ContinuousMap.const B b).comp φ)) :=
    (ContinuousMap.Homotopic.refl ψ).comp h1
  exact h2

/-! ### Squares -/

/-- `K` is a null-homotopy of the loop `f ∘ g`, relative to the ends. -/
structure IsSq (f : C(X, Y)) (g : Path x x) (K : I × I → Y) : Prop where
  zero : ∀ t, K (0, t) = f (g t)
  one : ∀ t, K (1, t) = f x
  source : ∀ s, K (s, 0) = f x
  target : ∀ s, K (s, 1) = f x

/-- The map which is `f` on `X` and `K i` on the `i`-th cell. -/
noncomputable def liftSq {γ : ι → Path x x} (f : C(X, Y)) (K : ι → C(I × I, Y)) (h : ∀ i, IsSq f (γ i) (K i)) :
    C(TwoCellAttachment γ, Y) :=
  TwoCellAttachment.lift f fun i =>
    { toContinuousMap := K i
      map_zero_left := (h i).zero
      map_one_left := (h i).one
      prop' := by
        rintro s t (ht | ht)
        · obtain rfl : t = 0 := ht
          exact ((h i).source s).trans (by simp)
        · obtain rfl : t = 1 := ht
          exact ((h i).target s).trans (by simp) }

theorem liftSq_incl {γ : ι → Path x x} (f : C(X, Y)) (K : ι → C(I × I, Y)) (h : ∀ i, IsSq f (γ i) (K i)) (y : X) :
    liftSq f K h (TwoCellAttachment.incl γ y) = f y := TwoCellAttachment.lift_incl _ _ y

theorem liftSq_cell {γ : ι → Path x x} (f : C(X, Y)) (K : ι → C(I × I, Y)) (h : ∀ i, IsSq f (γ i) (K i)) (i : ι)
    (q : I × I) : liftSq f K h (TwoCellAttachment.cell γ i q) = K i q := TwoCellAttachment.lift_cell _ _ i q

theorem isSq_cell (γ : ι → Path x x) (i : ι) :
    IsSq (TwoCellAttachment.incl γ) (γ i) (TwoCellAttachment.cell γ i) where
  zero := TwoCellAttachment.cell_apply_zero i
  one := TwoCellAttachment.cell_apply_one i
  source := TwoCellAttachment.cell_source i
  target := TwoCellAttachment.cell_target i

/-- Two maps which agree on `X` are homotopic if their squares are homotopic relative to the boundary. -/
theorem homotopic_of_squares {γ : ι → Path x x} (φ ψ : C(TwoCellAttachment γ, Y)) (f : C(X, Y))
    (hφ : ∀ y, φ (TwoCellAttachment.incl γ y) = f y) (hψ : ∀ y, ψ (TwoCellAttachment.incl γ y) = f y)
    (F : ι → C(I × (I × I), Y)) (h : ∀ i u, IsSq f (γ i) fun q => F i (u, q))
    (h0 : ∀ i q, F i (0, q) = φ (TwoCellAttachment.cell γ i q))
    (h1 : ∀ i q, F i (1, q) = ψ (TwoCellAttachment.cell γ i q)) : φ.Homotopic ψ := by
  let f' : C(X, C(I, Y)) := ContinuousMap.curry ⟨fun p : X × I => f p.1, by fun_prop⟩
  let K (i : ι) : C(I × I, C(I, Y)) := ContinuousMap.curry ⟨fun p : (I × I) × I => F i (p.2, p.1), by fun_prop⟩
  let T : C(TwoCellAttachment γ, C(I, Y)) := liftSq f' K fun i =>
    { zero := fun t => ContinuousMap.ext fun u => (h i u).zero t
      one := fun t => ContinuousMap.ext fun u => (h i u).one t
      source := fun s => ContinuousMap.ext fun u => (h i u).source s
      target := fun s => ContinuousMap.ext fun u => (h i u).target s }
  have e1 (y : X) (u : I) : T (TwoCellAttachment.incl γ y) u = f y :=
    congrArg (fun g : C(I, Y) => g u) (liftSq_incl f' K _ y)
  have e2 (i : ι) (q : I × I) (u : I) : T (TwoCellAttachment.cell γ i q) u = F i (u, q) :=
    congrArg (fun g : C(I, Y) => g u) (liftSq_cell f' K _ i q)
  refine ⟨{ toFun := fun p => T p.2 p.1
            continuous_toFun := by fun_prop
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · change T z 0 = φ z
    induction z using TwoCellAttachment.ind with
    | incl y => rw [e1, hφ]
    | cell i q => rw [e2, h0]
  · change T z 1 = ψ z
    induction z using TwoCellAttachment.ind with
    | incl y => rw [e1, hψ]
    | cell i q => rw [e2, h1]

theorem eq_id_of_cells {γ : ι → Path x x} (φ : C(TwoCellAttachment γ, TwoCellAttachment γ))
    (h : ∀ y, φ (TwoCellAttachment.incl γ y) = TwoCellAttachment.incl γ y)
    (h' : ∀ i q, φ (TwoCellAttachment.cell γ i q) = TwoCellAttachment.cell γ i q) : φ = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun z => ?_
  induction z using TwoCellAttachment.ind with
  | incl y => exact h y
  | cell i q => exact h' i q

/-! ### Another index set -/

theorem contractible_of_equiv (γ : ι → Path x x) (σ : κ ≃ ι) (h : ContractibleSpace (TwoCellAttachment fun k => γ (σ k))) :
    ContractibleSpace (TwoCellAttachment γ) := by
  have hφ (i : ι) : IsSq (TwoCellAttachment.incl fun k => γ (σ k)) (γ i)
      (TwoCellAttachment.cell (fun k => γ (σ k)) (σ.symm i)) := by
    have := isSq_cell (fun k => γ (σ k)) (σ.symm i)
    simpa only [Equiv.apply_symm_apply] using this
  let φ := liftSq (γ := γ) _ _ hφ
  let ψ := liftSq (γ := fun k => γ (σ k)) _ _ fun k => isSq_cell γ (σ k)
  refine contractible_of_comp φ ψ ?_
  rw [eq_id_of_cells (ψ.comp φ) (fun y => ?_) fun i q => ?_]
  · rw [ContinuousMap.comp_apply, liftSq_incl, liftSq_incl]
  · rw [ContinuousMap.comp_apply, liftSq_cell, liftSq_cell, Equiv.apply_symm_apply]

/-! ### One loop and the others -/

/-- The loops `g` and `δ k`. -/
def cons (g : Path x x) (δ : κ → Path x x) : Option κ → Path x x
  | none => g
  | some k => δ k

/-- The squares `K₀` and `K k`. -/
def consK (K₀ : C(I × I, Y)) (K : κ → C(I × I, Y)) : Option κ → C(I × I, Y)
  | none => K₀
  | some k => K k

theorem isSq_consK {f : C(X, Y)} {g : Path x x} {δ : κ → Path x x} {K₀ : C(I × I, Y)} {K : κ → C(I × I, Y)}
    (h₀ : IsSq f g K₀) (h : ∀ k, IsSq f (δ k) (K k)) : ∀ o, IsSq f (cons g δ o) (consK K₀ K o)
  | none => h₀
  | some k => h k

section One

variable (g g' : Path x x) (δ : κ → Path x x)

/-- The cell along `g`. -/
noncomputable abbrev cell₀ : C(I × I, TwoCellAttachment (cons g δ)) := TwoCellAttachment.cell (cons g δ) none
/-- The other cells. -/
noncomputable abbrev cellS (k : κ) : C(I × I, TwoCellAttachment (cons g δ)) :=
  TwoCellAttachment.cell (cons g δ) (some k)
/-- The inclusion of `X`. -/
noncomputable abbrev inclC : C(X, TwoCellAttachment (cons g δ)) := TwoCellAttachment.incl (cons g δ)

theorem isSq_cell₀ : IsSq (inclC g δ) g (cell₀ g δ) := isSq_cell (cons g δ) none
theorem isSq_cellS (k : κ) : IsSq (inclC g δ) (δ k) (cellS g δ k) := isSq_cell (cons g δ) (some k)

variable {g δ}

/-- The map which is the identity on `X` and on the other cells, and `K` on the cell along `g`. -/
noncomputable def change (K : C(I × I, TwoCellAttachment (cons g' δ))) (hK : IsSq (inclC g' δ) g K) :
    C(TwoCellAttachment (cons g δ), TwoCellAttachment (cons g' δ)) :=
  liftSq (inclC g' δ) (consK K (cellS g' δ)) (isSq_consK hK (isSq_cellS g' δ))

variable {g'} (K : C(I × I, TwoCellAttachment (cons g' δ))) (hK : IsSq (inclC g' δ) g K)

theorem change_incl (y : X) : change g' K hK (inclC g δ y) = inclC g' δ y := liftSq_incl _ _ _ y
theorem change_cell₀ (q : I × I) : change g' K hK (cell₀ g δ q) = K q := liftSq_cell _ _ _ none q
theorem change_cellS (k : κ) (q : I × I) : change g' K hK (cellS g δ k q) = cellS g' δ k q :=
  liftSq_cell _ _ _ (some k) q

end One

/-! ### Reversing a loop -/

/-- The square, reversed in the second coordinate. -/
def flip : C(I × I, I × I) := ⟨fun q => (q.1, unitInterval.symm q.2), by fun_prop⟩

theorem IsSq.flip {f : C(X, Y)} {g : Path x x} {K : C(I × I, Y)} (h : IsSq f g K) {g' : Path x x}
    (hg : ∀ t, g' t = g (unitInterval.symm t)) : IsSq f g' (K.comp flip) where
  zero t := (h.zero (unitInterval.symm t)).trans (congrArg f (hg t).symm)
  one t := h.one (unitInterval.symm t)
  source s := by
    change K (s, unitInterval.symm 0) = _
    rw [unitInterval.symm_zero, h.target]
  target s := by
    change K (s, unitInterval.symm 1) = _
    rw [unitInterval.symm_one, h.source]

theorem contractible_of_symm (g : Path x x) (δ : κ → Path x x)
    (h : ContractibleSpace (TwoCellAttachment (cons g.symm δ))) : ContractibleSpace (TwoCellAttachment (cons g δ)) := by
  have h1 : IsSq (inclC g.symm δ) g ((cell₀ g.symm δ).comp flip) :=
    (isSq_cell₀ g.symm δ).flip fun t => by simp [Path.symm_apply]
  have h2 : IsSq (inclC g δ) g.symm ((cell₀ g δ).comp flip) := (isSq_cell₀ g δ).flip fun t => rfl
  refine contractible_of_comp (change _ _ h1) (change _ _ h2) ?_
  rw [eq_id_of_cells ((change _ _ h2).comp (change _ _ h1)) (fun y => ?_) fun o q => ?_]
  · rw [ContinuousMap.comp_apply, change_incl, change_incl]
  · match o with
    | none =>
      rw [ContinuousMap.comp_apply, change_cell₀, ContinuousMap.comp_apply, change_cell₀]
      exact congrArg (cell₀ g δ) (Prod.ext rfl (unitInterval.symm_symm q.2))
    | some k => rw [ContinuousMap.comp_apply, change_cellS, change_cellS]

/-! ### Replacing a loop by a homotopic one -/

/-- The point of `[0,1]` next to `r`. -/
noncomputable abbrev pr01 (r : ℝ) : I := projIcc 0 1 zero_le_one r

theorem pr01_of_le {r : ℝ} (h : r ≤ 0) : pr01 r = 0 := projIcc_of_le_left _ h
theorem pr01_of_ge {r : ℝ} (h : 1 ≤ r) : pr01 r = 1 := projIcc_of_right_le _ h
theorem pr01_coe (s : I) : pr01 (s : ℝ) = s := projIcc_val _ s
theorem coe_pr01 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (pr01 r : ℝ) = r := by
  rw [pr01, projIcc_of_mem _ ⟨h0, h1⟩]

/-- First `G`, then `c`. -/
noncomputable def stackFun (G c : I × I → Y) (q : I × I) : Y :=
  if (q.1 : ℝ) ≤ 1 / 2 then G (pr01 (2 * (q.1 : ℝ)), q.2) else c (pr01 (2 * (q.1 : ℝ) - 1), q.2)

noncomputable def stack (G c : C(I × I, Y)) (h : ∀ t, G (1, t) = c (0, t)) : C(I × I, Y) where
  toFun := stackFun G c
  continuous_toFun := by
    refine Continuous.if_le (G.continuous.comp ?_) (c.continuous.comp ?_) (by fun_prop) continuous_const ?_
    · exact (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd
    · exact (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd
    · intro q hq
      have e1 : pr01 (2 * (q.1 : ℝ)) = 1 := pr01_of_ge (by linarith)
      have e2 : pr01 (2 * (q.1 : ℝ) - 1) = 0 := pr01_of_le (by linarith)
      change G (pr01 (2 * (q.1 : ℝ)), q.2) = c (pr01 (2 * (q.1 : ℝ) - 1), q.2)
      rw [e1, e2]
      exact h _

/-- `G` is a homotopy between the images of the loops `g`, `g'`, relative to the ends. -/
structure IsHtpy (f : C(X, Y)) (g g' : Path x x) (G : I × I → Y) : Prop where
  zero : ∀ t, G (0, t) = f (g t)
  one : ∀ t, G (1, t) = f (g' t)
  source : ∀ s, G (s, 0) = f x
  target : ∀ s, G (s, 1) = f x

theorem isSq_stack {f : C(X, Y)} {g g' : Path x x} {G c : C(I × I, Y)} (hG : IsHtpy f g g' G) (hc : IsSq f g' c) :
    IsSq f g (stack G c fun t => (hG.one t).trans (hc.zero t).symm) where
  zero t := by
    change stackFun G c (0, t) = _
    have e : ((0 : I) : ℝ) = 0 := rfl
    rw [stackFun, e, ite_eq_left (by norm_num), mul_zero, pr01_of_le le_rfl, hG.zero]
  one t := by
    change stackFun G c (1, t) = _
    have e : ((1 : I) : ℝ) = 1 := rfl
    rw [stackFun, e, ite_eq_right (by norm_num), pr01_of_ge (by norm_num), hc.one]
  source s := by
    change stackFun G c (s, 0) = _
    unfold stackFun
    split_ifs
    exacts [hG.source _, hc.source _]
  target s := by
    change stackFun G c (s, 1) = _
    unfold stackFun
    split_ifs
    exacts [hG.target _, hc.target _]

/-- The homotopy which removes `G` followed by `G` reversed. -/
noncomputable def cancelFun (G c : I × I → Y) (p : I × (I × I)) : Y :=
  if (p.2.1 : ℝ) ≤ 3 / 4 then
    G (pr01 (min (min (2 * (p.2.1 : ℝ)) (3 - 4 * (p.2.1 : ℝ))) (1 - (p.1 : ℝ))), p.2.2)
  else c (pr01 (4 * (p.2.1 : ℝ) - 3), p.2.2)

noncomputable def cancel (G c : C(I × I, Y)) (h : ∀ t, G (0, t) = c (0, t)) : C(I × (I × I), Y) where
  toFun := cancelFun G c
  continuous_toFun := by
    refine Continuous.if_le (G.continuous.comp ?_) (c.continuous.comp ?_) (by fun_prop) continuous_const ?_
    · exact (continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)
    · exact (continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)
    · intro q hq
      have e1 : pr01 (min (min (2 * (q.2.1 : ℝ)) (3 - 4 * (q.2.1 : ℝ))) (1 - (q.1 : ℝ))) = 0 :=
        pr01_of_le ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))
      have e2 : pr01 (4 * (q.2.1 : ℝ) - 3) = 0 := pr01_of_le (by linarith)
      change G (pr01 (min (min (2 * (q.2.1 : ℝ)) (3 - 4 * (q.2.1 : ℝ))) (1 - (q.1 : ℝ))), q.2.2) =
        c (pr01 (4 * (q.2.1 : ℝ) - 3), q.2.2)
      rw [e1, e2]
      exact h _

theorem isSq_cancel {f : C(X, Y)} {g g' : Path x x} {G c : C(I × I, Y)} (hG : IsHtpy f g g' G) (hc : IsSq f g c)
    (u : I) : IsSq f g fun q => cancel G c (fun t => (hG.zero t).trans (hc.zero t).symm) (u, q) where
  zero t := by
    change cancelFun G c (u, (0, t)) = _
    have e : ((0 : I) : ℝ) = 0 := rfl
    have hu := u.2.2
    unfold cancelFun
    rw [e, ite_eq_left (by norm_num), pr01_of_le ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))),
      hG.zero]
  one t := by
    change cancelFun G c (u, (1, t)) = _
    have e : ((1 : I) : ℝ) = 1 := rfl
    unfold cancelFun
    rw [e, ite_eq_right (by norm_num), pr01_of_ge (by norm_num), hc.one]
  source s := by
    change cancelFun G c (u, (s, 0)) = _
    unfold cancelFun
    split_ifs
    exacts [hG.source _, hc.source _]
  target s := by
    change cancelFun G c (u, (s, 1)) = _
    unfold cancelFun
    split_ifs
    exacts [hG.target _, hc.target _]

/-- The homotopy between two parametrizations of the square. -/
noncomputable def repar (c : C(I × I, Y)) : C(I × (I × I), Y) where
  toFun p := c (pr01 ((1 - (p.1 : ℝ)) * (4 * (p.2.1 : ℝ) - 3) + p.1 * p.2.1), p.2.2)
  continuous_toFun := c.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop))

theorem isSq_repar {f : C(X, Y)} {g : Path x x} {c : C(I × I, Y)} (hc : IsSq f g c) (u : I) :
    IsSq f g fun q => repar c (u, q) where
  zero t := by
    change c (pr01 ((1 - (u : ℝ)) * (4 * 0 - 3) + u * 0), t) = _
    rw [pr01_of_le (by linarith [u.2.2]), hc.zero]
  one t := by
    change c (pr01 ((1 - (u : ℝ)) * (4 * 1 - 3) + u * 1), t) = _
    rw [pr01_of_ge (by linarith), hc.one]
  source s := hc.source _
  target s := hc.target _

/-- `G` reversed. -/
def revHtpy (G : C(I × I, Y)) : C(I × I, Y) := G.comp ⟨fun q => (unitInterval.symm q.1, q.2), by fun_prop⟩

theorem IsHtpy.rev {f : C(X, Y)} {g g' : Path x x} {G : C(I × I, Y)} (h : IsHtpy f g g' G) :
    IsHtpy f g' g (revHtpy G) where
  zero t := by
    change G (unitInterval.symm 0, t) = _
    rw [unitInterval.symm_zero, h.one]
  one t := by
    change G (unitInterval.symm 1, t) = _
    rw [unitInterval.symm_one, h.zero]
  source s := h.source _
  target s := h.target _

/-- `X ∪ δ ⊆ X ∪ g ∪ δ`. -/
noncomputable def embS (g : Path x x) (δ : κ → Path x x) : C(TwoCellAttachment δ, TwoCellAttachment (cons g δ)) :=
  liftSq (inclC g δ) (cellS g δ) (isSq_cellS g δ)

theorem embS_incl (g : Path x x) (δ : κ → Path x x) (y : X) :
    embS g δ (TwoCellAttachment.incl δ y) = inclC g δ y := liftSq_incl _ _ _ y

theorem IsHtpy.map {g g' : Path x x} {δ : κ → Path x x} {G : C(I × I, TwoCellAttachment δ)}
    (hG : IsHtpy (TwoCellAttachment.incl δ) g g' G) (g₁ : Path x x) :
    IsHtpy (inclC g₁ δ) g g' ((embS g₁ δ).comp G) where
  zero t := (congrArg (embS g₁ δ) (hG.zero t)).trans (embS_incl g₁ δ _)
  one t := (congrArg (embS g₁ δ) (hG.one t)).trans (embS_incl g₁ δ _)
  source t := (congrArg (embS g₁ δ) (hG.source t)).trans (embS_incl g₁ δ _)
  target t := (congrArg (embS g₁ δ) (hG.target t)).trans (embS_incl g₁ δ _)

/-- **Replacing one loop.** If `g` and `g'` are homotopic in the space with the other cells, and `X ∪ g' ∪ δ` is
contractible, then `X ∪ g ∪ δ` is contractible. -/
theorem contractible_of_homotopic (g g' : Path x x) (δ : κ → Path x x)
    (hG : ((g.map (TwoCellAttachment.incl δ).continuous).Homotopic (g'.map (TwoCellAttachment.incl δ).continuous)))
    (h : ContractibleSpace (TwoCellAttachment (cons g' δ))) : ContractibleSpace (TwoCellAttachment (cons g δ)) := by
  obtain ⟨H⟩ := hG
  let G : C(I × I, TwoCellAttachment δ) := H.toContinuousMap
  have hG : IsHtpy (TwoCellAttachment.incl δ) g g' G :=
    { zero := fun t => H.map_zero_left t
      one := fun t => H.map_one_left t
      source := fun s => H.source s
      target := fun s => H.target s }
  have k1 := isSq_stack (hG.map g') (isSq_cell₀ g' δ)
  have k2 := isSq_stack (hG.rev.map g) (isSq_cell₀ g δ)
  let φ := change g' _ k1
  let ψ := change g _ k2
  have hψ (z : TwoCellAttachment δ) : ψ (embS g' δ z) = embS g δ z := by
    induction z using TwoCellAttachment.ind with
    | incl y => rw [embS, embS, liftSq_incl, liftSq_incl, change_incl]
    | cell k q => rw [embS, embS, liftSq_cell, liftSq_cell, change_cellS]
  let c := cell₀ g δ
  let G₀ := (embS g δ).comp G
  have hcomp (q : I × I) : (ψ.comp φ) (cell₀ g δ q) = cancelFun G₀ c (0, q) := by
    rw [ContinuousMap.comp_apply, change_cell₀]
    change ψ (stackFun ((embS g' δ).comp G) (cell₀ g' δ) q) = _
    have h0 : (((0 : I), q).1 : ℝ) = 0 := rfl
    have hq0 := q.1.2.1
    have hq1 := q.1.2.2
    unfold cancelFun stackFun
    rw [h0]
    change _ = if (q.1 : ℝ) ≤ 3 / 4 then _ else _
    by_cases h1 : (q.1 : ℝ) ≤ 1 / 2
    · rw [ite_eq_left h1, ite_eq_left (by linarith)]
      change ψ (embS g' δ (G _)) = embS g δ (G _)
      rw [hψ, min_eq_left (a := min _ _) (by
        exact (min_le_left _ _).trans (by change 2 * (q.1 : ℝ) ≤ 1 - 0; linarith)), min_eq_left (by linarith)]
    · rw [ite_eq_right h1, change_cell₀]
      change stackFun ((embS g δ).comp (revHtpy G)) (cell₀ g δ) _ = _
      have e : (pr01 (2 * (q.1 : ℝ) - 1) : ℝ) = 2 * (q.1 : ℝ) - 1 := coe_pr01 (by linarith) (by linarith)
      unfold stackFun
      rw [e]
      by_cases h2 : (q.1 : ℝ) ≤ 3 / 4
      · rw [ite_eq_left (by linarith), ite_eq_left h2]
        change embS g δ (G (unitInterval.symm (pr01 (2 * (2 * (q.1 : ℝ) - 1))), q.2)) = embS g δ (G _)
        congr 2
        refine Prod.ext (Subtype.ext ?_) rfl
        change 1 - (pr01 (2 * (2 * (q.1 : ℝ) - 1)) : ℝ) =
          (pr01 (min (min (2 * (q.1 : ℝ)) (3 - 4 * (q.1 : ℝ))) (1 - 0)) : ℝ)
        rw [min_eq_right (a := 2 * (q.1 : ℝ)) (by linarith), min_eq_left (by linarith),
          coe_pr01 (by linarith) (by linarith), coe_pr01 (by linarith) (by linarith)]
        ring
      · rw [ite_eq_right (by linarith), ite_eq_right h2]
        congr 3
        change 2 * (2 * (q.1 : ℝ) - 1) - 1 = 4 * (q.1 : ℝ) - 3
        ring
  -- the map in the middle
  have hc := isSq_cell₀ g δ
  let K₀ : C(I × I, TwoCellAttachment (cons g δ)) := (repar c).comp ⟨fun q => (0, q), by fun_prop⟩
  have hK₀ : IsSq (inclC g δ) g K₀ := isSq_repar hc 0
  let μ := change g K₀ hK₀
  refine contractible_of_comp φ ψ (Homotopic.trans (g := μ) ?_ ?_)
  · refine homotopic_of_squares _ _ (inclC g δ) (fun y => ?_) (fun y => change_incl _ _ y)
      (fun o => match o with
        | none => cancel G₀ c fun t => ((hG.map g).zero t).trans (hc.zero t).symm
        | some k => (cellS g δ k).comp ⟨fun p => p.2, by fun_prop⟩) ?_ ?_ ?_
    · rw [ContinuousMap.comp_apply, change_incl, change_incl]
    · rintro (_ | k) u
      · exact isSq_cancel (hG.map g) hc u
      · exact isSq_cellS g δ k
    · rintro (_ | k) q
      · exact (hcomp q).symm
      · change cellS g δ k q = (ψ.comp φ) (cellS g δ k q)
        rw [ContinuousMap.comp_apply, change_cellS, change_cellS]
    · rintro (_ | k) q
      · refine Eq.trans ?_ (change_cell₀ _ _ q).symm
        change cancelFun G₀ c (1, q) = c (pr01 ((1 - 0) * (4 * (q.1 : ℝ) - 3) + 0 * q.1), q.2)
        have h1 : (((1 : I), q).1 : ℝ) = 1 := rfl
        have hq0 := q.1.2.1
        unfold cancelFun
        rw [h1]
        change (if (q.1 : ℝ) ≤ 3 / 4 then _ else _) = _
        rw [show (1 - 0) * (4 * (q.1 : ℝ) - 3) + 0 * q.1 = 4 * (q.1 : ℝ) - 3 by ring]
        split_ifs with h2
        · rw [pr01_of_le ((min_le_right _ _).trans (by norm_num)), pr01_of_le (by linarith)]
          exact ((hG.map g).zero _).trans (hc.zero _).symm
        · rfl
      · exact (change_cellS _ _ k q).symm
  · refine homotopic_of_squares _ _ (inclC g δ) (fun y => change_incl _ _ y) (fun y => rfl)
      (fun o => match o with
        | none => repar c
        | some k => (cellS g δ k).comp ⟨fun p => p.2, by fun_prop⟩) ?_ ?_ ?_
    · rintro (_ | k) u
      · exact isSq_repar hc u
      · exact isSq_cellS g δ k
    · rintro (_ | k) q
      · exact (change_cell₀ K₀ hK₀ q).symm
      · exact (change_cellS K₀ hK₀ k q).symm
    · rintro (_ | k) q
      · change c (pr01 ((1 - 1) * (4 * (q.1 : ℝ) - 3) + 1 * q.1), q.2) = c q
        rw [show (1 - 1) * (4 * (q.1 : ℝ) - 3) + 1 * q.1 = q.1 by ring, pr01_coe]
      · rfl

end RelativeAC.Top.Contract
