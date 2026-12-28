/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimFour.Pair
import RelativeAC.Top.DimFour.Loops

/-!
# Two complexes which differ in one 2-cell

This is used for one 2-cell, relative to the complex with the other one. `L` is any compact CW complex of dimension at most 2, and
`XOver γ` is `L` with 2-cells attached along loops `γ i` in the 1-skeleton (finitely many, all at the same vertex).
`deforms_of_loops`: if `γ₁`, `γ₂` agree except at one index `i₀`, if both complexes are simply connected, and if `γ₁ i₀`, `γ₂ i₀`
have the same class in `π₁(L)^ab`, then the two complexes are related by a 4-deformation. With one index this is the case
of one free 2-cell over `L`.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti

local notation "I" => unitInterval

namespace RelativeAC.Top

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)] {x : L} {ι κ : Type}

/-- The cells of the space with the 2-cells attached. -/
noncomputable instance cwTwoCells (γ : ι → Path x x) :
    RelCWComplex (univ : Set (TwoCellAttachment γ)) (range (TwoCellAttachment.incl γ)) :=
  (TwoCellAttachment.attachCells γ).toRelativeCWComplex.toRelCWComplex

omit [T2Space L] [CWComplex (univ : Set L)] in
theorem isEmpty_cell_twoCells (γ : ι → Path x x) {n : ℕ} (hn : n ≠ 2) :
    IsEmpty (cell (univ : Set (TwoCellAttachment γ)) n) :=
  (TwoCellAttachment.attachCells γ).isEmpty_cell_toRelCWComplex hn

/-- The 2-cells are indexed by `ι`. -/
noncomputable def cellTwo (γ : ι → Path x x) : cell (univ : Set (TwoCellAttachment γ)) 2 ≃ ι :=
  (TwoCellAttachment.attachCells γ).cellToRelCWComplexEquiv.trans (TwoCellAttachment.attachCellsEquiv _)

/-- The point of the square which corresponds to a point of the cube `[-1,1]²`. -/
noncomputable def squarePt (y : Cube 2) : I × I :=
  (diskHomeomorphCube.{0} 2 ((diskHomeomorphClosedBall 2).symm y) 0,
    diskHomeomorphCube.{0} 2 ((diskHomeomorphClosedBall 2).symm y) 1)

theorem continuous_squarePt : Continuous squarePt := by
  have h : Continuous fun y : Cube 2 => diskHomeomorphCube.{0} 2 ((diskHomeomorphClosedBall 2).symm y) :=
    (diskHomeomorphCube 2).continuous.comp (diskHomeomorphClosedBall 2).symm.continuous
  exact ((continuous_apply 0).comp h).prodMk ((continuous_apply 1).comp h)

theorem squarePt_mem (y : Cube 2) (hy : y.1 ∈ sphere (0 : Fin 2 → ℝ) 1) : squarePt y ∈ squareBdry := by
  have h : (diskHomeomorphClosedBall.{0} 2).symm y ∈ range (TopCat.diskBoundaryInclusion.{0} 2) := by
    rw [← norm_diskHomeomorphClosedBall_eq_one_iff, Homeomorph.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 hy
  have h' := unitInterval.notMem_Ioo_prod_Ioo_iff.1 ((piFinTwo_diskHomeomorphCube_notMem_iff _).2 h)
  exact h'

omit [T2Space L] [CWComplex (univ : Set L)] in
theorem map_cellTwo_symm (γ : ι → Path x x) (i : ι) (y : Cube 2) :
    RelCWComplex.map (C := (univ : Set (TwoCellAttachment γ))) 2 ((cellTwo γ).symm i) y =
      TwoCellAttachment.cell γ i (squarePt y) := by
  refine ((TwoCellAttachment.attachCells γ).map_cellToRelCWComplexEquiv_symm
    ((TwoCellAttachment.attachCellsEquiv _).symm i) y).trans ?_
  rw [TwoCellAttachment.attachCells_cell]
  rfl

/-- `L` with 2-cells attached along the loops `γ i` in the 1-skeleton. -/
noncomputable def XOver [Finite ι] (γ : ι → Path x x) (hγ : ∀ i s, γ i s ∈ skeletonLT (univ : Set L) 2) : CWOver L where
  carrier := TwoCellAttachment γ
  incl := TwoCellAttachment.incl γ
  isClosedEmbedding_incl := TwoCellAttachment.isClosedEmbedding_incl
  finite :=
    { eventually_isEmpty_cell :=
        Filter.eventually_atTop.2 ⟨3, fun n hn => isEmpty_cell_twoCells γ (by omega)⟩
      finite_cell := fun n => by
        by_cases hn : n = 2
        · subst hn
          exact Finite.of_equiv _ (cellTwo γ).symm
        · have := isEmpty_cell_twoCells γ hn
          infer_instance }
  cellular n e y hy := by
    by_cases hn : n = 2
    · subst hn
      obtain ⟨i, rfl⟩ := (cellTwo γ).symm.surjective e
      obtain ⟨z, hz, hzy⟩ := hy
      have h := map_cellTwo_symm γ i ⟨z, sphere_subset_closedBall hz⟩
      rcases TwoCellAttachment.cell_eq_incl_iff.1 (h.symm.trans hzy) with ⟨-, h⟩ | ⟨h, -⟩
      · exact h ▸ hγ _ _
      · rw [h, ← (γ i).source]
        exact hγ _ _
    · exact ((isEmpty_cell_twoCells γ hn).false e).elim

theorem XOver_congr [Finite ι] {γ γ' : ι → Path x x} (h : γ = γ') (hγ : ∀ i s, γ i s ∈ skeletonLT (univ : Set L) 2)
    (hγ' : ∀ i s, γ' i s ∈ skeletonLT (univ : Set L) 2) : XOver γ hγ = XOver γ' hγ' := by
  subst h; rfl

section Emb

variable [Finite ι] [Finite κ] (δ : κ → Path x x) (hδ : ∀ i s, δ i s ∈ skeletonLT (univ : Set L) 2)

/-- The cell of the index `i`. -/
noncomputable def cellOf (i : κ) : (XOver δ hδ).Cell 2 := (cellTwo δ).symm i

theorem char_cellOf (i : κ) (y : Cube 2) :
    (XOver δ hδ).char (cellOf δ hδ i) y = TwoCellAttachment.cell δ i (squarePt y) := map_cellTwo_symm δ i y

/-- Some of the cells form a subcomplex. -/
noncomputable def embOver (σ : ι → κ) (hσ : Function.Injective σ) :
    CellEmb (XOver (fun i => δ (σ i)) fun i => hδ (σ i)) (XOver δ hδ) where
  f := TwoCellAttachment.lift (TwoCellAttachment.incl δ) fun i => TwoCellAttachment.cellHomotopy (σ i)
  α m := if h : m = 2 then fun e => h ▸ (cellTwo δ).symm (σ (cellTwo _ (h ▸ e))) else fun e =>
    ((isEmpty_cell_twoCells _ h).false e).elim
  inj m := by
    by_cases h : m = 2
    · subst h
      simp only
      exact (cellTwo δ).symm.injective.comp (hσ.comp (cellTwo _).injective)
    · exact fun e => ((isEmpty_cell_twoCells _ h).false e).elim
  base y := TwoCellAttachment.lift_incl _ _ y
  char m e y hy := by
    by_cases h : m = 2
    · subst h
      obtain ⟨i, rfl⟩ := (cellTwo fun i => δ (σ i)).symm.surjective e
      simp only
      refine (congrArg _ (map_cellTwo_symm (fun i => δ (σ i)) i ⟨y, hy⟩)).trans ?_
      exact (TwoCellAttachment.lift_cell _ _ i _).trans (map_cellTwo_symm δ (σ i) ⟨y, hy⟩).symm
    · exact ((isEmpty_cell_twoCells _ h).false e).elim

theorem embOver_α (σ : ι → κ) (hσ : Function.Injective σ) (i : ι) :
    (embOver δ hδ σ hσ).α 2 ((cellTwo _).symm i) = cellOf δ hδ (σ i) := by
  simp only [embOver, cellOf]
  rfl

theorem embOver_oneMore (σ : ι → κ) (hσ : Function.Injective σ) (k : κ) (hk : ∀ j, j ∈ range σ ↔ j ≠ k) :
    CellEmb.OneMore (embOver δ hδ σ hσ) (cellOf δ hδ k) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨i, rfl⟩ := (cellTwo fun i => δ (σ i)).symm.surjective e
    rw [embOver_α] at he
    exact (hk (σ i)).1 ⟨i, rfl⟩ ((cellTwo δ).symm.injective he)
  · intro n e
    by_cases h : n = 2
    · subst h
      obtain ⟨j, rfl⟩ := (cellTwo δ).symm.surjective e
      by_cases hj : j = k
      · exact Or.inr (hj ▸ rfl)
      · obtain ⟨i, rfl⟩ := (hk j).2 hj
        exact Or.inl ⟨_, embOver_α δ hδ σ hσ i⟩
    · exact ((isEmpty_cell_twoCells _ h).false e).elim

end Emb

omit [T2Space L] [CWComplex (univ : Set L)] in
/-- A cell on the boundary of the square. -/
theorem cell_eq_edgeLoop (γ : ι → Path x x) (i : ι) {q : I × I} (hq : q ∈ squareBdry) {T : Type*} {F : T × I → TwoCellAttachment γ}
    {τ : T} (hF : ∀ t, F (τ, t) = TwoCellAttachment.incl γ (γ i t)) :
    edgeLoop F (τ, q) = TwoCellAttachment.cell γ i q := by
  obtain ⟨s, t⟩ := q
  by_cases h0 : s = 0
  · subst h0
    simp [edgeLoop, hF]
  · have e : edgeLoop F (τ, (s, t)) = TwoCellAttachment.incl γ x := by simp [edgeLoop, h0, hF]
    rw [e]
    rcases hq with h | h | h | h
    · exact (h0 h).elim
    · obtain rfl : s = 1 := h
      simp
    · obtain rfl : t = 0 := h
      simp
    · obtain rfl : t = 1 := h
      simp

/-- **Two complexes which differ in one 2-cell**, first form: subcomplexes of the complex with loops `δ`. -/
theorem deforms_of_index [CompactSpace L] (hL₃ : ∀ y : L, y ∈ (skeletonLT (univ : Set L) (3 : ℕ) : Set L))
    (hL₄ : ∀ y : L, y ∈ (skeletonLT (univ : Set L) (4 : ℕ) : Set L)) [Finite ι] [Finite κ] (δ : κ → Path x x)
    (hδ : ∀ i s, δ i s ∈ skeletonLT (univ : Set L) 2) (σ₁ σ₂ : ι → κ) (hσ₁ : Function.Injective σ₁)
    (hσ₂ : Function.Injective σ₂) {k₁ k₂ : κ} (hk : k₁ ≠ k₂) (h₁ : ∀ j, j ∈ range σ₁ ↔ j ≠ k₂)
    (h₂ : ∀ j, j ∈ range σ₂ ↔ j ≠ k₁)
    (s₁ : SimplyConnectedSpace (TwoCellAttachment fun i => δ (σ₁ i)))
    (s₂ : SimplyConnectedSpace (TwoCellAttachment fun i => δ (σ₂ i)))
    (hab : Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ k₁))) =
      Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ k₂)))) :
    Deforms 4 (XOver (fun i => δ (σ₁ i)) fun i => hδ (σ₁ i)) (XOver (fun i => δ (σ₂ i)) fun i => hδ (σ₂ i)) := by
  let ε₁ := embOver δ hδ σ₁ hσ₁
  let ε₂ := embOver δ hδ σ₂ hσ₂
  obtain ⟨B₁, B₂, H, -, -, H₀, H₁, Hlo, Hhi, Hb⟩ := exists_homotopies
    (TwoCellAttachment.incl fun i => δ (σ₁ i)) (TwoCellAttachment.incl fun i => δ (σ₂ i)) ε₁.f ε₂.f
    (fun y => (ε₁.base y).trans (ε₂.base y).symm) inferInstance inferInstance (δ k₂) (δ k₁) hab.symm
  have hq (t : sphere (0 : Fin 2 → ℝ) 1) : squarePt ⟨t, sphere_subset_closedBall t.2⟩ ∈ squareBdry :=
    squarePt_mem _ t.2
  have hc : Continuous fun t : sphere (0 : Fin 2 → ℝ) 1 => squarePt ⟨t, sphere_subset_closedBall t.2⟩ :=
    continuous_squarePt.comp (continuous_subtypeVal.subtype_mk _)
  let H' : C((I × I) × sphere (0 : Fin 2 → ℝ) 1, (XOver δ hδ).carrier) :=
    ⟨fun p => edgeLoop H (p.1, squarePt ⟨p.2, sphere_subset_closedBall p.2.2⟩),
      continuous_edgeLoop H.continuous (fun r => (Hb r).2.trans (Hb r).1.symm) hc hq⟩
  refine deforms_of_homotopies hL₃ hL₄ ε₁ ε₂ (f₁ := cellOf δ hδ k₁) (f₂ := cellOf δ hδ k₂)
    (fun h => hk ((cellTwo δ).symm.injective h)) (embOver_oneMore δ hδ σ₁ hσ₁ k₂ h₁)
    (embOver_oneMore δ hδ σ₂ hσ₂ k₁ h₂) (fun k hk => isEmpty_cell_twoCells δ (by omega)) H'
    (fun s t => ?_) (fun s t => ?_) (fun r t => ?_) (fun r t => ?_)
  · change (if _ then _ else _) ∈ _
    split_ifs
    · exact ⟨_, (H₀ _ _).symm⟩
    · exact ⟨_, (H₀ _ _).symm⟩
  · change (if _ then _ else _) ∈ _
    split_ifs
    · exact ⟨_, (H₁ _ _).symm⟩
    · exact ⟨_, (H₁ _ _).symm⟩
  · refine (cell_eq_edgeLoop δ k₂ (hq t) fun t => ?_).trans
      (char_cellOf δ hδ k₂ ⟨t, sphere_subset_closedBall t.2⟩).symm
    exact (Hlo r t).trans (ε₁.base _)
  · refine (cell_eq_edgeLoop δ k₁ (hq t) fun t => ?_).trans
      (char_cellOf δ hδ k₁ ⟨t, sphere_subset_closedBall t.2⟩).symm
    exact (Hhi r t).trans (ε₁.base _)

/-- **Two complexes which differ in one 2-cell.** -/
theorem deforms_of_loops [CompactSpace L] (hL₃ : ∀ y : L, y ∈ (skeletonLT (univ : Set L) (3 : ℕ) : Set L))
    (hL₄ : ∀ y : L, y ∈ (skeletonLT (univ : Set L) (4 : ℕ) : Set L)) [Finite ι] (γ₁ γ₂ : ι → Path x x)
    (hγ₁ : ∀ i s, γ₁ i s ∈ skeletonLT (univ : Set L) 2) (hγ₂ : ∀ i s, γ₂ i s ∈ skeletonLT (univ : Set L) 2)
    (i₀ : ι) (h : ∀ i, i ≠ i₀ → γ₁ i = γ₂ i) (s₁ : SimplyConnectedSpace (TwoCellAttachment γ₁))
    (s₂ : SimplyConnectedSpace (TwoCellAttachment γ₂))
    (hab : Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁ i₀))) =
      Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₂ i₀)))) :
    Deforms 4 (XOver γ₁ hγ₁) (XOver γ₂ hγ₂) := by
  classical
  let δ : Option ι → Path x x := fun k => k.elim (γ₂ i₀) γ₁
  have hδ : ∀ k s, δ k s ∈ skeletonLT (univ : Set L) 2 := by
    rintro (_ | i) s
    exacts [hγ₂ _ _, hγ₁ _ _]
  let σ₂ : ι → Option ι := fun i => if i = i₀ then none else some i
  have e₂ : (fun i => δ (σ₂ i)) = γ₂ := by
    funext i
    by_cases hi : i = i₀
    · simp [σ₂, hi, δ]
    · simp [σ₂, hi, δ, h i hi]
  have hσ₂ : Function.Injective σ₂ := by
    intro i j hij
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp_all [σ₂]
  have key := deforms_of_index hL₃ hL₄ δ hδ some σ₂ (Option.some_injective _) hσ₂ (k₁ := some i₀) (k₂ := none)
    (by simp) (by rintro (_ | j) <;> simp) (by
      rintro (_ | j)
      · simp only [mem_range, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
        exact ⟨i₀, by simp [σ₂]⟩
      · by_cases hj : j = i₀
        · subst hj
          simp only [mem_range, ne_eq, not_true_eq_false, iff_false, not_exists]
          intro i
          by_cases hi : i = j <;> simp [σ₂, hi]
        · exact ⟨fun _ => by simpa using hj, fun _ => ⟨j, by simp [σ₂, hj]⟩⟩)
    s₁ (e₂.symm ▸ s₂) hab
  rw [XOver_congr e₂ (fun i => hδ (σ₂ i)) hγ₂] at key
  exact key

end RelativeAC.Top
