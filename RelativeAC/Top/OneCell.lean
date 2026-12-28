/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.ChangeOfBase
import RelativeAC.Top.DimFour.TwoCells

/-!
# Two 2-cells, attached one after the other

`L` is a CW complex, `u` and `v` are loops in its 1-skeleton at the same vertex.

* `baseU u`: the complex `A = L ∪ e_u`, one 2-cell attached along `u`.
* `XAbove u v`: the complex `A ∪ e_v`, as a complex which contains `A`.
* `isoRel_XAbove`: as a complex which contains `L`, it is isomorphic to the complex `XOver` with both cells attached at
  once.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti

namespace RelativeAC.Top

open _root_.RelativeAC.Top.CWOver

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)] {x : L}

/-- `A = L ∪ e_u`. -/
noncomputable def baseU (u : Path x x) (hu : ∀ s, u s ∈ skeletonLT (univ : Set L) 2) : CWOver L :=
  XOver (fun _ : Unit => u) fun _ => hu

attribute [local instance] CWOver.total

section

variable (u : Path x x) (hu : ∀ s, u s ∈ skeletonLT (univ : Set L) 2)
  (v : Path x x) (hv : ∀ s, v s ∈ skeletonLT (univ : Set L) 2)

/-- `A ∪ e_v` as a complex which contains `A`. -/
noncomputable def XAbove : Above (baseU u hu) :=
  XOver (L := (baseU u hu).carrier) (fun _ : Unit => v.map (baseU u hu).incl.continuous) fun _ s =>
    (incl_mem_total_skeletonLT (baseU u hu)).2 (hv s)

end

variable (γ : Fin 2 → Path x x) (hγ : ∀ i s, γ i s ∈ skeletonLT (univ : Set L) 2)

/-- `A ∪ e_v` as a complex which contains `L`; `u = γ 0`, `v = γ 1`. -/
noncomputable abbrev XRes : CWOver L := res (XAbove (γ 0) (hγ 0) (γ 1) (hγ 1))

/-- The nullhomotopies of the two loops. -/
noncomputable def nullH (i : Fin 2) :
    Path.Homotopy ((γ i).map (XRes γ hγ).incl.continuous) (Path.refl ((XRes γ hγ).incl x)) :=
  match i with
  | 0 => ((TwoCellAttachment.cellHomotopy (γ := fun _ : Unit => γ 0) ()).map
      (XAbove (γ 0) (hγ 0) (γ 1) (hγ 1)).incl)
  | 1 => TwoCellAttachment.cellHomotopy (γ := fun _ : Unit => (γ 1).map (baseU (γ 0) (hγ 0)).incl.continuous) ()

/-- The two cells. -/
noncomputable def twoCell (i : Fin 2) : (XRes γ hγ).Cell 2 :=
  match i with
  | 0 => lowCell _ ((cellTwo fun _ : Unit => γ 0).symm ())
  | 1 => highCell _ ((cellTwo (L := (baseU (γ 0) (hγ 0)).carrier)
      fun _ : Unit => (γ 1).map (baseU (γ 0) (hγ 0)).incl.continuous).symm ())

theorem char_twoCell (i : Fin 2) (y : Cube 2) : (XRes γ hγ).char (twoCell γ hγ i) y = nullH γ hγ i (squarePt y) := by
  match i with
  | 0 =>
    refine (congrFun (char_lowCell _ _) y.1).trans ?_
    exact congrArg (XAbove (γ 0) (hγ 0) (γ 1) (hγ 1)).incl (map_cellTwo_symm (fun _ : Unit => γ 0) () y)
  | 1 =>
    refine (congrFun (char_highCell _ _) y.1).trans ?_
    exact map_cellTwo_symm (L := (baseU (γ 0) (hγ 0)).carrier)
      (fun _ : Unit => (γ 1).map (baseU (γ 0) (hγ 0)).incl.continuous) () y

theorem twoCell_injective : Function.Injective (twoCell γ hγ) := by
  have h : twoCell γ hγ 0 ≠ twoCell γ hγ 1 := fun h => by
    have := (resEquiv _ 2).symm.injective h
    cases this
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [rfl, (h hij).elim, (h hij.symm).elim, rfl]

theorem exists_twoCell {n : ℕ} (e : (XRes γ hγ).Cell n) :
    ∃ i, (⟨n, e⟩ : Σ n, (XRes γ hγ).Cell n) = ⟨2, twoCell γ hγ i⟩ := by
  rcases cell_cases _ e with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> by_cases hn : n = 2
  · subst hn
    obtain ⟨⟨⟩, rfl⟩ := (cellTwo _).symm.surjective e
    exact ⟨0, rfl⟩
  · exact ((isEmpty_cell_twoCells _ hn).false e).elim
  · subst hn
    obtain ⟨⟨⟩, rfl⟩ := (cellTwo (L := (baseU (γ 0) (hγ 0)).carrier) _).symm.surjective e
    exact ⟨1, rfl⟩
  · exact ((isEmpty_cell_twoCells (L := (baseU (γ 0) (hγ 0)).carrier) _ hn).false e).elim

/-- The map from the complex with both cells attached at once. -/
noncomputable def embRes : CellEmb (XOver γ hγ) (XRes γ hγ) where
  f := TwoCellAttachment.lift (XRes γ hγ).incl (nullH γ hγ)
  α m := if h : m = 2 then fun e => h ▸ twoCell γ hγ (cellTwo γ (h ▸ e)) else fun e =>
    ((isEmpty_cell_twoCells _ h).false e).elim
  inj m := by
    by_cases h : m = 2
    · subst h
      simp only [dite_true]
      exact (twoCell_injective γ hγ).comp (cellTwo _).injective
    · exact fun e => ((isEmpty_cell_twoCells _ h).false e).elim
  base y := TwoCellAttachment.lift_incl _ _ y
  char m e y hy := by
    by_cases h : m = 2
    · subst h
      obtain ⟨i, rfl⟩ := (cellTwo γ).symm.surjective e
      simp only [dite_true, Equiv.apply_symm_apply]
      refine (congrArg _ (map_cellTwo_symm γ i ⟨y, hy⟩)).trans ?_
      exact (TwoCellAttachment.lift_cell _ _ i _).trans (char_twoCell γ hγ i ⟨y, hy⟩).symm
    · exact ((isEmpty_cell_twoCells _ h).false e).elim

/-- **Attaching the cells at once or one after the other gives isomorphic complexes over `L`.** -/
theorem isoRel_XAbove [CompactSpace L] : IsoRel (XOver γ hγ) (XRes γ hγ) := by
  refine (embRes γ hγ).homeomorph fun m e => ?_
  obtain ⟨i, hi⟩ := exists_twoCell γ hγ e
  obtain rfl : m = 2 := congrArg Sigma.fst hi
  obtain rfl := eq_of_heq (Sigma.mk.inj hi).2
  refine ⟨(cellTwo γ).symm i, ?_⟩
  simp [embRes]

/-- **The order of the cells does not matter.** -/
theorem isoRel_reindex [CompactSpace L] {ι κ : Type} [Finite ι] [Finite κ] (δ : κ → Path x x)
    (hδ : ∀ i s, δ i s ∈ skeletonLT (univ : Set L) 2) (e : ι ≃ κ) :
    IsoRel (XOver (fun i => δ (e i)) fun i => hδ (e i)) (XOver δ hδ) := by
  refine (embOver δ hδ e e.injective).homeomorph fun m c => ?_
  by_cases hm : m = 2
  · subst hm
    obtain ⟨j, rfl⟩ := (cellTwo δ).symm.surjective c
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨_, embOver_α δ hδ e e.injective i⟩
  · exact ((isEmpty_cell_twoCells _ hm).false c).elim

/-! ### Deformations relative to `A` -/

section

variable (u : Path x x) (hu : ∀ s, u s ∈ skeletonLT (univ : Set L) 2)
  (v₁ v₂ : Path x x) (hv₁ : ∀ s, v₁ s ∈ skeletonLT (univ : Set L) 2) (hv₂ : ∀ s, v₂ s ∈ skeletonLT (univ : Set L) 2)

/-- A 4-deformation relative to `A`, if both complexes are simply connected and the classes of `v₁`, `v₂` in `π₁(L)^ab`
differ by a multiple of the class of `u`. -/
theorem deforms_XAbove [CompactSpace L] (hL : ∀ n, 3 ≤ n → IsEmpty (cell (univ : Set L) n))
    (s₁ : SimplyConnectedSpace (XAbove u hu v₁ hv₁).carrier) (s₂ : SimplyConnectedSpace (XAbove u hu v₂ hv₂).carrier)
    (k : ℤ) (hab : Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk v₁)) =
      Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk v₂)) *
        Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)) ^ k) :
    Deforms 4 (XAbove u hu v₁ hv₁) (XAbove u hu v₂ hv₂) := by
  have := CWOver.compactSpace (baseU u hu)
  have hdim {n : ℕ} (hn : 3 ≤ n) (p : (baseU u hu).carrier) :
      p ∈ @skeletonLT _ _ _ _ _ (total (baseU u hu)).instRelCWComplex n := by
    refine (mem_total_skeletonLT (baseU u hu)).2 ?_
    rcases CWOver.cover (baseU u hu) p with ⟨y, rfl⟩ | ⟨m, e, he⟩
    · refine Or.inl ⟨y, ?_, rfl⟩
      have hy : y ∈ (univ : Set L) := mem_univ y
      rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set L)), mem_iUnion₂] at hy
      obtain ⟨m, j, hj⟩ := hy
      have hm : m < 3 := by
        by_contra h
        exact (hL m (not_lt.1 h)).false j
      exact mem_skeletonLT_iff.2 (Or.inr ⟨m, by exact_mod_cast hm.trans_le hn, j, hj⟩)
    · have hm : m = 2 := by
        by_contra h
        exact (isEmpty_cell_twoCells _ h).false e
      exact Or.inr ⟨m, by omega, e, he⟩
  -- the class of `u` vanishes in `A`
  have hu0 : FundamentalGroup.map (baseU u hu).incl x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)) = 1 :=
    TwoCellAttachment.map_incl_fromPath (γ := fun _ : Unit => u) ()
  have hab' := congrArg (Group.Abelianization.map (FundamentalGroup.map (baseU u hu).incl x)) hab
  rw [map_mul, map_zpow, Group.Abelianization.map_of, Group.Abelianization.map_of, Group.Abelianization.map_of, hu0,
    map_one, one_zpow, mul_one] at hab'
  exact deforms_of_loops (L := (baseU u hu).carrier) (hdim le_rfl) (hdim (by norm_num)) _ _ _ _ ()
    (fun i hi => (hi rfl).elim) s₁ s₂
    hab'

end

/-- `A ∪ e_v` is simply connected if the complex with both cells attached at once is. -/
theorem simplyConnectedSpace_XAbove [CompactSpace L] (h : SimplyConnectedSpace (XOver γ hγ).carrier) :
    SimplyConnectedSpace (XAbove (γ 0) (hγ 0) (γ 1) (hγ 1)).carrier := by
  obtain ⟨φ, -⟩ := isoRel_XAbove γ hγ
  exact φ.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A deformation of `A ∪ e_v₁` into `A ∪ e_v₂` relative to `A` gives one of the complexes with two cells relative to
`L`. -/
theorem deforms_of_deforms_XAbove [CompactSpace L] {n : ℕ} (u v₁ v₂ : Path x x)
    (hu : ∀ s, u s ∈ skeletonLT (univ : Set L) 2) (hv₁ : ∀ s, v₁ s ∈ skeletonLT (univ : Set L) 2)
    (hv₂ : ∀ s, v₂ s ∈ skeletonLT (univ : Set L) 2) {γ₁ γ₂ : Fin 2 → Path x x}
    (hγ₁ : ∀ i s, γ₁ i s ∈ skeletonLT (univ : Set L) 2) (hγ₂ : ∀ i s, γ₂ i s ∈ skeletonLT (univ : Set L) 2)
    (e₁ : γ₁ 0 = u) (e₁' : γ₁ 1 = v₁) (e₂ : γ₂ 0 = u) (e₂' : γ₂ 1 = v₂)
    (h : Deforms n (XAbove u hu v₁ hv₁) (XAbove u hu v₂ hv₂)) : Deforms n (XOver γ₁ hγ₁) (XOver γ₂ hγ₂) := by
  have key (γ : Fin 2 → Path x x) (hγ : ∀ i s, γ i s ∈ skeletonLT (univ : Set L) 2) (v : Path x x)
      (hv : ∀ s, v s ∈ skeletonLT (univ : Set L) 2) (e : γ 0 = u) (e' : γ 1 = v) :
      IsoRel (XOver γ hγ) (res (XAbove u hu v hv)) := by
    subst e e'
    exact isoRel_XAbove γ hγ
  exact .trans _ _ _ (.rel _ _ (.inl (key γ₁ hγ₁ v₁ hv₁ e₁ e₁'))) (.trans _ _ _ (deforms_res h)
    (.symm _ _ (.rel _ _ (.inl (key γ₂ hγ₂ v₂ hv₂ e₂ e₂')))))

end RelativeAC.Top
