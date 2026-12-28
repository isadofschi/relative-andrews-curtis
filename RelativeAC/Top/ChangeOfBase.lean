/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimFour.CellEmb
import TauCeti.Topology.CWComplex.Classical.Image

/-!
# A deformation relative to a larger subcomplex is one relative to a smaller subcomplex

Let `A` be a finite CW complex containing `L`, given as `A : CWOver L`.

* `CWOver.total A`: the CW structure on `A`; its cells are the cells of `L` and the cells of `A` outside `L`.
* `CWOver.res A K`: a complex `K` which contains `A`, as a complex which contains `L`. The space is the same; its cells
  outside `L` are the cells of `A` outside `L` and the cells of `K` outside `A`.
* `Deforms.res`: a deformation relative to `A` is a deformation relative to `L`, of the same dimension.

Both structures are given by `TauCeti.relCWComplexTrans`.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti

namespace RelativeAC.Top

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]

namespace CWOver

variable (A : CWOver L)

/-- The CW structure on the image of `L` in `A`. -/
@[instance_reducible]
noncomputable def baseCW : RelCWComplex (range A.incl) (∅ : Set A.carrier) :=
  A.isClosedEmbedding_incl.relCWComplex (C := univ) image_univ (image_empty _)

theorem frontier_subset (n : ℕ) (e : A.Cell n) :
    cellFrontier n e ∩ range A.incl ⊆
      (@skeletonLT _ _ _ _ _ (baseCW A) n : Set A.carrier) := by
  rintro _ ⟨h, y, rfl⟩
  rw [baseCW, IsClosedEmbedding.coe_skeletonLT_relCWComplex]
  exact mem_image_of_mem _ (A.cellular n e y h)

/-- The CW structure on `A`: the cells of `L` and the cells outside `L`. -/
@[instance_reducible]
noncomputable def total : CWComplex (univ : Set A.carrier) :=
  letI := baseCW A
  letI := relCWComplexTrans univ (range A.incl) ∅ (frontier_subset A)
  RelCWComplex.toCWComplex _

/-- The `n`-cells of `A`: those of `L` and those outside `L`. -/
abbrev TotalCell (n : ℕ) : Type := @cell _ _ _ _ (total A).instRelCWComplex n

/-- The open cell in `A`. -/
noncomputable abbrev totalOpen {n : ℕ} (e : TotalCell A n) : Set A.carrier := @openCell _ _ _ _ (total A).instRelCWComplex n e

noncomputable def totalEquiv (n : ℕ) : TotalCell A n ≃ cell (univ : Set L) n ⊕ A.Cell n :=
  letI := baseCW A
  (relCWComplexTransCellEquiv (frontier_subset A) n).trans
    (Equiv.sumCongr (IsClosedEmbedding.relCWComplexCellEquiv _ _ _ n) (Equiv.refl _))

theorem totalOpen_inl {n : ℕ} (e : cell (univ : Set L) n) :
    totalOpen A ((totalEquiv A n).symm (.inl e)) = A.incl '' RelCWComplex.openCell n e := by
  let _ := baseCW A
  refine (openCell_relCWComplexTrans_inl (frontier_subset A) n
    ((IsClosedEmbedding.relCWComplexCellEquiv _ _ _ n).symm e)).trans ?_
  exact IsClosedEmbedding.openCell_relCWComplex _ _ _ n _

theorem totalOpen_inr {n : ℕ} (e : A.Cell n) :
    totalOpen A ((totalEquiv A n).symm (.inr e)) = A.openCell e :=
  let _ := baseCW A
  openCell_relCWComplexTrans_inr (frontier_subset A) n e

theorem finite_total (h : RelCWComplex.Finite (univ : Set L)) :
    @RelCWComplex.Finite _ _ _ _ (total A).instRelCWComplex := by
  let _ := total A
  have h₁ := h.eventually_isEmpty_cell
  have h₂ := A.finite.eventually_isEmpty_cell
  refine { eventually_isEmpty_cell := ?_, finite_cell := fun n => ?_ }
  · filter_upwards [h₁, h₂] with n h₁ h₂
    exact (totalEquiv A n).isEmpty
  · have := h.finite_cell n
    have := A.finite.finite_cell n
    exact Finite.of_equiv _ (totalEquiv A n).symm

theorem isEmpty_total {n : ℕ} (h₁ : IsEmpty (cell (univ : Set L) n)) (h₂ : IsEmpty (A.Cell n)) :
    IsEmpty (TotalCell A n) := (totalEquiv A n).isEmpty

theorem mem_total_skeletonLT {n : ℕ} {p : A.carrier} :
    p ∈ @skeletonLT _ _ _ _ _ (total A).instRelCWComplex n ↔
      (∃ y ∈ skeletonLT (univ : Set L) n, A.incl y = p) ∨ ∃ m < n, ∃ e : A.Cell m, p ∈ A.openCell e := by
  let _ := total A
  refine (@mem_skeletonLT_iff _ _ _ _ _ (total A).instRelCWComplex _ _).trans ?_
  constructor
  · rintro (h | ⟨m, hm, e, he⟩)
    · exact h.elim
    · obtain ⟨e | e, rfl⟩ := (totalEquiv A m).symm.surjective e
      · have he' := (totalOpen_inl A e).subset he
        obtain ⟨y, hy, rfl⟩ := he'
        exact Or.inl ⟨y, mem_skeletonLT_iff.2 (Or.inr ⟨m, hm, e, hy⟩), rfl⟩
      · exact Or.inr ⟨m, by exact_mod_cast hm, e, (totalOpen_inr A e).subset he⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨m, hm, e, he⟩)
    · rcases mem_skeletonLT_iff.1 hy with h | ⟨m, hm, e, he⟩
      · exact h.elim
      · exact Or.inr ⟨m, hm, _, (totalOpen_inl A e).superset (mem_image_of_mem _ he)⟩
    · exact Or.inr ⟨m, by exact_mod_cast hm, _, (totalOpen_inr A e).superset he⟩

/-- The inclusion of `L` in `A` preserves and reflects the skeleta. -/
theorem incl_mem_total_skeletonLT {n : ℕ} {y : L} :
    A.incl y ∈ @skeletonLT _ _ _ _ _ (total A).instRelCWComplex n ↔ y ∈ skeletonLT (univ : Set L) n := by
  rw [mem_total_skeletonLT]
  constructor
  · rintro (⟨y', h, e⟩ | ⟨m, -, e, he⟩)
    · exact A.isClosedEmbedding_incl.injective e ▸ h
    · exact (CWOver.notMem_base A e he ⟨y, rfl⟩).elim
  · exact fun h => Or.inl ⟨y, h, rfl⟩

/-! ### Restriction of the base -/

/-- The complexes which contain `A`. -/
abbrev Above : Type 1 := @CWOver A.carrier _ _ (total A)

section Res

attribute [local instance] total

variable {A} (K : Above A)

/-- The cells of `A` outside `L`, in `K`. -/
@[instance_reducible]
noncomputable def midCW : RelCWComplex (range K.incl) (range (K.incl.comp A.incl)) :=
  @IsClosedEmbedding.relCWComplex _ _ _ _ _ K.isClosedEmbedding_incl univ (range A.incl) A.cw _ _ image_univ
    (range_comp K.incl A.incl).symm

theorem frontier_subset' (n : ℕ) (e : K.Cell n) :
    @cellFrontier _ _ _ _ K.cw n e ∩ range K.incl ⊆ (@skeletonLT _ _ _ _ _ (midCW K) n : Set K.carrier) := by
  rintro _ ⟨h, y, rfl⟩
  rw [midCW, IsClosedEmbedding.coe_skeletonLT_relCWComplex]
  refine mem_image_of_mem _ ((@mem_skeletonLT_iff _ _ _ _ _ A.cw _ _).2 ?_)
  rcases (mem_total_skeletonLT A).1 (K.cellular n e y h) with ⟨z, -, rfl⟩ | ⟨m, hm, e, he⟩
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr ⟨m, by exact_mod_cast hm, e, he⟩

/-- The CW structure of `K` relative to `L`. -/
@[instance_reducible]
noncomputable def resCW : RelCWComplex (univ : Set K.carrier) (range (K.incl.comp A.incl)) :=
  letI := midCW K
  letI := K.cw
  relCWComplexTrans univ (range K.incl) _ (frontier_subset' K)

/-- The `n`-cells of `K` outside `L`. -/
noncomputable def resEquiv (n : ℕ) : @cell _ _ _ _ (resCW K) n ≃ A.Cell n ⊕ K.Cell n :=
  letI := midCW K
  letI := K.cw
  (relCWComplexTransCellEquiv (frontier_subset' K) n).trans
    (Equiv.sumCongr (@IsClosedEmbedding.relCWComplexCellEquiv _ _ _ _ _ K.isClosedEmbedding_incl univ (range A.incl)
      A.cw _ _ image_univ (range_comp K.incl A.incl).symm n) (Equiv.refl _))

theorem coe_map_res_inl {n : ℕ} (e : A.Cell n) :
    ⇑(@RelCWComplex.map _ _ _ _ (resCW K) n ((resEquiv K n).symm (.inl e))) = K.incl ∘ A.char e := by
  let _ := midCW K
  let _ := K.cw
  refine (congrArg (fun e : PartialEquiv _ _ => ⇑e) (map_relCWComplexTrans_inl (frontier_subset' K) n
    ((@IsClosedEmbedding.relCWComplexCellEquiv _ _ _ _ _ K.isClosedEmbedding_incl univ (range A.incl)
      A.cw _ _ image_univ (range_comp K.incl A.incl).symm n).symm e))).trans ?_
  exact @IsClosedEmbedding.coe_map_relCWComplex _ _ _ _ _ K.isClosedEmbedding_incl univ (range A.incl)
    A.cw _ _ image_univ (range_comp K.incl A.incl).symm n _

theorem coe_map_res_inr {n : ℕ} (e : K.Cell n) :
    ⇑(@RelCWComplex.map _ _ _ _ (resCW K) n ((resEquiv K n).symm (.inr e))) = K.char e :=
  let _ := midCW K
  let _ := K.cw
  congrArg (fun e : PartialEquiv _ _ => ⇑e) (map_relCWComplexTrans_inr (frontier_subset' K) n e)

/-- The complex `K`, which contains `A`, as a complex which contains `L`. -/
noncomputable def res : CWOver L where
  carrier := K.carrier
  incl := K.incl.comp A.incl
  isClosedEmbedding_incl := K.isClosedEmbedding_incl.comp A.isClosedEmbedding_incl
  cw := resCW K
  finite := by
    refine @RelCWComplex.Finite.mk _ _ _ _ (resCW K) (@RelCWComplex.FiniteDimensional.mk _ _ _ _ (resCW K) ?_)
      (@RelCWComplex.FiniteType.mk _ _ _ _ (resCW K) fun n => ?_)
    · filter_upwards [A.finite.eventually_isEmpty_cell, K.finite.eventually_isEmpty_cell] with n h₁ h₂
      exact (resEquiv K n).isEmpty
    · have := A.finite.finite_cell n
      have := K.finite.finite_cell n
      exact Finite.of_equiv _ (resEquiv K n).symm
  cellular n e y := by
    obtain ⟨e | e, rfl⟩ := (resEquiv K n).symm.surjective e
    · rintro ⟨x, hx, hxy⟩
      rw [coe_map_res_inl] at hxy
      exact A.cellular n e y ⟨x, hx, K.isClosedEmbedding_incl.injective hxy⟩
    · rintro ⟨x, hx, hxy⟩
      rw [coe_map_res_inr] at hxy
      exact (incl_mem_total_skeletonLT A).1 (K.cellular n e _ ⟨x, hx, hxy⟩)

/-- A cell of `A` outside `L`, as a cell of `res K`. -/
noncomputable def lowCell {n : ℕ} (e : A.Cell n) : (res K).Cell n := (resEquiv K n).symm (.inl e)

/-- A cell of `K` outside `A`, as a cell of `res K`. -/
noncomputable def highCell {n : ℕ} (e : K.Cell n) : (res K).Cell n := (resEquiv K n).symm (.inr e)

theorem char_lowCell {n : ℕ} (e : A.Cell n) : (res K).char (lowCell K e) = K.incl ∘ A.char e := coe_map_res_inl K e

theorem char_highCell {n : ℕ} (e : K.Cell n) : (res K).char (highCell K e) = K.char e := coe_map_res_inr K e

theorem open_lowCell {n : ℕ} (e : A.Cell n) : (res K).openCell (lowCell K e) = K.incl '' A.openCell e :=
  (congrArg (· '' ball 0 1) (char_lowCell K e)).trans (image_comp _ _ _)

theorem open_highCell {n : ℕ} (e : K.Cell n) : (res K).openCell (highCell K e) = K.openCell e :=
  congrArg (· '' ball 0 1) (char_highCell K e)

theorem cell_cases {n : ℕ} (e : (res K).Cell n) : (∃ e' : A.Cell n, lowCell K e' = e) ∨ ∃ e' : K.Cell n, highCell K e' = e := by
  obtain ⟨e | e, rfl⟩ := (resEquiv K n).symm.surjective e
  exacts [Or.inl ⟨e, rfl⟩, Or.inr ⟨e, rfl⟩]

variable {K} {K' : Above A}

theorem cellularOver_res {φ : K.carrier → K'.carrier} (h : CellularOver K K' φ) :
    CellularOver (res K) (res K') φ := by
  refine ⟨fun y => h.1 (A.incl y), fun n e => ?_⟩
  rcases cell_cases K e with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨lowCell K' e, ?_⟩
    rw [open_lowCell, open_lowCell]
    exact (image_image _ _ _).trans (image_congr fun y _ => h.1 y)
  · obtain ⟨e', he⟩ := h.2 n e
    refine ⟨highCell K' e', ?_⟩
    rw [open_highCell, open_highCell]
    exact he

theorem isoRel_res (h : IsoRel K K') : IsoRel (res K) (res K') :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, cellularOver_res hφ⟩

theorem elementaryExpansion_res {m : ℕ} (h : ElementaryExpansion m K K') :
    ElementaryExpansion m (res K) (res K') := by
  obtain ⟨φ, h₁, h₂, f, E, h₃, g, h₄, h₅⟩ := h
  refine ⟨φ, h₁, cellularOver_res h₂, highCell K' f, highCell K' E, ?_, g, ?_, ?_⟩
  · rw [open_highCell, open_highCell]
    exact h₃
  · rw [open_highCell, char_highCell]
    exact h₄
  · rw [open_highCell, char_highCell]
    exact h₅

/-- **A deformation relative to `A` is a deformation relative to `L`.** -/
theorem deforms_res {n : ℕ} (h : Deforms n K K') : Deforms n (res K) (res K') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.imp isoRel_res fun ⟨m, hm, h⟩ => ⟨m, hm, elementaryExpansion_res h⟩)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Res

end CWOver

/-- A map as in `CellEmb` which is surjective on cells is an isomorphism over `L`. -/
theorem CellEmb.homeomorph {K K' : CWOver L} [CompactSpace L] (ε : CellEmb K K')
    (h : ∀ m, Function.Surjective (ε.α m)) : ∃ φ : K.carrier ≃ₜ K'.carrier, CellularOver K K' φ := by
  have hs : Function.Surjective ε.f := fun p => by
    rcases CWOver.cover K' p with ⟨y, rfl⟩ | ⟨m, e, he⟩
    · exact ε.base_mem_range y
    · exact (ε.mem_range_iff he).2 (h m e)
  exact ⟨ε.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective hs, ε.cellularOver⟩

end RelativeAC.Top
