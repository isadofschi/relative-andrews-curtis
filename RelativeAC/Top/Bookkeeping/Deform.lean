/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Bookkeeping.Transport

/-!
# Theorem A, part (i): from CW complexes to systems of cells

`CWOver.cells K n`: the open `n`-cells of `K` outside `L`, as subsets of `K`. `CWOver.skel K n`: `L` together with the cells of
dimension less than `n`. `Good P ε K`: the property `GoodIn` for `K₁ = skel K 2`, the `2`-cells and the `3`-cells of `K`, and no cells of
dimension `≥ 4`. The result is `good_of_deforms`: `Good` is invariant under deformations of dimension at most `3`.
-/

open Set Metric Topology

namespace RelativeAC

open _root_.RelativeAC.Top

variable {L : Type} [TopologicalSpace L] [T2Space L] [Topology.CWComplex (univ : Set L)]

namespace CWOver

variable (K : CWOver L)

/-- The open `n`-cells outside `L`, as subsets. -/
def cells (n : ℕ) : Set (Set K.carrier) := range fun e : K.Cell n => K.openCell e

/-- The cells of dimension less than `n`. -/
def lower (n : ℕ) : Set (Set K.carrier) := { s | ∃ m < n, s ∈ K.cells m }

/-- `L` and the cells of dimension less than `n`. -/
def skel (n : ℕ) : Set K.carrier := un (range K.incl) (K.lower n)

theorem skel_eq (n : ℕ) : K.skel n = Topology.RelCWComplex.skeletonLT (univ : Set K.carrier) n := by
  ext x
  rw [SetLike.mem_coe, Topology.RelCWComplex.mem_skeletonLT_iff, skel, mem_un]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨m, hm, e, rfl⟩, hx⟩
    exact ⟨m, by exact_mod_cast hm, e, hx⟩
  · rintro ⟨m, hm, e, hx⟩
    exact ⟨_, ⟨m, by exact_mod_cast hm, e, rfl⟩, hx⟩

theorem incl_mem_skel (n : ℕ) (l : L) : K.incl l ∈ K.skel n := subset_un _ _ ⟨l, rfl⟩

theorem isClosed_skel (n : ℕ) : IsClosed (K.skel n) := by
  rw [skel_eq]
  exact (Topology.RelCWComplex.skeletonLT (univ : Set K.carrier) n).closed

variable {K}

theorem cell_nonempty {n : ℕ} {s : Set K.carrier} (hs : s ∈ K.cells n) : s.Nonempty := by
  obtain ⟨e, rfl⟩ := hs
  exact Topology.RelCWComplex.openCell_nonempty n e

theorem cell_eq {n m : ℕ} {s s' : Set K.carrier} (hs : s ∈ K.cells n) (hs' : s' ∈ K.cells m)
    (h : ¬ Disjoint s s') : n = m ∧ s = s' := by
  obtain ⟨e, rfl⟩ := hs
  obtain ⟨e', rfl⟩ := hs'
  have := Topology.RelCWComplex.eq_of_not_disjoint_openCell h
  cases this
  exact ⟨rfl, rfl⟩

theorem disjoint_incl_cell {n : ℕ} {s : Set K.carrier} (hs : s ∈ K.cells n) : Disjoint (range K.incl) s := by
  obtain ⟨e, rfl⟩ := hs
  exact (Topology.RelCWComplex.disjointBase n e).symm

theorem disjoint_skel_cell {n m : ℕ} {s : Set K.carrier} (hs : s ∈ K.cells n) (h : m ≤ n) :
    Disjoint (K.skel m) s := by
  refine disjoint_un (disjoint_incl_cell hs) ?_
  rintro s' ⟨k, hk, hs'⟩
  by_contra hd
  have := (cell_eq hs' hs hd).1
  omega

theorem mem_cases (x : K.carrier) : x ∈ range K.incl ∨ ∃ n, ∃ s ∈ K.cells n, x ∈ s := by
  have hx : x ∈ (univ : Set K.carrier) := mem_univ x
  rw [← Topology.RelCWComplex.union_iUnion_openCell_eq_complex (C := (univ : Set K.carrier))] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨n, e, hx⟩ := mem_iUnion₂.1 hx
    exact Or.inr ⟨n, _, ⟨e, rfl⟩, hx⟩

/-- Every cell is attached to every closed set which contains the lower skeleton and does not meet the cell. -/
theorem attached {n : ℕ} (e : K.Cell n) {A : Set K.carrier} (hA : IsClosed A) (hs : K.skel n ⊆ A)
    (hd : Disjoint A (K.openCell e)) : AttachedCell A (A ∪ K.openCell e) (K.char e) where
  isClosed := hA
  continuousOn := Topology.RelCWComplex.continuousOn n e
  injOn := by
    have := (Topology.RelCWComplex.map (C := (univ : Set K.carrier)) n e).injOn
    rwa [Topology.RelCWComplex.source_eq] at this
  disjoint := hd
  mapsTo x hx := hs (by
    rw [skel_eq]
    exact Topology.RelCWComplex.cellFrontier_subset_skeletonLT n e ⟨x, hx, rfl⟩)
  eq_union := rfl

theorem closure_cell {n : ℕ} {s : Set K.carrier} (hs : s ∈ K.cells n) : closure s ⊆ K.skel n ∪ s := by
  obtain ⟨e, rfl⟩ := hs
  exact (attached e (K.isClosed_skel n) subset_rfl (disjoint_skel_cell ⟨e, rfl⟩ le_rfl)).closure_subset

theorem skel_succ (n : ℕ) : K.skel (n + 1) = un (K.skel n) (K.cells n) := by
  ext x
  simp only [skel, mem_un, lower, mem_ofPred_eq]
  constructor
  · rintro (h | ⟨s, ⟨m, hm, hs⟩, hx⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
      · exact Or.inl (Or.inr ⟨s, ⟨m, h, hs⟩, hx⟩)
      · exact Or.inr ⟨s, hs, hx⟩
  · rintro ((h | ⟨s, ⟨m, hm, hs⟩, hx⟩) | ⟨s, hs, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, ⟨m, by omega, hs⟩, hx⟩
    · exact Or.inr ⟨s, ⟨n, by omega, hs⟩, hx⟩

variable (K) in
/-- The `2`-cells and the `3`-cells of a complex form a system in the sense of `Sys`. -/
theorem sys : Sys (K.skel 2) (K.cells 2) (K.cells 3) where
  closed := K.isClosed_skel 2
  finite := by
    have := K.finite.finite_cell 2
    exact finite_range _
  cell₂ := by
    rintro _ ⟨e, rfl⟩
    exact ⟨K.char e, rfl, attached e (K.isClosed_skel 2) subset_rfl (disjoint_skel_cell ⟨e, rfl⟩ le_rfl)⟩
  disj₂ e he e' he' h := by
    by_contra hd
    exact h (cell_eq he he' hd).2
  disj₁₃ E hE := disjoint_skel_cell hE (by omega)
  disj₂₃ e he E hE := by
    by_contra hd
    exact absurd (cell_eq he hE hd).1 (by omega)
  disj₃ e he e' he' h := by
    by_contra hd
    exact h (cell_eq he he' hd).2
  closure₃ E hE := by
    rw [← skel_succ]
    exact closure_cell hE

end CWOver

open CWOver

/-! ### Embeddings -/

section Embedding

variable {K K' : CWOver L} {φ : K.carrier → K'.carrier}

theorem CellularOver.cell (h : CellularOver K K' φ) {n : ℕ} {s : Set K.carrier} (hs : s ∈ K.cells n) :
    φ '' s ∈ K'.cells n := by
  obtain ⟨e, rfl⟩ := hs
  obtain ⟨e', he'⟩ := h.2 n e
  exact ⟨e', he'.symm⟩

theorem CellularOver.image_incl (h : CellularOver K K' φ) : φ '' range K.incl = range K'.incl := by
  rw [← range_comp]
  exact congrArg range (funext h.1)

/-- A cell of `K'` is the image of a cell of `K` or does not meet the image of `K`. -/
theorem CellularOver.cell_cases (h : CellularOver K K' φ) {n : ℕ} {s : Set K'.carrier} (hs : s ∈ K'.cells n) :
    s ∈ image φ '' K.cells n ∨ s ⊆ (range φ)ᶜ := by
  by_cases hd : s ⊆ (range φ)ᶜ
  · exact Or.inr hd
  · obtain ⟨_, hxs, hx⟩ := not_subset.1 hd
    obtain ⟨y, rfl⟩ := not_not.1 hx
    left
    rcases mem_cases y with hy | ⟨m, s', hs', hy⟩
    · have : φ y ∈ range K'.incl := h.image_incl ▸ mem_image_of_mem φ hy
      exact absurd hxs (disjoint_left.1 (disjoint_incl_cell hs) this)
    · obtain ⟨rfl, e⟩ := cell_eq (h.cell hs') hs (not_disjoint_iff.2 ⟨_, mem_image_of_mem φ hy, hxs⟩)
      exact ⟨s', hs', e⟩

theorem image_lower (φ : K.carrier → K'.carrier) (n : ℕ) :
    image φ '' K.lower n = { s | ∃ m < n, s ∈ image φ '' K.cells m } := by
  ext s
  constructor
  · rintro ⟨s, ⟨m, hm, hs⟩, rfl⟩
    exact ⟨m, hm, s, hs, rfl⟩
  · rintro ⟨m, hm, s, hs, rfl⟩
    exact ⟨s, ⟨m, hm, hs⟩, rfl⟩

theorem CellularOver.image_skel (h : CellularOver K K' φ) (n : ℕ) :
    φ '' K.skel n = un (range K'.incl) { s | ∃ m < n, s ∈ image φ '' K.cells m } := by
  rw [skel, image_un, h.image_incl, image_lower]

end Embedding

theorem Top.Sys.push {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X'] {φ : X → X'}
    (hφ : IsClosedEmbedding φ) {K₁ : Set X} {C₂ C₃ : Set (Set X)} (hS : Sys K₁ C₂ C₃) :
    Sys (φ '' K₁) (image φ '' C₂) (image φ '' C₃) where
  closed := hφ.isClosedMap _ hS.closed
  finite := hS.finite.image _
  cell₂ := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨Φ, hΦ, h⟩ := hS.cell₂ e he
    have h' := h.push hφ
    rw [image_union] at h'
    exact ⟨φ ∘ Φ, by rw [image_comp, hΦ], h'⟩
  disj₂ := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ h
    exact (disjoint_image_iff hφ.injective).2 (hS.disj₂ e he e' he' fun h' => h (h' ▸ rfl))
  disj₁₃ := by
    rintro _ ⟨E, hE, rfl⟩
    exact (disjoint_image_iff hφ.injective).2 (hS.disj₁₃ E hE)
  disj₂₃ := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    exact (disjoint_image_iff hφ.injective).2 (hS.disj₂₃ e he e' he')
  disj₃ := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ h
    exact (disjoint_image_iff hφ.injective).2 (hS.disj₃ e he e' he' fun h' => h (h' ▸ rfl))
  closure₃ := by
    rintro _ ⟨E, hE, rfl⟩
    rw [hφ.closure_image_eq, ← image_un, ← image_union]
    exact image_mono (hS.closure₃ E hE)

/-! ### The property `Good` -/

variable {G κ : Type} [Group G] [DecidableEq κ] {P : κ → G} {l₀ : L} (ε : G ≃* FundamentalGroup L l₀)

variable (P) in
/-- See the head of the file. -/
def Good (K : CWOver L) : Prop :=
  (∀ n, 4 ≤ n → K.cells n = ∅) ∧ GoodIn P ε K.incl (K.skel 2) (K.cells 2) (K.cells 3)

theorem good_isoRel (I1 : CellClassStatement) {K K' : CWOver L} (h : IsoRel K K') : Good P ε K ↔ Good P ε K' := by
  obtain ⟨φ, hφ⟩ := h
  have hc : ∀ n, K'.cells n = image φ '' K.cells n := fun n => by
    refine Subset.antisymm (fun s hs => ?_) ?_
    · refine (hφ.cell_cases hs).resolve_right fun h => ?_
      obtain ⟨x, hx⟩ := cell_nonempty hs
      exact h hx (φ.surjective x)
    · rintro _ ⟨s, hs, rfl⟩
      exact hφ.cell hs
  have hs : K'.skel 2 = φ '' K.skel 2 := by
    rw [hφ.image_skel, skel, lower]
    simp only [hc]
  unfold Good
  rw [hs, hc 2, hc 3, ← goodIn_image I1 φ.isClosedEmbedding ε K.incl K'.incl (fun l => (hφ.1 l).symm) K.sys]
  simp only [hc, image_eq_empty]

/-- The cells of an elementary expansion. -/
theorem cells_expansion {K K' : CWOver L} {φ : K.carrier → K'.carrier} (hφ : CellularOver K K' φ) {m : ℕ}
    {f : K'.Cell m} {E : K'.Cell (m + 1)} (h : (range φ)ᶜ = K'.openCell f ∪ K'.openCell E) (n : ℕ) :
    K'.cells n = image φ '' K.cells n ∪
      { s | (n = m ∧ s = K'.openCell f) ∨ (n = m + 1 ∧ s = K'.openCell E) } := by
  refine Subset.antisymm (fun s hs => ?_) ?_
  · refine (hφ.cell_cases hs).imp id fun hd => ?_
    obtain ⟨x, hx⟩ := cell_nonempty hs
    rcases h ▸ hd hx with h1 | h1
    · exact Or.inl (cell_eq hs ⟨f, rfl⟩ (not_disjoint_iff.2 ⟨x, hx, h1⟩))
    · exact Or.inr (cell_eq hs ⟨E, rfl⟩ (not_disjoint_iff.2 ⟨x, hx, h1⟩))
  · rintro s (⟨s, hs, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hφ.cell hs
    · exact ⟨f, rfl⟩
    · exact ⟨E, rfl⟩

theorem good_expansion (I1 : CellClassStatement) (I2 : KernelStatement) (I3 : ExpansionStatement)
    (I4 : EdgeStatement) (I5 : TwoFacesStatement) {K K' : CWOver L} {m : ℕ} (hm : m + 1 ≤ 3)
    (h : ElementaryExpansion m K K') : Good P ε K ↔ Good P ε K' := by
  obtain ⟨φ, hemb, hφ, f, E, hc, hF⟩ := h
  have hcells := cells_expansion hφ hc
  have hF' : FreeFace (K'.openCell f) (K'.char E) := hF
  have hSp := K.sys.push hemb
  have hi : ∀ l, K'.incl l ∈ φ '' K.skel 2 := fun l => ⟨K.incl l, K.incl_mem_skel 2 l, hφ.1 l⟩
  have hfE : Disjoint (K'.openCell f) (K'.openCell E) := by
    by_contra hd
    have := (cell_eq (K := K') ⟨f, rfl⟩ ⟨E, rfl⟩ hd).1
    omega
  have hfφ : ∀ A : Set K.carrier, Disjoint (φ '' A) (K'.openCell f) := fun A =>
    disjoint_left.2 fun x hx hf => (hc ▸ Or.inl hf : x ∈ (range φ)ᶜ) (image_subset_range _ _ hx)
  have hEφ : ∀ A : Set K.carrier, Disjoint (φ '' A) (K'.openCell E) := fun A =>
    disjoint_left.2 fun x hx hf => (hc ▸ Or.inr hf : x ∈ (range φ)ᶜ) (image_subset_range _ _ hx)
  have hnew : ∀ {s : Set K'.carrier} {n k : ℕ}, s ∈ K'.cells n → (∀ A : Set K.carrier, Disjoint (φ '' A) s) →
      s ∉ image φ '' K.cells k := by
    rintro _ n k hs hd ⟨s, -, rfl⟩
    obtain ⟨x, hx⟩ := cell_nonempty hs
    exact disjoint_left.1 (hd s) hx hx
  have hfC : ∀ k, K'.openCell f ∉ image φ '' K.cells k := fun k => hnew ⟨f, rfl⟩ hfφ
  have hEC : ∀ k, K'.openCell E ∉ image φ '' K.cells k := fun k => hnew ⟨E, rfl⟩ hEφ
  have hdim : (∀ n, 4 ≤ n → K.cells n = ∅) ↔ ∀ n, 4 ≤ n → K'.cells n = ∅ := by
    refine forall₂_congr fun n hn => ?_
    rw [hcells n]
    have : { s | (n = m ∧ s = K'.openCell f) ∨ (n = m + 1 ∧ s = K'.openCell E) } = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    rw [this, union_empty, image_eq_empty]
  unfold Good
  rw [hdim, goodIn_image I1 hemb ε K.incl K'.incl (fun l => (hφ.1 l).symm) K.sys]
  refine and_congr_right fun _ => ?_
  have hS' := K'.sys
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · -- dimension 1
    have h2 : K'.cells 2 = image φ '' K.cells 2 := by rw [hcells 2]; simp
    have h3 : K'.cells 3 = image φ '' K.cells 3 := by rw [hcells 3]; simp
    have hsk1 : K'.skel 1 ⊆ φ '' K.skel 2 ∪ K'.openCell f := by
      rw [hφ.image_skel]
      rintro x (hx | ⟨s, ⟨k, hk, hs⟩, hx⟩)
      · exact Or.inl (Or.inl hx)
      · obtain rfl : k = 0 := by omega
        rw [hcells 0] at hs
        rcases hs with hs | ⟨-, rfl⟩ | ⟨h, -⟩
        · exact Or.inl (Or.inr ⟨s, ⟨0, by omega, hs⟩, hx⟩)
        · exact Or.inr hx
        · omega
    have hsk : K'.skel 2 = (φ '' K.skel 2 ∪ K'.openCell f) ∪ K'.openCell E := by
      refine Subset.antisymm ?_ (union_subset (union_subset ?_ ?_) ?_)
      · rw [skel_succ]
        rintro x (hx | ⟨s, hs, hx⟩)
        · exact Or.inl (hsk1 hx)
        · rw [hcells 1] at hs
          rcases hs with hs | ⟨h, -⟩ | ⟨-, rfl⟩
          · refine Or.inl (Or.inl ?_)
            rw [hφ.image_skel]
            exact Or.inr ⟨s, ⟨1, by omega, hs⟩, hx⟩
          · omega
          · exact Or.inr hx
      · rw [hφ.image_skel]
        refine un_mono subset_rfl ?_
        rintro s ⟨k, hk, s, hs, rfl⟩
        exact ⟨k, hk, hφ.cell hs⟩
      · exact cell_subset_un _ ⟨0, by omega, f, rfl⟩
      · exact cell_subset_un _ ⟨1, by omega, E, rfl⟩
    have a₁ : AttachedCell (φ '' K.skel 2) (φ '' K.skel 2 ∪ K'.openCell f) (K'.char f) := by
      refine attached f hSp.closed ?_ (hfφ _)
      rw [hφ.image_skel]
      rintro x (hx | ⟨s, ⟨k, hk, -⟩, -⟩)
      · exact Or.inl hx
      · omega
    have a₂ := attached E a₁.isClosed_union hsk1 (disjoint_union_left.2 ⟨hEφ _, hfE⟩)
    rw [← hsk] at a₂
    have hsub : φ '' K.skel 2 ⊆ K'.skel 2 := hsk ▸ subset_union_left.trans subset_union_left
    have hI := I3 _ 0 _ _ _ _ _ a₁ a₂ hF' hsub
    rw [h2, h3] at hS' ⊢
    exact goodIn_base ε K'.incl I1 hsub hSp hS' hi hI.1 hI.2
  · -- dimension 2
    have h2 : K'.cells 2 = insert (K'.openCell E) (image φ '' K.cells 2) := by
      rw [hcells 2, union_comm]; ext s; simp
    have h3 : K'.cells 3 = image φ '' K.cells 3 := by rw [hcells 3]; simp
    have hsk1 : K'.skel 1 ⊆ φ '' K.skel 2 := by
      rw [hφ.image_skel]
      refine un_mono subset_rfl ?_
      rintro s ⟨k, hk, hs⟩
      rw [hcells k] at hs
      rcases hs with hs | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨k, by omega, hs⟩
      · omega
      · omega
    have hsk : K'.skel 2 = φ '' K.skel 2 ∪ K'.openCell f := by
      refine Subset.antisymm ?_ (union_subset ?_ ?_)
      · rw [skel_succ]
        rintro x (hx | ⟨s, hs, hx⟩)
        · exact Or.inl (hsk1 hx)
        · rw [hcells 1] at hs
          rcases hs with hs | ⟨-, rfl⟩ | ⟨h, -⟩
          · refine Or.inl ?_
            rw [hφ.image_skel]
            exact Or.inr ⟨s, ⟨1, by omega, hs⟩, hx⟩
          · exact Or.inr hx
          · omega
      · rw [hφ.image_skel]
        refine un_mono subset_rfl ?_
        rintro s ⟨k, hk, s, hs, rfl⟩
        exact ⟨k, hk, hφ.cell hs⟩
      · exact cell_subset_un _ ⟨1, by omega, f, rfl⟩
    have a₁ := attached f hSp.closed hsk1 (hfφ _)
    have a₂ := attached E a₁.isClosed_union hsk.subset (disjoint_union_left.2 ⟨hEφ _, hfE⟩)
    rw [h2, h3, hsk] at hS' ⊢
    exact goodIn_edge ε K'.incl I1 I4 a₁ rfl a₂ rfl hF' (hEC 2) hSp hS' hi
  · -- dimension 3
    have h2 : K'.cells 2 = insert (K'.openCell f) (image φ '' K.cells 2) := by
      rw [hcells 2, union_comm]; ext s; simp
    have h3 : K'.cells 3 = insert (K'.openCell E) (image φ '' K.cells 3) := by
      rw [hcells 3, union_comm]; ext s; simp
    have hsk : K'.skel 2 = φ '' K.skel 2 := by
      rw [hφ.image_skel, skel]
      congr 1
      ext s
      refine exists_congr fun k => and_congr_right fun hk => ?_
      rw [hcells k]
      refine ⟨fun hs => hs.resolve_right ?_, Or.inl⟩
      rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
    have a₂ := attached E (K'.isClosed_skel 3) subset_rfl (disjoint_skel_cell ⟨E, rfl⟩ le_rfl)
    rw [skel_succ] at a₂
    rw [h2, h3, hsk] at hS'
    rw [h2, hsk] at a₂
    rw [h2, h3, hsk]
    exact ⟨fun h => h.expand₃ ε K'.incl (hfC 2) (hEC 3) a₂ rfl hF',
      fun h => h.collapse₃ ε K'.incl I1 I2 I3 I5 hS' (hfC 2) (hEC 3) a₂ rfl hF' hSp.closure₃⟩

/-- **`Good` is invariant under deformations of dimension at most `3` relative to `L`.** -/
theorem good_of_deforms (I1 : CellClassStatement) (I2 : KernelStatement) (I3 : ExpansionStatement)
    (I4 : EdgeStatement) (I5 : TwoFacesStatement) {K K' : CWOver L} (h : Deforms 3 K K') :
    Good P ε K ↔ Good P ε K' := by
  unfold Deforms at h
  induction h with
  | rel K K' h =>
    rcases h with h | ⟨m, hm, h⟩
    · exact good_isoRel ε I1 h
    · exact good_expansion ε I1 I2 I3 I4 I5 hm h
  | refl K => exact Iff.rfl
  | symm K K' _ ih => exact ih.symm
  | trans K K' K'' _ _ ih ih' => exact ih.trans ih'

end RelativeAC
