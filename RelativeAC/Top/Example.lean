/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Statement
import RelativeAC.TopStatement
import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
import TauCeti.Topology.CWComplex.Abstract.Classical

/-!
# The complexes of the example

`LEx` is the complex of the presentation of `𝒢`, and `XEx w` is `LEx` with two `2`-cells attached along the words `w 0`,
`w 1`, as a finite CW complex containing `LEx`. The words `words₁`, `words₂` represent the pairs `P₁`, `P₂`.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti

namespace RelativeAC

/-- The complex `L` of the presentation of `𝒢`: one vertex, four edges, two `2`-cells. -/
abbrev LEx : Type := PresentationComplex relators

/-- The loop in the `1`-skeleton of `L` which spells the word `w`. -/
noncomputable def wordLoop (w : FreeGroup Gen) :
    Path (PresentationComplex.basepoint relators) (PresentationComplex.basepoint relators) :=
  (PresentationComplex.attachingLoop w).map (PresentationComplex.incl relators).continuous

/-- `L` with two `2`-cells attached along the words `w 0`, `w 1`. -/
abbrev XSpace (w : Fin 2 → FreeGroup Gen) : Type := TwoCellAttachment fun i => wordLoop (w i)

/-- The wedge of circles is mapped to the `1`-skeleton of `L`. -/
theorem incl_mem_skeletonLT (y : WedgeSum fun _ : Gen => (1 : Circle)) :
    PresentationComplex.incl relators y ∈ skeletonLT (univ : Set LEx) 2 := by
  have hy : y ∈ (univ : Set (WedgeSum fun _ : Gen => (1 : Circle))) := mem_univ y
  rw [← CWComplex.iUnion_openCell_eq_complex
    (C := (univ : Set (WedgeSum fun _ : Gen => (1 : Circle)))), mem_iUnion₂] at hy
  obtain ⟨m, j, x, hx, hxy⟩ := hy
  have hm : m < 2 := by
    by_contra h
    exact (WedgeSum.isEmpty_cell_circleCWComplex (S := Gen) (not_lt.1 h)).false j
  refine mem_skeletonLT_iff.2 (Or.inr ⟨m, by exact_mod_cast hm,
    (TwoCellAttachment.cwComplexCellEquiv
      (fun r : relators => PresentationComplex.attachingLoop r.val)
      (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) hm.ne).symm j, x, hx, ?_⟩)
  rw [← hxy]
  exact congrFun (TwoCellAttachment.coe_map_cwComplexCellEquiv_symm
    (fun r : relators => PresentationComplex.attachingLoop r.val)
      (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) hm.ne j) x

theorem wordLoop_mem_skeletonLT (w : FreeGroup Gen) (s : unitInterval) :
    wordLoop w s ∈ skeletonLT (univ : Set LEx) 2 :=
  incl_mem_skeletonLT _

section Example

variable (w : Fin 2 → FreeGroup Gen)

/-- The two cells of `XSpace w` outside `L`. -/
noncomputable instance cwXSpace : RelCWComplex (univ : Set (XSpace w))
    (range (TwoCellAttachment.incl fun i => wordLoop (w i))) :=
  (TwoCellAttachment.attachCells fun i => wordLoop (w i)).toRelativeCWComplex.toRelCWComplex

theorem isEmpty_cell_XSpace {n : ℕ} (hn : n ≠ 2) : IsEmpty (cell (univ : Set (XSpace w)) n) :=
  (TwoCellAttachment.attachCells fun i => wordLoop (w i)).isEmpty_cell_toRelCWComplex hn

/-- The `2`-cells of `XSpace w` outside `L` are indexed by `Fin 2`. -/
noncomputable def cellTwoXSpace : cell (univ : Set (XSpace w)) 2 ≃ Fin 2 :=
  (TwoCellAttachment.attachCells fun i => wordLoop (w i)).cellToRelCWComplexEquiv.trans
    (TwoCellAttachment.attachCellsEquiv _)

/-- The characteristic map of the `i`-th cell is the map of the disk given by the attachment along
`wordLoop (w i)`. -/
theorem map_cellTwoXSpace_symm (i : Fin 2) (x : Cube 2) :
    RelCWComplex.map (C := (univ : Set (XSpace w))) 2 ((cellTwoXSpace w).symm i) x =
      TwoCellAttachment.diskCell (fun i => wordLoop (w i)) i ((diskHomeomorphClosedBall 2).symm x) := by
  refine ((TwoCellAttachment.attachCells fun i => wordLoop (w i)).map_cellToRelCWComplexEquiv_symm
    ((TwoCellAttachment.attachCellsEquiv _).symm i) x).trans ?_
  rw [TwoCellAttachment.attachCells_cell]

theorem finite_XSpace : RelCWComplex.Finite (univ : Set (XSpace w)) where
  eventually_isEmpty_cell :=
    Filter.eventually_atTop.2 ⟨3, fun n hn => isEmpty_cell_XSpace w (by omega)⟩
  finite_cell n := by
    by_cases hn : n = 2
    · subst hn
      exact Finite.of_equiv _ (cellTwoXSpace w).symm
    · have := isEmpty_cell_XSpace w hn
      infer_instance

/-- The boundary of a cell of `XSpace w` meets `L` in the `1`-skeleton of `L`. -/
theorem cellular_XSpace (n : ℕ) (e : cell (univ : Set (XSpace w)) n) (y : LEx)
    (hy : TwoCellAttachment.incl (fun i => wordLoop (w i)) y ∈ cellFrontier n e) :
    y ∈ skeletonLT (univ : Set LEx) n := by
  by_cases hn : n = 2
  · subst hn
    obtain ⟨i, rfl⟩ := (cellTwoXSpace w).symm.surjective e
    obtain ⟨x, hx, hxy⟩ := hy
    have h := map_cellTwoXSpace_symm w i ⟨x, sphere_subset_closedBall hx⟩
    rw [TwoCellAttachment.diskCell_apply] at h
    rcases TwoCellAttachment.cell_eq_incl_iff.1 (h.symm.trans hxy) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h ▸ wordLoop_mem_skeletonLT _ _
    · rw [h, ← (wordLoop (w 0)).source]
      exact wordLoop_mem_skeletonLT _ _
  · exact ((isEmpty_cell_XSpace w hn).false e).elim

/-- `L` with two `2`-cells attached along the words `w 0`, `w 1`, as a finite CW complex containing `L`. -/
noncomputable def XEx : CWOver LEx where
  carrier := XSpace w
  incl := TwoCellAttachment.incl fun i => wordLoop (w i)
  isClosedEmbedding_incl := TwoCellAttachment.isClosedEmbedding_incl
  finite := finite_XSpace w
  cellular := cellular_XSpace w

theorem isTwoCellExtension_XEx : IsTwoCellExtension 2 (XEx w) :=
  ⟨(Nat.card_congr (cellTwoXSpace w)).trans (by simp), fun _ hn => isEmpty_cell_XSpace w hn⟩

end Example

open Gen in
/-- The words `abc⁻¹`, `bd⁻¹`. -/
def words₁ : Fin 2 → FreeGroup Gen := ![a.w * b.w * c.w⁻¹, b.w * d.w⁻¹]

open Gen in
/-- The words `b`, `d`. -/
def words₂ : Fin 2 → FreeGroup Gen := ![b.w, d.w]

/-- The words represent the pairs `P₁`, `P₂` of Theorem B. -/
theorem mk_words : (∀ i, PresentedGroup.mk relators (words₁ i) = P₁ i) ∧
    ∀ i, PresentedGroup.mk relators (words₂ i) = P₂ i := by
  constructor <;> intro i <;> fin_cases i <;> rfl

/-- There is no deformation of dimension 3 for the example. -/
def NotDeformsThree : Prop := ¬ Deforms 3 (XEx words₁) (XEx words₂)

theorem finite_LEx : RelCWComplex.Finite (univ : Set LEx) where
  eventually_isEmpty_cell :=
    Filter.eventually_atTop.2 ⟨3, fun _ hn => PresentationComplex.isEmpty_cell _ hn⟩
  finite_cell n := by
    have : Finite Gen := Finite.of_injective
      (fun s : Gen => (Gen.rec 0 1 2 3 s : Fin 4)) (by intro x y; cases x <;> cases y <;> simp)
    have : Finite relators := Set.Finite.to_subtype (by simp [relators])
    match n with
    | 0 => exact Finite.of_equiv Unit (Equiv.ofUnique _ _)
    | 1 => exact Finite.of_equiv _ (PresentationComplex.cellOneEquiv relators).symm
    | 2 => exact Finite.of_equiv _ (PresentationComplex.cellTwoEquiv relators).symm
    | n + 3 =>
      have := PresentationComplex.isEmpty_cell relators (n := n + 3) (by omega)
      infer_instance

end RelativeAC
