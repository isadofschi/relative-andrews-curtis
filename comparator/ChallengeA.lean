/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Logic.Relation

/-!
# Challenge file for `lake comparator`: Theorem A

This file imports only Mathlib. It contains every definition needed to read Theorem A, copied from
`RelativeAC/TopStatement.lean`, and the theorem with `sorry`. The proof is in `RelativeAC.TheoremA`.
`lake comparator --config comparator/comparatorA.json` checks that the proof there is accepted by the kernel, uses only the three
standard axioms, and proves exactly the statement below: all definitions on which the statement depends are compared too.

What to check by eye: the definitions in this file, and nothing else.

* `CWOver L`: finite CW complexes containing the CW complex `L` as a subcomplex.
* `IsoRel`, `IsFreeFace`, `ElementaryExpansion`, `Deforms n`: isomorphisms, elementary expansions, and finite sequences of
  elementary expansions and collapses of dimension at most `n` which leave `L` fixed (Cohen, *A course in simple-homotopy
  theory*, §4, relative to `L`). They are allowed to change the characteristic maps and to replace a complex by
  an isomorphic one; this makes the relation larger, so the negative statement stronger.
* `IsTwoCellExtension k`: complexes obtained from `L` by attaching `k` cells of dimension `2`.
* `TheoremA`: the statement.
-/

open Set Metric Topology Topology.RelCWComplex

namespace RelativeAC

/-! ### Finite CW complexes with a fixed subcomplex -/

/-- A finite CW complex `K` which contains the CW complex `L` as a subcomplex (finitely many cells outside
`L`). Only the cells outside `L` are listed: `cw` says that `K` is a CW complex relative to `L`. The condition
`cellular` says that the boundary of an `n`-cell meets `L` only in cells of dimension less than `n`. With it, the
cells of `L` and the cells listed here form together a CW structure on `K`
(this is proved in `RelativeAC/Top/ChangeOfBase.lean`, `CWOver.total`). -/
structure CWOver (L : Type) [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)] where
  /-- the space `K` -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  /-- the inclusion of `L` -/
  incl : C(L, carrier)
  isClosedEmbedding_incl : IsClosedEmbedding incl
  /-- the cells outside `L` -/
  [cw : RelCWComplex (univ : Set carrier) (range incl)]
  finite : RelCWComplex.Finite (univ : Set carrier)
  cellular : ∀ (n : ℕ) (e : cell (univ : Set carrier) n) (y : L),
    incl y ∈ cellFrontier n e → y ∈ skeletonLT (univ : Set L) n

attribute [instance] CWOver.top CWOver.t2 CWOver.cw

section Deformations

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]

namespace CWOver

/-- The `n`-cells of `K` outside `L`. -/
abbrev Cell (K : CWOver L) (n : ℕ) : Type := cell (univ : Set K.carrier) n

/-- The characteristic map of a cell; it is used on the cube `Cube n = [-1,1]ⁿ`. -/
abbrev char (K : CWOver L) {n : ℕ} (e : K.Cell n) : (Fin n → ℝ) → K.carrier :=
  RelCWComplex.map (C := (univ : Set K.carrier)) n e

/-- The open cell `e`, as a subset of `K`. -/
abbrev openCell (K : CWOver L) {n : ℕ} (e : K.Cell n) : Set K.carrier :=
  RelCWComplex.openCell (C := (univ : Set K.carrier)) n e

end CWOver

/-- The cube `[-1,1]ⁿ` (the closed unit ball of `ℝⁿ` for the maximum norm). -/
abbrev Cube (n : ℕ) : Set (Fin n → ℝ) := closedBall 0 1

/-- The map `φ : K → K'` is the identity on `L` and carries every open cell of `K` onto an open cell of `K'` of
the same dimension. Nothing is required of the characteristic maps. -/
def CellularOver (K K' : CWOver L) (φ : K.carrier → K'.carrier) : Prop :=
  (∀ y, φ (K.incl y) = K'.incl y) ∧
    ∀ (n : ℕ) (e : K.Cell n), ∃ e' : K'.Cell n, φ '' K.openCell e = K'.openCell e'

/-- `K` and `K'` are isomorphic relative to `L`: there is a homeomorphism which is the identity on `L` and
carries cells onto cells. In particular `K` is isomorphic to itself with other characteristic maps. -/
def IsoRel (K K' : CWOver L) : Prop :=
  ∃ φ : K.carrier ≃ₜ K'.carrier, CellularOver K K' φ

/-- The point `(t, -1)` of the lower face of the cube `[-1,1]^{m+1}`. -/
def lowerFace {m : ℕ} (t : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.snoc t (-1)

/-- `f` is a **free face** of `E`, where `dim E = dim f + 1`: up to a homeomorphism `h` of the cube, the
characteristic map of `E` maps the interior of the lower face of the cube bijectively onto the open cell `f`, and
maps no other point of the boundary of the cube into `f`. (By compactness its restriction to the lower face is
then a characteristic map of `f`.) -/
def IsFreeFace (K : CWOver L) {m : ℕ} (f : K.Cell m) (E : K.Cell (m + 1)) : Prop :=
  ∃ h : Cube (m + 1) ≃ₜ Cube (m + 1),
    (∀ x : Cube (m + 1), x.1 ∈ sphere 0 1 →
      (K.char E (h x) ∈ K.openCell f ↔ ∃ t ∈ ball (0 : Fin m → ℝ) 1, x.1 = lowerFace t)) ∧
    ∀ p ∈ K.openCell f, ∃! x : Cube (m + 1), x.1 ∈ sphere 0 1 ∧ K.char E (h x) = p

/-- `K'` arises from `K` by an **elementary expansion** of dimension `m + 1`: `K` is a subcomplex of `K'`, there
are exactly two further cells `f` and `E`, of dimensions `m` and `m + 1`, and `f` is a free face of `E`.
Conversely, `K` then arises from `K'` by an elementary collapse. -/
def ElementaryExpansion (m : ℕ) (K K' : CWOver L) : Prop :=
  ∃ φ : C(K.carrier, K'.carrier), IsClosedEmbedding φ ∧ CellularOver K K' φ ∧
    ∃ (f : K'.Cell m) (E : K'.Cell (m + 1)),
      (range φ)ᶜ = K'.openCell f ∪ K'.openCell E ∧ IsFreeFace K' f E

/-- `K` can be transformed into `K'` by a finite sequence of elementary expansions and collapses of dimension
at most `n` which leaves `L` fixed: an **`n`-deformation relative to `L`**. (`Relation.EqvGen` is the
equivalence relation generated by the relation which follows.) -/
def Deforms (n : ℕ) : CWOver L → CWOver L → Prop :=
  Relation.EqvGen fun K K' => IsoRel K K' ∨ ∃ m, m + 1 ≤ n ∧ ElementaryExpansion m K K'

/-- `K` is obtained from `L` by attaching `k` cells of dimension `2`: there are exactly `k` cells of dimension `2`
outside `L`, and no others. -/
def IsTwoCellExtension (k : ℕ) (K : CWOver L) : Prop :=
  Nat.card (K.Cell 2) = k ∧ ∀ n, n ≠ 2 → IsEmpty (K.Cell n)

end Deformations

/-! ### Theorem A -/

/-- **Theorem A.** There are a finite connected CW complex `L` of dimension at most `2` and two contractible complexes
`X₁`, `X₂`, each obtained from `L` by attaching two `2`-cells, such that

* a finite sequence of elementary expansions and collapses of dimension at most `4` which leaves `L` fixed transforms
  `X₁` into `X₂`, but
* no such sequence of dimension at most `3` does. -/
def TheoremA : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (_ : T2Space L) (_ : CWComplex (univ : Set L)),
    RelCWComplex.Finite (univ : Set L) ∧ PathConnectedSpace L ∧
    (∀ n, 3 ≤ n → IsEmpty (cell (univ : Set L) n)) ∧
    ∃ X₁ X₂ : CWOver L, IsTwoCellExtension 2 X₁ ∧ IsTwoCellExtension 2 X₂ ∧
      ContractibleSpace X₁.carrier ∧ ContractibleSpace X₂.carrier ∧
      Deforms 4 X₁ X₂ ∧ ¬ Deforms 3 X₁ X₂

/-- **Theorem A.** -/
theorem theoremA : TheoremA := by
  sorry

end RelativeAC
