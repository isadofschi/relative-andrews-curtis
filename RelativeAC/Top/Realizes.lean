/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.TopStatement
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The tuple realized by a complex

See Section 2 of the paper, the paragraph before Lemma 2.1. Definitions only; they use only Mathlib and `CWOver` from
`TopStatement.lean`. Let `K` be obtained from `L` by attaching `2`-cells.

* `IsBoundaryClass K l₀ e g`: the element `g` of `π₁(L, l₀)` is the class of the boundary of the `2`-cell `e`. The boundary is a free
  loop without an orientation, so `g` is determined up to conjugation and inversion only
  (this is proved in `RelativeWright.lean`, `IsBoundaryClass.iff_conj`).
* `Realizes K l₀ P`: the entries of the tuple `P` are the classes of the boundaries of the `2`-cells of `K` outside `L`.
-/

open Set Metric Topology

namespace RelativeAC

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]

/-- `g` is a class of the boundary of the `2`-cell `e`. The map `b` is the attaching map of `e`: the characteristic map,
restricted to the boundary `∂[-1,1]²` of the square, as a map into `L`. We take a generator `u` of the infinite cyclic group
`π₁(∂[-1,1]², s)`, its image under `b`, and transport this to the base point `l₀` along a path `p`. All choices of `s`, `u` and
`p` are allowed. -/
def IsBoundaryClass (K : CWOver L) (l₀ : L) (e : K.Cell 2) (g : FundamentalGroup L l₀) : Prop :=
  ∃ b : C(sphere (0 : Fin 2 → ℝ) 1, L), (∀ x, K.incl (b x) = K.char e x) ∧
    ∃ (s : sphere (0 : Fin 2 → ℝ) 1) (u : FundamentalGroup (sphere (0 : Fin 2 → ℝ) 1) s) (p : Path (b s) l₀),
      (∀ v, v ∈ Subgroup.zpowers u) ∧
        g = FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map b s u)

/-- `K` **realizes** the `r`-tuple `P` of elements of `π₁(L, l₀)`: there is a bijection `σ` from the indices to the `2`-cells
of `K` outside `L` such that `P i` is a class of the boundary of the cell `σ i`. -/
def Realizes (K : CWOver L) (l₀ : L) {r : ℕ} (P : Fin r → FundamentalGroup L l₀) : Prop :=
  ∃ σ : Fin r ≃ K.Cell 2, ∀ i, IsBoundaryClass K l₀ (σ i) (P i)

end RelativeAC
