/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimThree

/-!
# Deformations of dimension at most 3 and Andrews–Curtis moves, relative to a complex

This is Lemma 2.1 of the paper. For `L` a point this is the known correspondence between `3`-deformations of `2`-complexes and
Andrews–Curtis moves on presentations.

* `acEquivalent_of_deforms`: Lemma 2.1. Let `K₁`, `K₂` be obtained from a path connected CW complex `L` by attaching `r` two-cells
  which realize the tuples `P`, `Q` in `π₁(L)`. If `K₁` can be transformed into `K₂` by a deformation of dimension at most `3` relative
  to `L`, then `(P, t₁, …, t_k)` and `φ(Q, t₁, …, t_k)` are equivalent in `π₁(L) ∗ F_k` for some `k` and some automorphism `φ` over
  `π₁(L)`.
* `IsBoundaryClass.iff_conj`: the class of the boundary of a cell is determined exactly up to conjugation and inversion.

The definitions are in `TopStatement.lean` (`CWOver`, `Deforms`, `IsTwoCellExtension`), `Realizes.lean` (`Realizes`), `Statement.lean`
(`ACEquivalent`) and `Bookkeeping/Algebra.lean` (`ST G k`, that is `G ∗ F_k`, and `stabT k P`, that is `(P, t₁, …, t_k)`). As in
`TopStatement.lean`, characteristic maps are not fixed during a deformation. In the paper `L` is finite and of dimension at most `2`; this
is not needed.
-/

open Set Metric Topology

namespace RelativeAC

open _root_.RelativeAC.Top

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]

/-- **Lemma 2.1 of the paper.** -/
theorem acEquivalent_of_deforms [PathConnectedSpace L] (l₀ : L) {r : ℕ} {K₁ K₂ : CWOver L}
    (h₁ : IsTwoCellExtension r K₁) (h₂ : IsTwoCellExtension r K₂) {P Q : Fin r → FundamentalGroup L l₀}
    (hP : Realizes K₁ l₀ P) (hQ : Realizes K₂ l₀ Q) (h : Deforms 3 K₁ K₂) :
    ∃ (k : ℕ) (φ : ST (FundamentalGroup L l₀) k ≃* ST (FundamentalGroup L l₀) k),
      (∀ x : FundamentalGroup L l₀, φ (Monoid.Coprod.inl x) = Monoid.Coprod.inl x) ∧
        ACEquivalent (stabT k P) (fun a => φ (stabT k Q a)) := by
  let ε := MulEquiv.refl (FundamentalGroup L l₀)
  have h1 : Good P ε K₁ := (good_iff_of_realizes h₁.2 cellClassStatement hP ε).2 (algGood_self P)
  have h2 : Good P ε K₂ := (good_of_deforms ε cellClassStatement kernelStatement expansionStatement edgeStatement
    twoFacesStatement h).1 h1
  exact ((good_iff_of_realizes h₂.2 cellClassStatement hQ ε).1 h2).exists_equiv

/-- If `g` is a class of the boundary of the cell `e`, then the others are the conjugates of `g` and of `g⁻¹`. -/
theorem IsBoundaryClass.iff_conj {K : CWOver L} {l₀ : L} {e : K.Cell 2} {g : FundamentalGroup L l₀}
    (h : IsBoundaryClass K l₀ e g) (g' : FundamentalGroup L l₀) :
    IsBoundaryClass K l₀ e g' ↔ IsConj g g' ∨ IsConj g⁻¹ g' := by
  obtain ⟨b, hb, hg⟩ := h
  refine Iff.trans ⟨?_, fun h => ⟨b, hb, h⟩⟩ (mem_genClass_iff infCyc_square (b := b) hg g')
  rintro ⟨b', hb', h⟩
  obtain rfl : b' = b := ContinuousMap.ext fun x => K.isClosedEmbedding_incl.injective ((hb' x).trans (hb x).symm)
  exact h

end RelativeAC
