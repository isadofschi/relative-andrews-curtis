/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Invariant
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Non-vanishing from a local degree

`¬ Van k W` follows if, for some orientations, the local degree of `f_W` at `1` is not `0`. This reduces
`P₁Nonvanishing` to a statement on `TauCeti.HomologicalOrientation.localDegree`, for which TauCeti
has homotopy invariance, excision, sums over the fibre and products.
-/

open CategoryTheory TauCeti Module

namespace RelativeAC

section General

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ}

/-- If `f` induces the zero map `H_n(M, M ∖ S) → H_n(N, N ∖ {y})` for a compact set `S ⊇ f⁻¹(y)`, then the
local degree of `f` at `y` is zero: `f_*[M]_S = f_*[M]_{f⁻¹(y)} = deg_y(f) · o'(y)`. -/
theorem localDegree_eq_zero_of_map_eq_zero (o : HomologicalOrientation M E n)
    (o' : HomologicalOrientation N F n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (f : C(M, N))
    {y : N} {S : Set M} (hS : IsCompact S) (h : f ⁻¹' {y} ⊆ S)
    (h0 : localHomologyMap coeffZ f h n = 0) : o.localDegree o' hE f y = 0 := by
  have hc : IsCompact (f ⁻¹' {y}) :=
    hS.of_isClosed_subset (isClosed_singleton.preimage f.continuous) h
  have hr := localHomologyRestriction_comp_localHomologyMap coeffZ f h
    (Set.Subset.refl (f ⁻¹' {y})) n
  have hz : ∀ φ : localHomology coeffZ S n ⟶ localHomology coeffZ {y} n, φ = 0 →
      φ (o.fundamentalClassOn hE hS) = 0 := by
    intro φ hφ
    subst hφ
    rfl
  rw [o.localDegree_eq_iff o' hE hF f hc, zero_smul,
    ← o.localHomologyRestriction_fundamentalClassOn_of_subset hE hS hc h]
  exact hz _ (hr.trans h0)

end General

/-- `{|v| ≤ 1}` is compact in `S³ × (ℝ² × S¹) × (S³)^k`. -/
theorem isCompact_K (k : ℕ) : IsCompact (K k) := by
  have h : K k =
      (Set.univ : Set S3) ×ˢ ((Metric.closedBall (0 : E2) 1 ×ˢ (Set.univ : Set S1)) ×ˢ
        (Set.univ : Set (Fin k → S3))) := by
    ext y
    constructor
    · intro hy
      exact ⟨Set.mem_univ _, ⟨mem_closedBall_zero_iff.2 hy, Set.mem_univ _⟩, Set.mem_univ _⟩
    · intro hy
      exact mem_closedBall_zero_iff.1 hy.2.1.1
  rw [h]
  exact isCompact_univ.prod (((isCompact_closedBall (0 : E2) 1).prod isCompact_univ).prod isCompact_univ)

/-- The invariant does not vanish if, for some orientations, the local degree of `f_W` at `1` is not `0`. -/
theorem not_van_of_localDegree_ne_zero {k : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E (Y k)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F (X k)]
    (o : HomologicalOrientation (Y k) E (dimY k)) (o' : HomologicalOrientation (X k) F (dimY k))
    (hE : finrank ℝ E = dimY k) (hF : finrank ℝ F = dimY k) {W : Idx k → Word k}
    (h : fW W ⁻¹' ({1} : Set (X k)) ⊆ K k) (hd : o.localDegree o' hE (fW W) 1 ≠ 0) : ¬ Van k W :=
  fun hV => hd (localDegree_eq_zero_of_map_eq_zero o o' hE hF (fW W) (isCompact_K k) h (hV h))

end RelativeAC
