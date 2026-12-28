/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# The local degree over a point with two preimages exchanged by a symmetry

Stated for abstract manifolds. If `f ∘ σ = f`, the fibre of `f` over `y` is `{p, σ p}` with `p ≠ σ p`, `f` is a
local homeomorphism at `p`, and `σ` is homotopic to the identity by a homotopy with compact fibre over `σ p`,
then both local indices are equal to the same sign, so the local degree is `±2`. No choice of orientations is
involved: the statement holds for all of them.
-/

open TauCeti Module Topology Filter

namespace RelativeAC

section General

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ}

/-- A self-map which is homotopic to the identity (with compact fibre over `σ p`), and for which `p` is the
only preimage of `σ p`, has local index `1` at `p`. -/
theorem localIndex_eq_one_of_homotopy (o : HomologicalOrientation M E n) (hE : finrank ℝ E = n)
    (σ : C(M, M)) {p : M} (hσ : σ ⁻¹' {σ p} = {p}) (H : (ContinuousMap.id M).Homotopy σ)
    (hH : IsCompact (H ⁻¹' {σ p})) : o.localIndex o σ p = 1 := by
  rw [← o.localDegree_eq_localIndex o hE hE σ hσ,
    ← o.localDegree_eq_of_homotopy_of_isCompact o hE hE H hH, o.localDegree_id hE]

/-- **The local degree over a point with two symmetric preimages is `±2`.** -/
theorem localDegree_of_two_points (o : HomologicalOrientation M E n)
    (o' : HomologicalOrientation N F n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (f : C(M, N))
    (σ : C(M, M)) {p : M} {y : N} (hfσ : f.comp σ = f) (hfib : f ⁻¹' {y} = {p, σ p}) (hne : p ≠ σ p)
    (hloc : IsLocalHomeomorphOn f {p}) (hσ : σ ⁻¹' {σ p} = {p})
    (H : (ContinuousMap.id M).Homotopy σ) (hH : IsCompact (H ⁻¹' {σ p})) :
    o.localDegree o' hE f y = 2 ∨ o.localDegree o' hE f y = -2 := by
  classical
  have hfin : (f ⁻¹' {y}).Finite := by
    rw [hfib]
    exact Set.toFinite _
  have hs : hfin.toFinset = {p, σ p} := by
    ext z
    simp [hfib]
  have hyσ : f (σ p) = y := by
    have h : σ p ∈ f ⁻¹' {y} := by
      rw [hfib]
      exact Or.inr rfl
    exact h
  -- `σ p` is isolated in its fibre
  have hiso : ∀ᶠ z in 𝓝[≠] (σ p), f z ≠ f (σ p) := by
    have ho : IsOpen (f ⁻¹' {y} \ {σ p})ᶜ := (hfin.sdiff).isClosed.isOpen_compl
    have hm : (f ⁻¹' {y} \ {σ p})ᶜ ∈ 𝓝 (σ p) := ho.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds hm, self_mem_nhdsWithin] with z hz hzne hfz
    exact hz ⟨hfz.trans hyσ, hzne⟩
  have hidx : o.localIndex o' f (σ p) = o.localIndex o' f p := by
    have h := o.localIndex_comp o o' hF (f := σ) (g := f) hiso
    rw [hfσ, localIndex_eq_one_of_homotopy o hE σ hσ H hH, mul_one] at h
    exact h.symm
  rw [o.localDegree_eq_sum_localIndex o' hE hF f hfin, hs, Finset.sum_pair hne, hidx]
  rcases o.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o' hF hloc
    (Set.mem_singleton p) with h | h
  · left
    rw [h]
    norm_num
  · right
    rw [h]
    norm_num

end General

end RelativeAC
