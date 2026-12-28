/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Invariant
import RelativeAC.Slide.Abstract
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Dimension.Constructions
/-!
# The slide statement

`slideStatement : SlideStatement`, from the slide lemma for abstract spaces and a chart of `(S³)^{k+2}` at `1`.
-/

open Module
open scoped Quaternion
namespace RelativeAC

theorem finrank_quat : finrank ℝ ℍ[ℝ] = 3 + 1 := Quaternion.finrank_eq_four

theorem pathConnectedSpace_S3 : PathConnectedSpace S3 := by
  have h : 1 < Module.rank ℝ ℍ[ℝ] := by
    rw [← finrank_eq_rank, finrank_quat]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere h 0 zero_le_one)

/-- A chart of `S³` at `x`. -/
noncomputable def chartS3 (x : S3) : OpenPartialHomeomorph S3 E3 :=
  haveI : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨finrank_quat⟩
  chartAt E3 x

theorem mem_chartS3 (x : S3) : x ∈ (chartS3 x).source := by
  have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨finrank_quat⟩
  exact mem_chart_source E3 x

/-- The product of these charts at `1 ∈ (S³)^{k+2}`. -/
noncomputable def chartX (k : ℕ) : OpenPartialHomeomorph (X k) (Idx k → E3) :=
  OpenPartialHomeomorph.pi fun _ => chartS3 1

theorem mem_chartX (k : ℕ) : (1 : X k) ∈ (chartX k).source := by
  intro i _
  exact mem_chartS3 1

theorem finrank_chartX (k : ℕ) : finrank ℝ (Idx k → E3) = dimY k := by
  rw [finrank_pi_fintype]
  simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul]
  ring
/-- Conjugation of an entry by an element of `S³` is homologically trivial. -/
theorem slideStatement : SlideStatement := by
  intro k i Φ p hΦe hpe hΦ hp
  have := pathConnectedSpace_S3
  refine Slide.slide (chartX k) (mem_chartX k) (finrank_chartX k) (1 : S3) Φ p (fun x => ?_) hpe hΦ hp
    coeffZ
  rw [hΦe, one_mul, inv_one, mul_one, Function.update_eq_self]

end RelativeAC
