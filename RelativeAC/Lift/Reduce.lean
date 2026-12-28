/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Slide.Main
import Mathlib.Data.Finset.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
/-!
# Two reductions for the independence of the lift

* `van_of_lifts`: for the independence of the lift it suffices to change one entry.
* `isZero_homology_target`: `H_m(S³ × (S³)^k) = 0` for `m > 3k + 3` (`TauCeti.isZero_singularHomology_of_lt`).
-/

open Module CategoryTheory CategoryTheory.Limits AlgebraicTopology Function
open scoped Quaternion
namespace RelativeAC.Lift

/-- `H_m(S³ × (S³)^k) = 0` for `m > 3k + 3`. -/
theorem isZero_homology_target (k : ℕ) {m : ℕ} (hm : 3 * k + 3 < m) (R : ModuleCat.{0} ℤ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj R).obj
      (TopCat.of (S3 × (Fin k → S3)))) := by
  have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨finrank_quat⟩
  let c1 : ChartedSpace (Fin k → E3) (Fin k → S3) := piChartedSpace (fun _ => E3) (fun _ => S3)
  let c2 : ChartedSpace (E3 × (Fin k → E3)) (S3 × (Fin k → S3)) :=
    prodChartedSpace E3 S3 (Fin k → E3) (Fin k → S3)
  have hd : finrank ℝ (E3 × (Fin k → E3)) = 3 * k + 3 := by
    rw [finrank_prod, finrank_pi_fintype]
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  exact TauCeti.isZero_singularHomology_of_lt R hd hm

/-- It suffices to change the lift in one entry. -/
theorem van_of_lifts (step : ∀ (k : ℕ) (w : Idx k → GF k), NormallyGenerates w →
      ∀ (W : Idx k → Word k) (i : Idx k) (u : Word k), IsLift W w → proj k u = w i → Van k W →
        Van k (update W i u)) : LiftIndependence := by
  classical
  intro k w hw W W' hW hW' hV
  have key : ∀ s : Finset (Idx k), IsLift (fun i => if i ∈ s then W' i else W i) w ∧
      Van k (fun i => if i ∈ s then W' i else W i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ⟨hW, hV⟩
    | insert a s ha ih =>
      have e : (fun i => if i ∈ insert a s then W' i else W i) =
          update (fun i => if i ∈ s then W' i else W i) a (W' a) := by
        funext l
        by_cases hl : l = a
        · subst hl
          simp
        · simp [hl]
      refine ⟨fun i => ?_, ?_⟩
      · show proj k (if i ∈ insert a s then W' i else W i) = w i
        split_ifs
        · exact hW' i
        · exact hW i
      · rw [e]
        exact step k w hw _ a _ ih.1 (hW' a) ih.2
  have h := (key Finset.univ).2
  simpa using h
end RelativeAC.Lift
