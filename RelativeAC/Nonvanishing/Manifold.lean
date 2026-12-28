/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Invariant
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.Topology.Algebra.Quaternion.Unitary
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Charts and orientations of `Y k` and `X k`

`Y k = S³ × (ℝ² × S¹) × (S³)^k` has charts in `EY k = ℝ³ × (ℝ² × ℝ¹) × (Fin k → ℝ³)`, and `X k` in `EX k = Idx k → ℝ³`,
with the Mathlib charts on spheres, products and powers. (The type tags `ModelProd`, `ModelPi` are definitionally equal
to the product and the power, with the same topology.)

`X k` is simply connected, so it has a homological orientation. `Y k` is not simply connected, but `ℝ² × S¹` is an open
subset of `ℝ² × ℝ¹` (`(v, γ) ↦ (e^{v₀} γ, v₁)`), so `Y k` is open in the simply connected manifold
`S³ × (ℝ² × ℝ¹) × (S³)^k`, and the orientation is pulled back.
-/

open TauCeti Module
open scoped Quaternion

namespace RelativeAC

/-! ### Charts -/

instance factFinrankQuaternion : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

noncomputable instance chartedSpaceS3 : ChartedSpace E3 S3 :=
  EuclideanSpace.instChartedSpaceSphere (n := 3)

instance factFinrankE2 : Fact (finrank ℝ E2 = 1 + 1) := ⟨by simp⟩

/-- `ℝ¹`. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

noncomputable instance chartedSpaceS1 : ChartedSpace E1 S1 :=
  EuclideanSpace.instChartedSpaceSphere (n := 1)

/-- The model of `Y k`. -/
abbrev EY (k : ℕ) : Type := E3 × (E2 × E1) × (Fin k → E3)

/-- The model of `X k`. -/
abbrev EX (k : ℕ) : Type := Idx k → E3

noncomputable instance chartedSpacePow (ι : Type) [Finite ι] : ChartedSpace (ι → E3) (ι → S3) :=
  piChartedSpace (fun _ : ι => E3) (fun _ : ι => S3)

noncomputable instance chartedSpaceMiddle : ChartedSpace (E2 × E1) (E2 × S1) :=
  prodChartedSpace E2 E2 E1 S1

noncomputable instance chartedSpaceTail (k : ℕ) :
    ChartedSpace ((E2 × E1) × (Fin k → E3)) ((E2 × S1) × (Fin k → S3)) :=
  prodChartedSpace (E2 × E1) (E2 × S1) (Fin k → E3) (Fin k → S3)

noncomputable instance chartedSpaceY (k : ℕ) : ChartedSpace (EY k) (Y k) :=
  prodChartedSpace E3 S3 ((E2 × E1) × (Fin k → E3)) ((E2 × S1) × (Fin k → S3))

/-- The simply connected manifold `S³ × (ℝ² × ℝ¹) × (S³)^k`, which contains `Y k` as an open subset. -/
abbrev Y' (k : ℕ) : Type := S3 × (E2 × E1) × (Fin k → S3)

noncomputable instance chartedSpaceTail' (k : ℕ) :
    ChartedSpace ((E2 × E1) × (Fin k → E3)) ((E2 × E1) × (Fin k → S3)) :=
  prodChartedSpace (E2 × E1) (E2 × E1) (Fin k → E3) (Fin k → S3)

noncomputable instance chartedSpaceY' (k : ℕ) : ChartedSpace (EY k) (Y' k) :=
  prodChartedSpace E3 S3 ((E2 × E1) × (Fin k → E3)) ((E2 × E1) × (Fin k → S3))

theorem finrank_E3 : finrank ℝ E3 = 3 := by simp

theorem finrank_EY (k : ℕ) : finrank ℝ (EY k) = dimY k := by
  rw [finrank_prod, finrank_prod, finrank_prod, finrank_pi_fintype, finrank_E3]
  simp
  ring

theorem finrank_EX (k : ℕ) : finrank ℝ (EX k) = dimY k := by
  rw [finrank_pi_fintype, finrank_E3]
  simp
  ring

/-! ### Simple connectivity -/

instance simplyConnectedSpace_S3 : SimplyConnectedSpace S3 :=
  Quaternion.unitaryHomeomorphSphere.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A product of simply connected spaces is simply connected. -/
theorem simplyConnectedSpace_pi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, SimplyConnectedSpace (Z i)] : SimplyConnectedSpace (∀ i, Z i) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance, fun a b => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  exact congrArg _ (funext fun i => Subsingleton.elim _ _)

instance simplyConnectedSpace_X (k : ℕ) : SimplyConnectedSpace (X k) := simplyConnectedSpace_pi

instance simplyConnectedSpace_Y' (k : ℕ) : SimplyConnectedSpace (Y' k) :=
  haveI : SimplyConnectedSpace (Fin k → S3) := simplyConnectedSpace_pi
  inferInstance

/-! ### The open embedding -/

/-- `(v, γ) ↦ (e^{v₀} γ, v₁)`. -/
noncomputable def torusEmb (p : E2 × S1) : E2 × E1 := (Real.exp (p.1 0) • p.2.1, !₂[p.1 1])

theorem continuous_torusEmb : Continuous torusEmb := by
  have h0 : Continuous fun p : E2 × S1 => p.1 0 := (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have h1 : Continuous fun p : E2 × S1 => p.1 1 := (PiLp.continuous_apply 2 _ 1).comp continuous_fst
  exact ((Real.continuous_exp.comp h0).smul (continuous_subtypeVal.comp continuous_snd)).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exact h1))

theorem torusEmb_injective : Function.Injective torusEmb := by
  rintro ⟨v, γ⟩ ⟨v', γ'⟩ h
  have h1 : Real.exp (v 0) • γ.1 = Real.exp (v' 0) • γ'.1 := congrArg Prod.fst h
  have h2 : v 1 = v' 1 := congrArg (fun q : E2 × E1 => q.2 0) h
  have h3 := congrArg norm h1
  rw [norm_smul, norm_smul, norm_S1, norm_S1, mul_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h3
  have h4 : v 0 = v' 0 := Real.exp_injective h3
  rw [h4] at h1
  have h5 : γ = γ' := Subtype.ext (smul_right_injective E2 (Real.exp_pos (v' 0)).ne' h1)
  have h6 : v = v' := by
    ext i
    fin_cases i
    · exact h4
    · exact h2
  rw [h5, h6]

/-- `Y k` as an open subset of `Y' k`. -/
noncomputable def embY (k : ℕ) (y : Y k) : Y' k := (y.1, torusEmb y.2.1, y.2.2)

theorem isOpenEmbedding_embY (k : ℕ) : Topology.IsOpenEmbedding (embY k) := by
  refine Continuous.isOpenEmbedding_of_injective (E := EY k) (F := EY k) ?_ ?_ rfl
  · exact continuous_fst.prodMk ((continuous_torusEmb.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  · rintro ⟨h, x, τ⟩ ⟨h', x', τ'⟩ e
    have e1 : h = h' := congrArg Prod.fst e
    have e2 : torusEmb x = torusEmb x' := congrArg (fun q : Y' k => q.2.1) e
    have e3 : τ = τ' := congrArg (fun q : Y' k => q.2.2) e
    rw [e1, torusEmb_injective e2, e3]

theorem nonempty_orientation_Y (k : ℕ) :
    Nonempty (HomologicalOrientation (Y k) (EY k) (dimY k)) := by
  obtain ⟨o⟩ : Nonempty (HomologicalOrientation (Y' k) (EY k) (dimY k)) :=
    HomologicalOrientation.nonempty_of_simplyConnectedSpace (finrank_EY k)
  exact ⟨o.comap (isOpenEmbedding_embY k)⟩

theorem nonempty_orientation_X (k : ℕ) :
    Nonempty (HomologicalOrientation (X k) (EX k) (dimY k)) :=
  HomologicalOrientation.nonempty_of_simplyConnectedSpace (finrank_EX k)

end RelativeAC
