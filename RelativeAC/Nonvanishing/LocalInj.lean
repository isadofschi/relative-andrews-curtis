/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Nonvanishing.Root
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Local injectivity at the zero

Let `c = u·ab`, `d = v·b` for given unit quaternions `u, v` near `1`. The traces of `c`, `d`, `cd⁻¹` satisfy
`tr c = tr d` and lie on the curve: two equations for `(s, n)`. At `u = v = 1` they are

    s² - n - s = 0,   s²(1 - s) - (1 - s - s²) = 0,

with an invertible derivative at `(s₀, n₀)`. So `(s, n)` is locally determined by `(u, v)`.
-/

open scoped Quaternion
open Topology

namespace RelativeAC

/-- A `C¹` map `F(x, q)` with `∂F/∂x` injective at `(a, b)` is injective in `x` near `(a, b)`, uniformly in `q`. -/
theorem exists_injOn_fst {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (F : X × Q → X) (a : X) (b : Q)
    (hF : ContDiffAt ℝ 1 F (a, b))
    (hinj : ∀ w : X, HasDerivAt (fun t : ℝ => F (a + t • w, b)) 0 0 → w = 0) :
    ∃ O ∈ 𝓝 (a, b), ∀ x ∈ O, ∀ y ∈ O, x.2 = y.2 → F x = F y → x = y := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  set L := fderiv ℝ F (a, b) with hLdef
  have hL : HasStrictFDerivAt F L (a, b) := hF.hasStrictFDerivAt_fderiv one_ne_zero
  let M : X × Q →L[ℝ] X × Q := L.prod (ContinuousLinearMap.snd ℝ X Q)
  have hM : HasStrictFDerivAt (fun p : X × Q => (F p, p.2)) M (a, b) := hL.prodMk hasStrictFDerivAt_snd
  have hMi : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, q⟩ hw
    obtain rfl : q = 0 := congrArg Prod.snd hw
    have h0 : L (w, 0) = 0 := congrArg Prod.fst hw
    have hl : HasDerivAt (fun t : ℝ => ((a + t • w, b) : X × Q)) (w, 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
      exact h1.prodMk (hasDerivAt_const _ _)
    have hL' : HasFDerivAt F L (a + (0 : ℝ) • w, b) := by
      rw [zero_smul, add_zero]
      exact hL.hasFDerivAt
    have h2 := hL'.comp_hasDerivAt (0 : ℝ) hl
    rw [h0] at h2
    rw [hinj w h2]
    rfl
  let e : (X × Q) ≃L[ℝ] (X × Q) :=
    (LinearEquiv.ofInjectiveEndo (M : (X × Q) →ₗ[ℝ] (X × Q)) hMi).toContinuousLinearEquiv
  have he : (e : (X × Q) →L[ℝ] (X × Q)) = M := ContinuousLinearMap.ext fun _ => rfl
  have hM' : HasStrictFDerivAt (fun p : X × Q => (F p, p.2)) (e : (X × Q) →L[ℝ] (X × Q)) (a, b) := by
    rw [he]
    exact hM
  let φ := hM'.toOpenPartialHomeomorph _
  refine ⟨φ.source, φ.open_source.mem_nhds hM'.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro x hx y hy h1 h2
  exact φ.injOn hx hy (Prod.ext h2 h1)

/-! ### The two equations -/

/-- The equation of the curve. -/
def crv (s n : ℝ) : ℝ := s ^ 2 * (1 - n) - (1 - n - n ^ 2)

/-- `(tr c - tr d, crv (tr d, tr cd⁻¹))` for `c = u·ab`, `d = v·b`. -/
noncomputable def eqs (p : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ])) : ℝ × ℝ :=
  (2 * (p.2.1 * (pA p.1.1 p.1.2 * pB p.1.1)).re - 2 * (p.2.2 * pB p.1.1).re,
    crv (2 * (p.2.2 * pB p.1.1).re) (2 * (p.2.1 * pA p.1.1 p.1.2 * star p.2.2).re))

/-- The real part as a continuous linear map. -/
noncomputable def reL : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun r q => by simp }

/-- The conjugation of `ℍ` as a continuous linear map. -/
noncomputable def starL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q => by simp }

theorem contDiffAt_quat_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f₀ f₁ f₂ f₃ : X → ℝ} {x : X}
    (h₀ : ContDiffAt ℝ 1 f₀ x) (h₁ : ContDiffAt ℝ 1 f₁ x) (h₂ : ContDiffAt ℝ 1 f₂ x) (h₃ : ContDiffAt ℝ 1 f₃ x) :
    ContDiffAt ℝ 1 (fun x => (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ])) x := by
  have h : (fun x => (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ])) = fun x =>
      f₀ x • (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) + f₁ x • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + f₂ x • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
        f₃ x • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
    funext x
    apply Quaternion.ext <;> simp
  rw [h]
  exact (((h₀.smul contDiffAt_const).add (h₁.smul contDiffAt_const)).add (h₂.smul contDiffAt_const)).add
    (h₃.smul contDiffAt_const)

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ} {x : X}

theorem contDiffAt_pR (hf : ContDiffAt ℝ 1 f x) (h : 0 < 1 - f x ^ 2 / 4) :
    ContDiffAt ℝ 1 (fun x => pR (f x)) x :=
  (contDiffAt_const.sub ((hf.pow 2).div_const 4)).sqrt h.ne'

theorem contDiffAt_pB (hf : ContDiffAt ℝ 1 f x) (h : 0 < 1 - f x ^ 2 / 4) :
    ContDiffAt ℝ 1 (fun x => pB (f x)) x :=
  contDiffAt_quat_mk (hf.div_const 2) (contDiffAt_pR hf h) contDiffAt_const contDiffAt_const

theorem contDiffAt_pA (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (h : Region (f x) (g x)) :
    ContDiffAt ℝ 1 (fun x => pA (f x) (g x)) x := by
  have hY : ContDiffAt ℝ 1 (fun x => pY (f x) (g x)) x :=
    ((hg.div_const 2).sub ((hf.pow 2).div_const 4)).fun_div (contDiffAt_pR hf h.rad_pos) h.pR_pos.ne'
  exact contDiffAt_quat_mk (hf.div_const 2) hY
    (((contDiffAt_const.sub ((hf.pow 2).div_const 4)).sub (hY.pow 2)).sqrt h.rad_pos'.ne') contDiffAt_const

end

theorem contDiffAt_eqs : ContDiffAt ℝ 1 eqs ((s₀, n₀), (1, 1)) := by
  have hs : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ]) => p.1.1) ((s₀, n₀), (1, 1)) := by fun_prop
  have hn : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ]) => p.1.2) ((s₀, n₀), (1, 1)) := by fun_prop
  have hu : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ]) => p.2.1) ((s₀, n₀), (1, 1)) := by fun_prop
  have hv : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ]) => p.2.2) ((s₀, n₀), (1, 1)) := by fun_prop
  have hA := contDiffAt_pA hs hn region₀
  have hB := contDiffAt_pB hs region₀.rad_pos
  have h1 := reL.contDiff.contDiffAt.comp _ (hu.mul (hA.mul hB))
  have h2 := reL.contDiff.contDiffAt.comp _ (hv.mul hB)
  have h3 := reL.contDiff.contDiffAt.comp _ ((hu.mul hA).mul (starL.contDiff.contDiffAt.comp _ hv))
  have h2' := contDiffAt_const (c := (2 : ℝ)).mul h2
  have h3' := contDiffAt_const (c := (2 : ℝ)).mul h3
  exact ((contDiffAt_const.mul h1).sub h2').prodMk
    (((h2'.pow 2).mul (contDiffAt_const.sub h3')).sub ((contDiffAt_const.sub h3').sub (h3'.pow 2)))

/-- The equations at `u = v = 1`. -/
theorem eqs_one {s n : ℝ} (h : 0 < 1 - s ^ 2 / 4) :
    eqs ((s, n), (1, 1)) = (s ^ 2 - n - s, crv s s) := by
  have hr : pR s * pY s n = n / 2 - s ^ 2 / 4 := mul_div_cancel₀ _ (Real.sqrt_pos.2 h).ne'
  have h1 : (pA s n * pB s).re = s ^ 2 / 2 - n / 2 := by
    rw [Quaternion.re_mul]
    show s / 2 * (s / 2) - pY s n * pR s - pZ s n * 0 - 0 * 0 = _
    linear_combination -hr
  show (2 * (1 * (pA s n * pB s)).re - 2 * (1 * pB s).re,
    crv (2 * (1 * pB s).re) (2 * (1 * pA s n * star 1).re)) = _
  rw [star_one, mul_one, one_mul, one_mul, one_mul, h1, re_pA, re_pB, mul_div_cancel₀ s two_ne_zero]
  refine Prod.ext ?_ rfl
  show 2 * (s ^ 2 / 2 - n / 2) - s = s ^ 2 - n - s
  ring

/-- **The coordinates `(s, n)` of `(a, b)` are locally determined by `u`, `v`.** -/
theorem eqs_injective : ∃ O ∈ 𝓝 (((s₀, n₀), (1, 1)) : (ℝ × ℝ) × (ℍ[ℝ] × ℍ[ℝ])),
    ∀ x ∈ O, ∀ y ∈ O, x.2 = y.2 → eqs x = eqs y → x = y := by
  refine exists_injOn_fst eqs (s₀, n₀) (1, 1) contDiffAt_eqs ?_
  rintro ⟨σ, ν⟩ hw
  have hs : HasDerivAt (fun t : ℝ => s₀ + t * σ) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add s₀
  have hn : HasDerivAt (fun t : ℝ => n₀ + t * ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ν).const_add n₀
  have hev : ∀ᶠ t : ℝ in 𝓝 0, eqs (((s₀, n₀) : ℝ × ℝ) + t • (σ, ν), (1, 1)) =
      ((s₀ + t * σ) ^ 2 - (n₀ + t * ν) - (s₀ + t * σ), crv (s₀ + t * σ) (s₀ + t * σ)) := by
    have hc : ContinuousAt (fun t : ℝ => 1 - (s₀ + t * σ) ^ 2 / 4) 0 := by fun_prop
    have h0 : 0 < (fun t : ℝ => 1 - (s₀ + t * σ) ^ 2 / 4) 0 := by
      simpa using region₀.rad_pos
    filter_upwards [hc.eventually_const_lt h0] with t ht
    exact eqs_one ht
  have h1 := hw.congr_of_eventuallyEq (Filter.EventuallyEq.symm hev)
  have h2 : HasDerivAt (fun t : ℝ => (s₀ + t * σ) ^ 2 - (n₀ + t * ν) - (s₀ + t * σ)) 0 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => crv (s₀ + t * σ) (s₀ + t * σ)) 0 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have e2 := h2.unique (((hs.fun_pow 2).sub hn).sub hs)
  have e3 := h3.unique (((hs.fun_pow 2).mul (hs.const_sub 1)).sub ((hs.const_sub 1).sub (hs.fun_pow 2)))
  simp at e2 e3
  have e3' : σ * (1 + 4 * s₀ - 3 * s₀ ^ 2) = 0 := by linear_combination -e3
  have hσ : σ = 0 := (mul_eq_zero.1 e3').resolve_right (by nlinarith [s₀_pos, s₀_lt])
  subst hσ
  have hν : ν = 0 := by linear_combination e2
  rw [hν]
  rfl

end RelativeAC
