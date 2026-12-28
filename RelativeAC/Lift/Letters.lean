/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Lift.Sphere

/-!
# Evaluation at arbitrary values of the letters
-/

namespace RelativeAC.Lift

/-- Letters with arbitrary values of `a, b, c, d, t_j`. -/
def letters {k : ℕ} (a b c d : S3) (τ : Fin k → S3) : Letter k → S3 :=
  Sum.elim (fun s => match s with
    | .a => a
    | .b => b
    | .c => c
    | .d => d) τ

theorem val_eq_letters {k : ℕ} (y : Y k) :
    val y = letters (qA y.2.1.1) (qB y.2.1.1) (y.1 * qA y.2.1.2.1 * y.1⁻¹)
      (y.1 * qB y.2.1.2.1 * y.1⁻¹) y.2.2 := by
  funext s
  match s with
  | Sum.inl Gen.a => rfl
  | Sum.inl Gen.b => rfl
  | Sum.inl Gen.c => rfl
  | Sum.inl Gen.d => rfl
  | Sum.inr _ => rfl

/-- Evaluation of a word at these letters. -/
noncomputable def evL {k : ℕ} (a b c d : S3) (τ : Fin k → S3) : Word k →* S3 :=
  FreeGroup.lift (letters a b c d τ)

theorem evW_eq_evL {k : ℕ} (y : Y k) :
    evW y = evL (qA y.2.1.1) (qB y.2.1.1) (y.1 * qA y.2.1.2.1 * y.1⁻¹)
      (y.1 * qB y.2.1.2.1 * y.1⁻¹) y.2.2 := by
  unfold evW evL
  rw [val_eq_letters]

theorem continuous_evL {k : ℕ} {Q : Type*} [TopologicalSpace Q] {a b c d : Q → S3} {τ : Q → Fin k → S3}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hτ : Continuous τ) (w : Word k) :
    Continuous fun q => evL (a q) (b q) (c q) (d q) (τ q) w := by
  induction w using FreeGroup.induction_on with
  | one =>
    have h : (fun q => evL (a q) (b q) (c q) (d q) (τ q) 1) = fun _ => 1 := funext fun q => map_one _
    rw [h]
    exact continuous_const
  | of s =>
    have h : (fun q => evL (a q) (b q) (c q) (d q) (τ q) (FreeGroup.of s)) =
        fun q => letters (a q) (b q) (c q) (d q) (τ q) s := funext fun q => FreeGroup.lift_apply_of
    rw [h]
    match s with
    | Sum.inl Gen.a => exact ha
    | Sum.inl Gen.b => exact hb
    | Sum.inl Gen.c => exact hc
    | Sum.inl Gen.d => exact hd
    | Sum.inr j => exact (continuous_apply j).comp hτ
  | inv_of s ih =>
    have h : (fun q => evL (a q) (b q) (c q) (d q) (τ q) (FreeGroup.of s)⁻¹) =
        fun q => (evL (a q) (b q) (c q) (d q) (τ q) (FreeGroup.of s))⁻¹ := funext fun q => map_inv _ _
    rw [h]
    exact ih.inv
  | mul u v ihu ihv =>
    have h : (fun q => evL (a q) (b q) (c q) (d q) (τ q) (u * v)) =
        fun q => evL (a q) (b q) (c q) (d q) (τ q) u * evL (a q) (b q) (c q) (d q) (τ q) v :=
      funext fun q => map_mul _ _ _
    rw [h]
    exact ihu.mul ihv

/-- `a`, `b` depend only on `clip v`, so `f_W` does too. -/
theorem evW_clip {k : ℕ} (h : S3) (x : E2) (γ : S1) (τ : Fin k → S3) (w : Word k) :
    evW ((h, (clip x, γ), τ) : Y k) w = evW ((h, (x, γ), τ) : Y k) w := by
  rw [evW_eq_evL, evW_eq_evL]
  show evL (qA (clip x)) (qB (clip x)) (h * qA γ.1 * h⁻¹) (h * qB γ.1 * h⁻¹) τ w =
    evL (qA x) (qB x) (h * qA γ.1 * h⁻¹) (h * qB γ.1 * h⁻¹) τ w
  rw [qA_clip, qB_clip]

end RelativeAC.Lift
