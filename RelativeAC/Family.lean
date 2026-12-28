/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Reduction
import RelativeAC.Pairs

/-!
# The family of representations and the maps `f_W`

* `Y k = S³ × (ℝ² × S¹) × (S³)^k`, with points `y = (h, (v, γ), τ)`. It is an open manifold of dimension `3(k+2)`.
* `val y` gives the values of the letters: `(a, b) = (A, B)(v)`, `(c, d) = h (A, B)(γ) h⁻¹`, `tⱼ = τⱼ`.
* `evW y : Word k →* S³` is the evaluation of words, `fW W : Y k → (S³)^{k+2}` the map of a tuple of words.
* `evG`: for `|v| ≥ 1` the evaluation factors through `𝒢 ∗ F_k`. (For `|v| < 1` it does not: there
  `U(a,b) ≠ b`. The disc `|v| ≤ 1` fills the curve of representations of `⟨a, b | U(a,b) = b⟩`.)
* `fW_ne_one`: a normally generating tuple gives a map without the value `(1,…,1)` on `|v| ≥ 1`.
* `fW_W₂_ne_one`: the words of `P₂`, after any substitution in the letters `tⱼ`, give a map
  without the value `(1,…,1)` on *all* of `Y k`, since `b ≠ 1` everywhere.
-/

open scoped Quaternion

namespace RelativeAC

/-- The parameter space `S³ × (ℝ² × S¹) × (S³)^k`. -/
abbrev Y (k : ℕ) : Type := S3 × (E2 × S1) × (Fin k → S3)

/-- The target `(S³)^{k+2}`. -/
abbrev X (k : ℕ) : Type := Idx k → S3

/-- The compact set `|v| ≤ 1`. Outside of it the evaluation factors through `𝒢 ∗ F_k`. -/
def K (k : ℕ) : Set (Y k) := {y | ‖y.2.1.1‖ ≤ 1}

/-- Values of the generators of `𝒢`. -/
noncomputable def valG (h : S3) (x : E2 × S1) : Gen → S3
  | .a => qA x.1
  | .b => qB x.1
  | .c => h * qA x.2.1 * h⁻¹
  | .d => h * qB x.2.1 * h⁻¹

/-- Values of the letters. -/
noncomputable def val {k : ℕ} (y : Y k) : Letter k → S3 := Sum.elim (valG y.1 y.2.1) y.2.2

/-- Evaluation of words. -/
noncomputable def evW {k : ℕ} (y : Y k) : Word k →* S3 := FreeGroup.lift (val y)

theorem evW_inl {k : ℕ} (y : Y k) (s : Gen) :
    evW y (FreeGroup.of (Sum.inl s)) = valG y.1 y.2.1 s := FreeGroup.lift_apply_of

theorem evW_inr {k : ℕ} (y : Y k) (j : Fin k) : evW y (FreeGroup.of (Sum.inr j)) = y.2.2 j :=
  FreeGroup.lift_apply_of

/-! ### Continuity -/

theorem continuous_val {k : ℕ} (s : Letter k) : Continuous fun y : Y k => val y s := by
  have h1 : Continuous fun y : Y k => y.1 := continuous_fst
  have h2 : Continuous fun y : Y k => y.2.1.1 := continuous_fst.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun y : Y k => y.2.1.2.1 :=
    continuous_subtypeVal.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  match s with
  | Sum.inl Gen.a => exact continuous_qA.comp h2
  | Sum.inl Gen.b => exact continuous_qB.comp h2
  | Sum.inl Gen.c =>
    show Continuous fun y : Y k => y.1 * qA y.2.1.2.1 * y.1⁻¹
    exact (h1.mul (continuous_qA.comp h3)).mul h1.inv
  | Sum.inl Gen.d =>
    show Continuous fun y : Y k => y.1 * qB y.2.1.2.1 * y.1⁻¹
    exact (h1.mul (continuous_qB.comp h3)).mul h1.inv
  | Sum.inr j => exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)

theorem continuous_evW {k : ℕ} (w : Word k) : Continuous fun y : Y k => evW y w := by
  induction w using FreeGroup.induction_on with
  | one =>
    have h : (fun y : Y k => evW y 1) = fun _ => 1 := funext fun y => map_one (evW y)
    rw [h]
    exact continuous_const
  | of s =>
    have h : (fun y : Y k => evW y (FreeGroup.of s)) = fun y => val y s :=
      funext fun y => FreeGroup.lift_apply_of
    rw [h]
    exact continuous_val s
  | inv_of s ih =>
    have h : (fun y : Y k => evW y (FreeGroup.of s)⁻¹) = fun y => (evW y (FreeGroup.of s))⁻¹ :=
      funext fun y => map_inv (evW y) _
    rw [h]
    exact ih.inv
  | mul u v ihu ihv =>
    have h : (fun y : Y k => evW y (u * v)) = fun y => evW y u * evW y v :=
      funext fun y => map_mul (evW y) u v
    rw [h]
    exact ihu.mul ihv

/-- The map `f_W : Y → (S³)^{k+2}` of a tuple of words. -/
noncomputable def fW {k : ℕ} (W : Idx k → Word k) : C(Y k, X k) where
  toFun y i := evW y (W i)
  continuous_toFun := continuous_pi fun i => continuous_evW (W i)

theorem fW_apply {k : ℕ} (W : Idx k → Word k) (y : Y k) (i : Idx k) : fW W y i = evW y (W i) := rfl

/-! ### The factorisation for `|v| ≥ 1` -/

theorem conj_wordU {H : Type*} [Group H] (h x y : H) :
    wordU (h * x * h⁻¹) (h * y * h⁻¹) = h * wordU x y * h⁻¹ := by
  simp only [wordU, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem norm_S1 (γ : S1) : ‖γ.1‖ = 1 := mem_sphere_zero_iff_norm.1 γ.2

theorem valG_relations (h : S3) {x : E2 × S1} (hx : 1 ≤ ‖x.1‖) :
    Relations (valG h x .a) (valG h x .b) (valG h x .c) (valG h x .d) where
  ab := wordU_q hx
  cd := by
    show wordU (h * qA x.2.1 * h⁻¹) (h * qB x.2.1 * h⁻¹) = h * qB x.2.1 * h⁻¹
    rw [conj_wordU, wordU_q (norm_S1 x.2).ge]

/-- Four elements which satisfy the relations define a homomorphism on `𝒢`. -/
theorem lift_relators {H : Type*} [Group H] (f : Gen → H)
    (hf : Relations (f .a) (f .b) (f .c) (f .d)) :
    ∀ r ∈ relators, FreeGroup.lift f r = 1 := by
  intro r hr
  simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with h | h
  · rw [h, map_mul, map_inv, map_wordU, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.2 hf.ab
  · rw [h, map_mul, map_inv, map_wordU, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.2 hf.cd

/-- For `|v| ≥ 1`: the homomorphism `𝒢 ∗ F_k → S³` given by `y = (h, (v, γ), τ)`. -/
noncomputable def evG {k : ℕ} (y : Y k) (hx : 1 ≤ ‖y.2.1.1‖) : GF k →* S3 :=
  Monoid.Coprod.lift
    (PresentedGroup.toGroup (f := valG y.1 y.2.1) (lift_relators _ (valG_relations y.1 hx)))
    (FreeGroup.lift y.2.2)

/-- For `|v| ≥ 1`, the value of a word depends only on its image in `𝒢 ∗ F_k`. -/
theorem evG_proj {k : ℕ} (y : Y k) (hx : 1 ≤ ‖y.2.1.1‖) (w : Word k) :
    evG y hx (proj k w) = evW y w := by
  have h : (evG y hx).comp (proj k) = evW y := by
    refine FreeGroup.ext_hom _ _ fun s => ?_
    match s with
    | Sum.inl s =>
      show evG y hx (proj k (FreeGroup.of (Sum.inl s))) = evW y (FreeGroup.of (Sum.inl s))
      rw [proj_inl, evW_inl]
      show Monoid.Coprod.lift _ _ (Monoid.Coprod.inl s.g) = _
      rw [Monoid.Coprod.lift_apply_inl]
      exact PresentedGroup.toGroup.of _
    | Sum.inr j =>
      show evG y hx (proj k (FreeGroup.of (Sum.inr j))) = evW y (FreeGroup.of (Sum.inr j))
      rw [proj_inr, evW_inr]
      show Monoid.Coprod.lift _ _ (Monoid.Coprod.inr (FreeGroup.of j)) = _
      rw [Monoid.Coprod.lift_apply_inr]
      exact FreeGroup.lift_apply_of
  exact DFunLike.congr_fun h w

/-! ### Normally generating tuples do not vanish for `|v| ≥ 1` -/

/-- None of the representations is trivial, since `b` is never `1`. -/
theorem evG_ne_one {k : ℕ} (y : Y k) (hx : 1 ≤ ‖y.2.1.1‖) : evG y hx (incl k Gen.b.g) ≠ 1 := by
  rw [← proj_inl, evG_proj, evW_inl]
  exact qB_ne_one _

/-- If `W` lifts a normally generating tuple, then `f_W` does not take the value `1` for `|v| ≥ 1`. -/
theorem fW_ne_one {k : ℕ} {W : Idx k → Word k} {w : Idx k → GF k} (hW : IsLift W w)
    (hw : NormallyGenerates w) {y : Y k} (hx : 1 ≤ ‖y.2.1.1‖) : fW W y ≠ 1 := by
  intro h
  refine evG_ne_one y hx (hw.eq_one (evG y hx) (fun i => ?_) _)
  rw [← hW i, evG_proj]
  exact congrFun h i

/-- The preimage of `(1,…,1)` lies in the compact set `K`. -/
theorem preimage_subset_K {k : ℕ} {W : Idx k → Word k} {w : Idx k → GF k} (hW : IsLift W w)
    (hw : NormallyGenerates w) : fW W ⁻¹' {1} ⊆ K k := by
  intro y hy
  by_contra hx
  have hx' : 1 ≤ ‖y.2.1.1‖ := (not_le.1 hx).le
  exact fW_ne_one hW hw hx' hy

/-! ### The pair `P₂` -/

/-- The first word of `P₂` is `b`, and `b` is never `1`. The letters `tⱼ` play no role, so this holds after
any substitution `t ↦ θ`. -/
theorem fW_W₂_ne_one {k : ℕ} (θ : Fin k → Word k) (y : Y k) :
    fW (fun i => substT θ (W₂ k i)) y ≠ 1 := by
  intro h
  have h0 : evW y (substT θ (FreeGroup.of (Sum.inl Gen.b))) = 1 := congrFun h (Sum.inl 0)
  have hfix : substT θ (FreeGroup.of (Sum.inl Gen.b)) = FreeGroup.of (Sum.inl Gen.b) :=
    FreeGroup.lift_apply_of
  rw [hfix, evW_inl] at h0
  exact qB_ne_one _ h0

end RelativeAC
