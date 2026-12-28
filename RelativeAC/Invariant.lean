/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Family
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-!
# The invariant: the map of `f_W` on local homology

`Van k W`: the map `H_n(Y, Y ∖ K; ℤ) → H_n((S³)^{k+2}, (S³)^{k+2} ∖ {1}; ℤ)` induced by `f_W` is zero, where
`n = dim Y = 3(k+2)`. As `H_n(X, X ∖ 1) ≅ ℤ`, and `H_n(Y, Y ∖ K)` has a fundamental class, this says that the
degree of `f_W` over `1` is zero. We only need "zero or not", so neither orientations nor signs appear in
the statement.

Proved here: the invariant is preserved by inversion and multiplication of entries, and it vanishes if `f_W` does not
take the value `1`. Theorem B is deduced from three statements, which are proved in other files:

* `SlideStatement` (`Slide/Main.lean`), used for the conjugation of an entry;
* `LiftIndependence` (`Lift/Main.lean`);
* `P₁Nonvanishing` (`Nonvanishing/Main.lean`).
-/

open CategoryTheory CategoryTheory.Limits TauCeti Function

namespace RelativeAC

/-- The coefficients `ℤ`, in the form in which TauCeti states orientations and degrees. -/
abbrev coeffZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The dimension `3(k+2)` of `Y k` and of `X k`. -/
abbrev dimY (k : ℕ) : ℕ := 3 * k + 6

/-- **The invariant vanishes**: `f_W` induces the zero map
`H_n(Y, Y ∖ K) → H_n(X, X ∖ {1})`. The hypothesis `h` says that `f_W` has no value `1` outside `K`; it holds
for lifts of normally generating tuples (`preimage_subset_K`). Where it matters (`P₁Nonvanishing`) the
hypothesis holds, so there is no vacuous truth there. -/
def Van (k : ℕ) (W : Idx k → Word k) : Prop :=
  ∀ h : fW W ⁻¹' ({1} : Set (X k)) ⊆ K k, localHomologyMap coeffZ (fW W) h (dimY k) = 0

/-! ### The three statements proved in other files -/

/-- **Conjugation of an entry.** Let `Φ(x, g)` be `x` with the `i`-th entry conjugated by `g`. Then `Φ` and the
projection `p(x, g) = x` induce the same map
`H_n(X × S³, (X ∖ {1}) × S³) → H_n(X, X ∖ {1})`. (The factor `X` comes first because TauCeti's relative cross
product has the pair in the first factor.) -/
def SlideStatement : Prop :=
  ∀ (k : ℕ) (i : Idx k) (Φ p : C(X k × S3, X k)),
    (∀ x g, Φ (x, g) = update x i (g * x i * g⁻¹)) → (∀ x g, p (x, g) = x) →
    ∀ (hΦ : Φ ⁻¹' ({1} : Set (X k)) ⊆ {q | q.1 = 1}) (hp : p ⁻¹' ({1} : Set (X k)) ⊆ {q | q.1 = 1}),
      localHomologyMap coeffZ Φ hΦ (dimY k) = localHomologyMap coeffZ p hp (dimY k)

/-- **Independence of the lift.** The invariant depends only on the tuple in `𝒢 ∗ F_k`, if this normally generates. -/
def LiftIndependence : Prop :=
  ∀ (k : ℕ) (w : Idx k → GF k), NormallyGenerates w →
    ∀ W W' : Idx k → Word k, IsLift W w → IsLift W' w → Van k W → Van k W'

/-- **Non-vanishing.** The invariant of `(P₁, t₁, …, t_k)` does not vanish (its value is `±2`). -/
def P₁Nonvanishing : Prop := ∀ k : ℕ, ¬ Van k (W₁ k)

/-! ### Homeomorphisms of the target which fix `1` -/

/-- If `f_{W'} = Φ ∘ f_W` and `Φ⁻¹(1) = {1}`, then vanishing passes from `W` to `W'`. -/
theorem van_of_comp {k : ℕ} {W W' : Idx k → Word k} (Φ : C(X k, X k))
    (h1 : ∀ x, Φ x = 1 ↔ x = 1) (hf : fW W' = Φ.comp (fW W)) (hW : Van k W) : Van k W' := by
  intro h'
  have hΦ : Φ ⁻¹' ({1} : Set (X k)) ⊆ {1} := fun x hx => (h1 x).1 hx
  have h : fW W ⁻¹' ({1} : Set (X k)) ⊆ K k := by
    intro y hy
    refine h' ?_
    show fW W' y = 1
    rw [hf]
    exact (h1 (fW W y)).2 hy
  have hcomp := localHomologyMap_comp coeffZ (fW W) Φ h hΦ (dimY k)
  rw [hW h, zero_comp] at hcomp
  rw [localHomologyMap_congr coeffZ hf h' (dimY k)]
  exact hcomp.symm

/-- `f` of a tuple with one changed entry. -/
theorem fW_update {k : ℕ} (W : Idx k → Word k) (i : Idx k) (u : Word k) (y : Y k) :
    fW (update W i u) y = update (fW W y) i (evW y u) := by
  funext l
  by_cases hl : l = i
  · rw [hl, update_self, fW_apply, update_self]
  · rw [update_of_ne hl, fW_apply, update_of_ne hl, fW_apply]

/-- The invariant is preserved by the inversion of an entry. -/
theorem van_inv (k : ℕ) (W : Idx k → Word k) (i : Idx k) (hW : Van k W) :
    Van k (update W i (W i)⁻¹) := by
  let Φ : C(X k, X k) :=
    ⟨fun x => update x i (x i)⁻¹, continuous_id.update i (continuous_apply i).inv⟩
  refine van_of_comp Φ (fun x => ?_) ?_ hW
  · show update x i (x i)⁻¹ = 1 ↔ x = 1
    constructor
    · intro h
      funext l
      by_cases hl : l = i
      · have h2 := congrFun h i
        rw [update_self] at h2
        rw [hl]
        exact inv_eq_one.1 h2
      · have h2 := congrFun h l
        rw [update_of_ne hl] at h2
        exact h2
    · intro h
      rw [h]
      funext l
      by_cases hl : l = i
      · rw [hl, update_self]
        exact inv_one
      · rw [update_of_ne hl]
  · ext1 y
    rw [fW_update, map_inv]
    rfl

/-- The invariant is preserved by the multiplication of an entry by another one. -/
theorem van_mul (k : ℕ) (W : Idx k → Word k) (i j : Idx k) (hij : j ≠ i) (hW : Van k W) :
    Van k (update W i (W i * W j)) := by
  let Φ : C(X k, X k) :=
    ⟨fun x => update x i (x i * x j),
      continuous_id.update i ((continuous_apply i).mul (continuous_apply j))⟩
  refine van_of_comp Φ (fun x => ?_) ?_ hW
  · show update x i (x i * x j) = 1 ↔ x = 1
    constructor
    · intro h
      have hj : x j = 1 := by
        have h2 := congrFun h j
        rw [update_of_ne hij] at h2
        exact h2
      funext l
      by_cases hl : l = i
      · have h2 := congrFun h i
        rw [update_self, hj, mul_one] at h2
        rw [hl]
        exact h2
      · have h2 := congrFun h l
        rw [update_of_ne hl] at h2
        exact h2
    · intro h
      rw [h]
      funext l
      by_cases hl : l = i
      · rw [hl, update_self]
        exact mul_one 1
      · rw [update_of_ne hl]
  · ext1 y
    rw [fW_update, map_mul]
    rfl

/-! ### Maps without the value `1` -/

/-- If `f_W` never takes the value `1`, the invariant vanishes: the map factors through the
local homology along the empty set, which is zero. -/
theorem van_of_ne_one {k : ℕ} {W : Idx k → Word k} (hW : ∀ y, fW W y ≠ 1) : Van k W := by
  intro h
  have h' : fW W ⁻¹' ({1} : Set (X k)) ⊆ ∅ := fun y hy => hW y hy
  have hfac := localHomologyRestriction_comp_localHomologyMap coeffZ (fW W) (Set.empty_subset (K k)) h'
    (dimY k)
  rw [(isZero_localHomology_empty coeffZ (dimY k)).eq_zero_of_tgt
    (localHomologyRestriction coeffZ (Set.empty_subset (K k)) (dimY k)), zero_comp] at hfac
  exact hfac.symm

/-- The invariant of `P₂` vanishes, after any substitution. -/
theorem van_W₂ (k : ℕ) (θ : Fin k → Word k) : Van k (fun i => substT θ (W₂ k i)) :=
  van_of_ne_one (fW_W₂_ne_one θ)

/-! ### Conjugation, from `SlideStatement` -/

/-- The formal part of the proof for conjugation: if `f = p ∘ G`, `f' = Φ ∘ G`, and `Φ`, `p` induce the same map on local
homology, then `f'` induces zero if `f` does. Stated for arbitrary spaces to keep elaboration cheap. -/
theorem localHomologyMap_eq_zero_of_slide {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {S : Set A} {T : Set B} {U : Set C} (G : C(A, B)) (Φ p : C(B, C))
    (f f' : C(A, C)) (hf : f = p.comp G) (hf' : f' = Φ.comp G) (hG : G ⁻¹' T ⊆ S) (hΦ : Φ ⁻¹' U ⊆ T)
    (hp : p ⁻¹' U ⊆ T) (h : f ⁻¹' U ⊆ S) (h' : f' ⁻¹' U ⊆ S) (n : ℕ)
    (hs : localHomologyMap coeffZ Φ hΦ n = localHomologyMap coeffZ p hp n)
    (h0 : localHomologyMap coeffZ f h n = 0) : localHomologyMap coeffZ f' h' n = 0 := by
  subst hf
  subst hf'
  have e1 := localHomologyMap_comp coeffZ G p hG hp n
  have e2 := localHomologyMap_comp coeffZ G Φ hG hΦ n
  rw [hs] at e2
  exact e2.symm.trans (e1.trans h0)

theorem continuous_conj_entry (k : ℕ) (i : Idx k) :
    Continuous fun q : X k × S3 => q.2 * q.1 i * q.2⁻¹ := by
  have h1 : Continuous fun q : X k × S3 => q.1 i := (continuous_apply i).comp continuous_fst
  have h2 : Continuous fun q : X k × S3 => q.2 := continuous_snd
  have h3 : Continuous fun q : X k × S3 => q.2 * q.1 i := h2.mul h1
  exact h3.mul h2.inv

/-- `Φ(x, g)` is `x` with the `i`-th entry conjugated by `g`. -/
noncomputable def slideMap (k : ℕ) (i : Idx k) : C(X k × S3, X k) where
  toFun q := update q.1 i (q.2 * q.1 i * q.2⁻¹)
  continuous_toFun :=
    Continuous.update (f := fun q : X k × S3 => q.1) continuous_fst i (continuous_conj_entry k i)

/-- The projection `X × S³ → X`. -/
noncomputable def slideProj (k : ℕ) : C(X k × S3, X k) := ⟨fun q => q.1, continuous_fst⟩

/-- `y ↦ (f_W(y), g(y))`. -/
noncomputable def slideGraph {k : ℕ} (W : Idx k → Word k) (g : Word k) : C(Y k, X k × S3) :=
  ⟨fun y => (fW W y, evW y g), (fW W).continuous.prodMk (continuous_evW g)⟩

/-- `Φ(x, g) = 1` only for `x = 1`. -/
theorem update_conj_eq_one_iff {k : ℕ} (i : Idx k) (g : S3) (x : X k) :
    update x i (g * x i * g⁻¹) = 1 ↔ x = 1 := by
  constructor
  · intro hx
    funext l
    by_cases hl : l = i
    · have h2 := congrFun hx i
      rw [update_self] at h2
      rw [hl]
      exact conj_eq_one_iff.1 h2
    · have h2 := congrFun hx l
      rw [update_of_ne hl] at h2
      exact h2
  · intro hx
    rw [hx]
    funext l
    by_cases hl : l = i
    · rw [hl, update_self]
      exact conj_eq_one_iff.2 rfl
    · rw [update_of_ne hl]

/-- `f` of a tuple with one conjugated entry. -/
theorem fW_conj {k : ℕ} (W : Idx k → Word k) (i : Idx k) (g : Word k) (y : Y k) :
    fW (update W i (g * W i * g⁻¹)) y = update (fW W y) i (evW y g * fW W y i * (evW y g)⁻¹) := by
  rw [fW_update, map_mul, map_mul, map_inv, fW_apply]

/-- The invariant is preserved by the conjugation of an entry. -/
theorem van_conj (hs : SlideStatement) (k : ℕ) (W : Idx k → Word k) (i : Idx k) (g : Word k)
    (hW : Van k W) : Van k (update W i (g * W i * g⁻¹)) := by
  intro h'
  have hΦ : slideMap k i ⁻¹' ({1} : Set (X k)) ⊆ {q | q.1 = 1} :=
    fun q hq => (update_conj_eq_one_iff i q.2 q.1).1 hq
  have hp : slideProj k ⁻¹' ({1} : Set (X k)) ⊆ {q | q.1 = 1} := fun q hq => hq
  have h : fW W ⁻¹' ({1} : Set (X k)) ⊆ K k := fun y hy =>
    h' ((fW_conj W i g y).trans ((update_conj_eq_one_iff i (evW y g) (fW W y)).2 hy))
  have hG : slideGraph W g ⁻¹' {q | q.1 = 1} ⊆ K k := fun y hy => h hy
  exact localHomologyMap_eq_zero_of_slide (slideGraph W g) (slideMap k i) (slideProj k) (fW W) _
    (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun y => fW_conj W i g y) hG hΦ hp h h' _
    (hs k i _ _ (fun _ _ => rfl) (fun _ _ => rfl) hΦ hp) (hW h)

/-! ### Theorem B from the three statements -/

theorem wordInvariant_van (hs : SlideStatement) (hl : LiftIndependence) : WordInvariant Van where
  inv := van_inv
  mul := van_mul
  conj := van_conj hs
  lift_indep := hl

/-- **Theorem B**, from the three statements. -/
theorem theoremB_of_statements (hs : SlideStatement) (hl : LiftIndependence) (h₁ : P₁Nonvanishing) :
    TheoremB :=
  theoremB_of_wordInvariant Van (wordInvariant_van hs hl) van_W₂ h₁

end RelativeAC
