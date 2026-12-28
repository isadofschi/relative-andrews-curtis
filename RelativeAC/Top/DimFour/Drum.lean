/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Edge.CubeRetract

/-!
# Maps on the boundary of a cube, from two faces and the sides

The boundary of `Cube (n+1)` consists of the lower face, the upper face
and the sides `∂Cube n × [-1,1]` (`sphere_cases`). `exists_drum` glues maps on the three parts, with a parameter `P`.
-/

open Set Metric Topology

local notation "I" => unitInterval

namespace RelativeAC.Top

variable {n : ℕ}

/-- The point `(t, 1)` of the upper face. -/
def upperFace (t : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc t 1

/-- The point `(t, 2s - 1)`. -/
def sidePt (t : Fin n → ℝ) (s : I) : Fin (n + 1) → ℝ := Fin.snoc t (2 * s.1 - 1)

theorem snoc_ini (x : Fin (n + 1) → ℝ) : Fin.snoc (ini x) (x (Fin.last n)) = x := Fin.snoc_init_self x

theorem ini_snoc (t : Fin n → ℝ) (c : ℝ) : ini (Fin.snoc t c : Fin (n + 1) → ℝ) = t := by
  ext i; simp [ini]

/-- The height, in `I`. -/
noncomputable def height (x : Fin (n + 1) → ℝ) : I := Set.projIcc 0 1 zero_le_one ((x (Fin.last n) + 1) / 2)

theorem continuous_height : Continuous (height (n := n)) := continuous_projIcc.comp (by fun_prop)

theorem height_snoc (t : Fin n → ℝ) (s : I) : height (sidePt t s) = s := by
  have : (sidePt t s (Fin.last n) + 1) / 2 = s.1 := by simp [sidePt]
  rw [height, this, projIcc_val]

theorem sidePt_height {x : Fin (n + 1) → ℝ} (h : |x (Fin.last n)| ≤ 1) : sidePt (ini x) (height x) = x := by
  have h' := abs_le.1 h
  have : ((height x : I) : ℝ) = (x (Fin.last n) + 1) / 2 := by
    rw [height, projIcc_of_mem zero_le_one (⟨by linarith, by linarith⟩ : (x (Fin.last n) + 1) / 2 ∈ Icc (0 : ℝ) 1)]
  rw [sidePt, this]
  convert snoc_ini x using 2
  ring

/-- The three parts of the boundary. -/
theorem sphere_cases (x : sphere (0 : Fin (n + 1) → ℝ) 1) :
    (∃ t : Cube n, x.1 = lowerFace t) ∨ (∃ t : Cube n, x.1 = upperFace t) ∨
      ∃ (s : I) (t : sphere (0 : Fin n → ℝ) 1), x.1 = sidePt t s := by
  have hx : max ‖ini x.1‖ |x.1 (Fin.last n)| = 1 := by
    rw [← norm_eq_max]; exact mem_sphere_zero_iff_norm.1 x.2
  have h₁ : ‖ini x.1‖ ≤ 1 := (le_max_left _ _).trans hx.le
  have h₂ : |x.1 (Fin.last n)| ≤ 1 := (le_max_right _ _).trans hx.le
  rcases max_choice ‖ini x.1‖ |x.1 (Fin.last n)| with h | h
  · rw [hx] at h
    exact Or.inr (Or.inr ⟨height x.1, ⟨ini x.1, mem_sphere_zero_iff_norm.2 h.symm⟩, (sidePt_height h₂).symm⟩)
  · rw [hx] at h
    rcases (abs_eq zero_le_one).1 h.symm with h | h
    · refine Or.inr (Or.inl ⟨⟨ini x.1, mem_closedBall_zero_iff.2 h₁⟩, ?_⟩)
      have := snoc_ini x.1
      rw [h] at this
      exact this.symm
    · exact Or.inl ⟨⟨ini x.1, mem_closedBall_zero_iff.2 h₁⟩, eq_lowerFace h⟩

theorem face_mem_sphere (t : Cube n) {c : ℝ} (hc : |c| = 1) :
    (Fin.snoc t.1 c : Fin (n + 1) → ℝ) ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_max, ini_snoc, Fin.snoc_last, hc]
  exact max_eq_right (mem_closedBall_zero_iff.1 t.2)

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- **Drums.** -/
theorem exists_drum (lo hi : C(Cube n, X)) (h : C((P × I) × sphere (0 : Fin n → ℝ) 1, X))
    (h0 : ∀ p (t : sphere (0 : Fin n → ℝ) 1), h ((p, 0), t) = lo ⟨t, sphere_subset_closedBall t.2⟩)
    (h1 : ∀ p (t : sphere (0 : Fin n → ℝ) 1), h ((p, 1), t) = hi ⟨t, sphere_subset_closedBall t.2⟩) :
    ∃ D : C(P × sphere (0 : Fin (n + 1) → ℝ) 1, X),
      (∀ p x (t : Cube n), x.1 = lowerFace t → D (p, x) = lo t) ∧
      (∀ p x (t : Cube n), x.1 = upperFace t → D (p, x) = hi t) ∧
      ∀ p x s (t : sphere (0 : Fin n → ℝ) 1), x.1 = sidePt t s → D (p, x) = h ((p, s), t) := by
  classical
  have hb (x : sphere (0 : Fin (n + 1) → ℝ) 1) : ini x.1 ∈ Cube n :=
    mem_closedBall_zero_iff.2 ((le_max_left _ _).trans
      ((norm_eq_max x.1).symm.trans (mem_sphere_zero_iff_norm.1 x.2)).le)
  have cini : Continuous fun x : sphere (0 : Fin (n + 1) → ℝ) 1 => ini x.1 :=
    continuous_pi fun i => (continuous_apply _).comp continuous_subtypeVal
  let D : P × sphere (0 : Fin (n + 1) → ℝ) 1 → X := fun q =>
    if hq : ini q.2.1 ∈ sphere (0 : Fin n → ℝ) 1 then h ((q.1, height q.2.1), ⟨ini q.2.1, hq⟩)
    else if q.2.1 (Fin.last n) = -1 then lo ⟨ini q.2.1, hb _⟩ else hi ⟨ini q.2.1, hb _⟩
  have D₁ (p x) (t : Cube n) (hx : x.1 = lowerFace t) : D (p, x) = lo t := by
    have e₁ : ini x.1 = t := by rw [hx, ini_lowerFace]
    have e₂ : x.1 (Fin.last n) = -1 := by rw [hx, last_lowerFace]
    have e₃ : height x.1 = 0 := Set.projIcc_of_le_left _ (by rw [e₂]; norm_num)
    by_cases hq : ini x.1 ∈ sphere (0 : Fin n → ℝ) 1
    · refine (dite_eq_left hq).trans ?_
      change h ((p, height x.1), _) = _
      rw [e₃, h0]
      exact congrArg lo (Subtype.ext e₁)
    · refine (dite_eq_right hq).trans ((ite_eq_left e₂).trans (congrArg lo (Subtype.ext e₁)))
  have D₂ (p x) (t : Cube n) (hx : x.1 = upperFace t) : D (p, x) = hi t := by
    have e₁ : ini x.1 = t := by rw [hx, upperFace, ini_snoc]
    have e₂ : x.1 (Fin.last n) = 1 := by rw [hx, upperFace, Fin.snoc_last]
    have e₃ : height x.1 = 1 := Set.projIcc_of_right_le _ (by rw [e₂]; norm_num)
    by_cases hq : ini x.1 ∈ sphere (0 : Fin n → ℝ) 1
    · refine (dite_eq_left hq).trans ?_
      change h ((p, height x.1), _) = _
      rw [e₃, h1]
      exact congrArg hi (Subtype.ext e₁)
    · refine (dite_eq_right hq).trans ((ite_eq_right (by rw [e₂]; norm_num)).trans (congrArg hi (Subtype.ext e₁)))
  have D₃ (p x s) (t : sphere (0 : Fin n → ℝ) 1) (hx : x.1 = sidePt t s) : D (p, x) = h ((p, s), t) := by
    have e₁ : ini x.1 = t := by rw [hx, sidePt, ini_snoc]
    have hq : ini x.1 ∈ sphere (0 : Fin n → ℝ) 1 := e₁ ▸ t.2
    refine (dite_eq_left hq).trans ?_
    have e₃ : height x.1 = s := by rw [hx, height_snoc]
    change h ((p, height x.1), _) = _
    rw [e₃]
    exact congrArg (fun t => h ((p, s), t)) (Subtype.ext e₁)
  have cl : Continuous fun q : P × sphere (0 : Fin (n + 1) → ℝ) 1 => q.2.1 (Fin.last n) :=
    (continuous_apply _).comp (continuous_subtypeVal.comp continuous_snd)
  have ci : Continuous fun q : P × sphere (0 : Fin (n + 1) → ℝ) 1 => ini q.2.1 := cini.comp continuous_snd
  let A : Set (P × sphere (0 : Fin (n + 1) → ℝ) 1) := {q | q.2.1 (Fin.last n) = -1}
  let B : Set (P × sphere (0 : Fin (n + 1) → ℝ) 1) := {q | q.2.1 (Fin.last n) = 1}
  let S : Set (P × sphere (0 : Fin (n + 1) → ℝ) 1) := {q | ini q.2.1 ∈ sphere (0 : Fin n → ℝ) 1}
  have hA : IsClosed A := isClosed_eq cl continuous_const
  have hB : IsClosed B := isClosed_eq cl continuous_const
  have hS : IsClosed S := isClosed_sphere.preimage ci
  have cA : ContinuousOn D A := by
    refine (lo.continuous.comp (ci.subtype_mk fun q => hb q.2)).continuousOn.congr fun q hq => ?_
    exact D₁ q.1 q.2 ⟨ini q.2.1, hb _⟩ (eq_lowerFace hq)
  have cB : ContinuousOn D B := by
    refine (hi.continuous.comp (ci.subtype_mk fun q => hb q.2)).continuousOn.congr fun q hq => ?_
    refine D₂ q.1 q.2 ⟨ini q.2.1, hb _⟩ ?_
    have := snoc_ini q.2.1
    rw [show q.2.1 (Fin.last n) = 1 from hq] at this
    exact this.symm
  have cS : ContinuousOn D S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have c₁ : Continuous fun q : S => h ((q.1.1, height q.1.2.1), ⟨ini q.1.2.1, q.2⟩) :=
      h.continuous.comp (((continuous_fst.comp continuous_subtypeVal).prodMk
        (continuous_height.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))).prodMk
          ((ci.comp continuous_subtypeVal).subtype_mk _))
    refine c₁.congr fun q => ?_
    have hq : ini q.1.2.1 ∈ sphere (0 : Fin n → ℝ) 1 := q.2
    have e : D q.1 = h ((q.1.1, height q.1.2.1), ⟨ini q.1.2.1, hq⟩) := dite_eq_left hq
    exact e.symm
  have hu : A ∪ B ∪ S = univ := by
    refine eq_univ_of_forall fun q => ?_
    rcases sphere_cases q.2 with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨s, t, ht⟩
    · exact Or.inl (Or.inl (by change q.2.1 _ = _; rw [ht, last_lowerFace]))
    · exact Or.inl (Or.inr (by change q.2.1 _ = _; rw [ht, upperFace, Fin.snoc_last]))
    · refine Or.inr (show ini q.2.1 ∈ sphere (0 : Fin n → ℝ) 1 from ?_)
      rw [ht, sidePt, ini_snoc]
      exact t.2
  have cD : Continuous D := by
    rw [← continuousOn_univ, ← hu]
    exact (cA.union_of_isClosed cB hA hB).union_of_isClosed cS (hA.union hB) hS
  exact ⟨⟨D, cD⟩, D₁, D₂, D₃⟩

/-- The reflection of the last coordinate. -/
def reflect : Cube (n + 1) ≃ₜ Cube (n + 1) :=
  let r : C(Cube (n + 1), Cube (n + 1)) :=
    ⟨fun x => ⟨Fin.snoc (ini x.1) (-x.1 (Fin.last n)), by
      rw [mem_closedBall_zero_iff, norm_eq_max, ini_snoc, Fin.snoc_last, abs_neg, ← norm_eq_max]
      exact mem_closedBall_zero_iff.1 x.2⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        exact ((continuous_apply (Fin.last n)).comp continuous_subtypeVal).neg
      · simp only [Fin.snoc_castSucc]
        exact (continuous_apply i.castSucc).comp continuous_subtypeVal⟩
  have hr : ∀ x, r (r x) = x := fun x => Subtype.ext (by
    change Fin.snoc (ini (Fin.snoc _ _)) (-(Fin.snoc _ _ : Fin (n + 1) → ℝ) (Fin.last n)) = x.1
    rw [ini_snoc, Fin.snoc_last, neg_neg, snoc_ini])
  { toFun := r, invFun := r, left_inv := hr, right_inv := hr }

theorem reflect_apply (x : Cube (n + 1)) : (reflect x).1 = Fin.snoc (ini x.1) (-x.1 (Fin.last n)) := rfl

theorem reflect_reflect (x : Cube (n + 1)) : reflect (reflect x) = x := reflect.symm_apply_apply x

theorem reflect_lowerFace {x : Cube (n + 1)} {t : Fin n → ℝ} (h : x.1 = lowerFace t) :
    (reflect x).1 = upperFace t := by
  rw [reflect_apply, h, ini_lowerFace, last_lowerFace, neg_neg]; rfl

theorem reflect_upperFace {x : Cube (n + 1)} {t : Fin n → ℝ} (h : (reflect x).1 = upperFace t) :
    x.1 = lowerFace t := by
  rw [← reflect_reflect x, reflect_apply, h, upperFace, ini_snoc, Fin.snoc_last]; rfl

end RelativeAC.Top
