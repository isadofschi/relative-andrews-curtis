/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import Mathlib.Topology.Homotopy.Path
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import TauCeti.Topology.PathSpace.Moore.Comparison.FundamentalGroup

/-!
# Two null-homotopies of a commutator

A commutative square `M → M₁, M₂ → N` of topological monoids with
`M₁`, `M₂` path connected is given. `Good a b`: there are paths from `a` to `b` in `M₁` and in `M₂` whose images in `N`
are homotopic. This is a congruence on `M` with commutative quotient (`good_mul_comm`). For monoids of Moore loops this
gives `exists_homotopies`: two loops with the same class in `π₁(K)^ab` are homotopic in `X₁` and in `X₂`, by
homotopies which are homotopic in `Y`.
-/

open Set Topology TauCeti

local notation "I" => unitInterval

namespace RelativeAC.Top

/-! ### Topological monoids -/

section Monoids

variable {M M₁ M₂ N : Type*} [Monoid M] [Monoid M₁] [Monoid M₂] [Monoid N]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]


/-- A commutative square of continuous homomorphisms. -/
structure Square (M M₁ M₂ N : Type*) [Monoid M] [Monoid M₁] [Monoid M₂] [Monoid N]
    [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N] where
  j₁ : M →ₜ* M₁
  j₂ : M →ₜ* M₂
  k₁ : M₁ →ₜ* N
  k₂ : M₂ →ₜ* N
  comm : ∀ a, k₁ (j₁ a) = k₂ (j₂ a)

variable (S : Square M M₁ M₂ N)

/-- There are paths from `a` to `b` in `M₁` and in `M₂` with homotopic images in `N`. -/
def Good (a b : M) : Prop :=
  ∃ (β₁ : Path (S.j₁ a) (S.j₁ b)) (β₂ : Path (S.j₂ a) (S.j₂ b))
    (γ₁ γ₂ : Path (S.k₁ (S.j₁ a)) (S.k₁ (S.j₁ b))),
    (∀ t, γ₁ t = S.k₁ (β₁ t)) ∧ (∀ t, γ₂ t = S.k₂ (β₂ t)) ∧ γ₁.Homotopic γ₂

variable {S}

theorem good_of_joined {a b : M} (h : Joined a b) : Good S a b := by
  obtain ⟨p⟩ := h
  exact ⟨p.map S.j₁.continuous_toFun, p.map S.j₂.continuous_toFun,
    (p.map S.j₁.continuous_toFun).map S.k₁.continuous_toFun,
    (p.map S.j₁.continuous_toFun).map S.k₁.continuous_toFun, fun _ => rfl, fun t => S.comm (p t), .refl _⟩

theorem Good.symm {a b : M} (h : Good S a b) : Good S b a := by
  obtain ⟨β₁, β₂, γ₁, γ₂, h₁, h₂, ⟨H⟩⟩ := h
  exact ⟨β₁.symm, β₂.symm, γ₁.symm, γ₂.symm, fun t => h₁ _, fun t => h₂ _, ⟨H.symm₂⟩⟩

theorem Good.trans {a b c : M} (h : Good S a b) (h' : Good S b c) : Good S a c := by
  obtain ⟨β₁, β₂, γ₁, γ₂, h₁, h₂, H⟩ := h
  obtain ⟨β₁', β₂', γ₁', γ₂', h₁', h₂', H'⟩ := h'
  refine ⟨β₁.trans β₁', β₂.trans β₂', γ₁.trans γ₁', γ₂.trans γ₂', fun t => ?_, fun t => ?_, H.hcomp H'⟩
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact h₁ _
    · exact h₁' _
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact h₂ _
    · exact h₂' _

theorem Good.mul [ContinuousMul M₁] [ContinuousMul M₂] [ContinuousMul N] {a b a' b' : M} (h : Good S a b) (h' : Good S a' b') : Good S (a * a') (b * b') := by
  obtain ⟨β₁, β₂, γ₁, γ₂, h₁, h₂, ⟨H⟩⟩ := h
  obtain ⟨β₁', β₂', γ₁', γ₂', h₁', h₂', ⟨H'⟩⟩ := h'
  refine ⟨(β₁.mul β₁').cast (map_mul _ _ _) (map_mul _ _ _), (β₂.mul β₂').cast (map_mul _ _ _) (map_mul _ _ _),
    (γ₁.mul γ₁').cast (by simp) (by simp), (γ₂.mul γ₂').cast (by simp) (by simp), fun t => ?_, fun t => ?_,
    ⟨⟨⟨⟨fun p => H p * H' p, H.continuous.mul H'.continuous⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩⟩
  · simp [h₁, h₁']
  · simp [h₂, h₂']
  · simp
  · simp
  · rintro t x (rfl | rfl) <;> simp

/-- The tent function `min (2t) (2-2t)`. -/
noncomputable def tent (t : I) : I := Set.projIcc 0 1 zero_le_one (min (2 * t.1) (2 - 2 * t.1))

theorem continuous_tent : Continuous tent :=
  continuous_projIcc.comp (by fun_prop)

theorem tent_half {t : I} (h : t.1 = 1 / 2) : tent t = 1 := by
  rw [tent, h]; norm_num

theorem tent_zero : tent 0 = 0 := by simp [tent]

theorem tent_one : tent 1 = 0 := by simp [tent]

theorem continuous_mulI {T : Type*} [TopologicalSpace T] {f g : T → I} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x * g x :=
  continuous_induced_rng.2 ((continuous_subtypeVal.comp hf).mul (continuous_subtypeVal.comp hg))

/-- `P(αt)·Q(βt)` up to time `1/2`, and `Q(βt)·P(αt)` afterwards, where `t` runs up and down. -/
noncomputable def swapFun {N : Type*} [Monoid N] (P Q : I → N) (α β : I) (t : I) : N :=
  if t.1 ≤ 1 / 2 then P (α * tent t) * Q (β * tent t) else Q (β * tent t) * P (α * tent t)

theorem continuous_swapFun [ContinuousMul N] {P Q : I → N} (hP : Continuous P) (hQ : Continuous Q) (hP1 : P 1 = 1)
    (hQ1 : Q 1 = 1) {T : Type*} [TopologicalSpace T] {α β τ : T → I} (hα : Continuous α) (hβ : Continuous β)
    (hτ : Continuous τ) (h : ∀ x, α x = 1 ∨ β x = 1) :
    Continuous fun x => swapFun P Q (α x) (β x) (τ x) := by
  have h₁ : Continuous fun x => P (α x * tent (τ x)) := hP.comp (continuous_mulI hα (continuous_tent.comp hτ))
  have h₂ : Continuous fun x => Q (β x * tent (τ x)) := hQ.comp (continuous_mulI hβ (continuous_tent.comp hτ))
  refine Continuous.if_le (h₁.mul h₂) (h₂.mul h₁) (continuous_subtypeVal.comp hτ) continuous_const ?_
  intro x hx
  rw [tent_half hx]
  rcases h x with h | h <;> simp [h, hP1, hQ1]

theorem good_mul_comm [ContinuousMul M₁] [ContinuousMul M₂] [ContinuousMul N]
    [PathConnectedSpace M₁] [PathConnectedSpace M₂] (g w : M) :
    Good S (g * w) (w * g) := by
  let P : Path (S.j₁ g) 1 := (PathConnectedSpace.joined _ _).somePath
  let Q : Path (S.j₂ w) 1 := (PathConnectedSpace.joined _ _).somePath
  have hP : Continuous fun t => S.k₁ (P t) := S.k₁.continuous_toFun.comp P.continuous
  have hQ : Continuous fun t => S.k₂ (Q t) := S.k₂.continuous_toFun.comp Q.continuous
  have hP1 : S.k₁ (P 1) = 1 := by simp
  have hQ1 : S.k₂ (Q 1) = 1 := by simp
  let F : I → I → I → N := swapFun (fun t => S.k₁ (P t)) (fun t => S.k₂ (Q t))
  have key {T : Type} [TopologicalSpace T] {α β τ : T → I} (hα : Continuous α) (hβ : Continuous β)
      (hτ : Continuous τ) (h : ∀ x, α x = 1 ∨ β x = 1) :
      Continuous fun x => swapFun (fun t => S.k₁ (P t)) (fun t => S.k₂ (Q t)) (α x) (β x) (τ x) :=
    continuous_swapFun hP hQ hP1 hQ1 hα hβ hτ h
  have h0 (α β : I) : swapFun (fun t => S.k₁ (P t)) (fun t => S.k₂ (Q t)) α β 0 =
      S.k₁ (S.j₁ (g * w)) := by
    simp [swapFun, tent_zero, S.comm]
  have h1 (α β : I) : swapFun (fun t => S.k₁ (P t)) (fun t => S.k₂ (Q t)) α β 1 =
      S.k₁ (S.j₁ (w * g)) := by
    have : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp [swapFun, tent_one, S.comm]
    norm_num
  -- the path in `M₁`
  let β₁ : Path (S.j₁ (g * w)) (S.j₁ (w * g)) :=
    { toFun := fun t => if t.1 ≤ 1 / 2 then P (tent t) * S.j₁ w else S.j₁ w * P (tent t)
      continuous_toFun := by
        have h : Continuous fun t => P (tent t) := P.continuous.comp continuous_tent
        refine Continuous.if_le (h.mul continuous_const) (continuous_const.mul h) continuous_subtypeVal
          continuous_const ?_
        intro x hx
        simp [tent_half hx]
      source' := by simp [tent_zero]
      target' := by
        simp [tent_one]
        norm_num }
  let β₂ : Path (S.j₂ (g * w)) (S.j₂ (w * g)) :=
    { toFun := fun t => if t.1 ≤ 1 / 2 then S.j₂ g * Q (tent t) else Q (tent t) * S.j₂ g
      continuous_toFun := by
        have h : Continuous fun t => Q (tent t) := Q.continuous.comp continuous_tent
        refine Continuous.if_le (continuous_const.mul h) (h.mul continuous_const) continuous_subtypeVal
          continuous_const ?_
        intro x hx
        simp [tent_half hx]
      source' := by simp [tent_zero]
      target' := by
        simp [tent_one]
        norm_num }
  -- the coefficients `α`, `β` along the homotopy
  let α : I → I := fun s => Set.projIcc 0 1 zero_le_one (2 - 2 * s.1)
  let β : I → I := fun s => Set.projIcc 0 1 zero_le_one (2 * s.1)
  have hα : Continuous α := continuous_projIcc.comp (by fun_prop)
  have hβ : Continuous β := continuous_projIcc.comp (by fun_prop)
  have hαβ (s : I) : α s = 1 ∨ β s = 1 := by
    rcases le_total s.1 (1 / 2) with h | h
    · exact Or.inl (Set.projIcc_of_right_le _ (by linarith))
    · exact Or.inr (Set.projIcc_of_right_le _ (by linarith))
  have hα0 : α 0 = 1 := Set.projIcc_of_right_le _ (by simp)
  have hα1 : α 1 = 0 := Set.projIcc_of_le_left _ (by simp)
  have hβ0 : β 0 = 0 := Set.projIcc_of_le_left _ (by simp)
  have hβ1 : β 1 = 1 := Set.projIcc_of_right_le _ (by simp)
  refine ⟨β₁, β₂,
    { toFun := swapFun (fun t => S.k₁ (P t)) (fun t => S.k₂ (Q t)) 1 0
      continuous_toFun := key continuous_const continuous_const continuous_id fun _ => Or.inl rfl
      source' := h0 _ _
      target' := h1 _ _ },
    { toFun := swapFun (fun t => S.k₁ (P t)) (fun t => S.k₂ (Q t)) 0 1
      continuous_toFun := key continuous_const continuous_const continuous_id fun _ => Or.inr rfl
      source' := h0 _ _
      target' := h1 _ _ }, fun t => ?_, fun t => ?_, ⟨⟨⟨⟨fun p => swapFun (fun t => S.k₁ (P t))
        (fun t => S.k₂ (Q t)) (α p.1) (β p.1) p.2,
        key (hα.comp continuous_fst) (hβ.comp continuous_fst) continuous_snd fun _ => hαβ _⟩,
        fun t => ?_, fun t => ?_⟩, ?_⟩⟩⟩
  · change F 1 0 t = S.k₁ (if t.1 ≤ 1 / 2 then P (tent t) * S.j₁ w else S.j₁ w * P (tent t))
    rw [apply_ite S.k₁]
    simp [F, swapFun, S.comm]
  · change F 0 1 t = S.k₂ (if t.1 ≤ 1 / 2 then S.j₂ g * Q (tent t) else Q (tent t) * S.j₂ g)
    rw [apply_ite S.k₂]
    simp [F, swapFun, S.comm]
  · change F (α 0) (β 0) t = F 1 0 t
    rw [hα0, hβ0]
  · change F (α 1) (β 1) t = F 0 1 t
    rw [hα1, hβ1]
  · rintro s x (rfl | rfl)
    · exact (h0 _ _).trans (h0 _ _).symm
    · exact (h1 _ _).trans (h1 _ _).symm

variable (S) in
/-- `Good` as a congruence. -/
def goodCon [ContinuousMul M₁] [ContinuousMul M₂] [ContinuousMul N] : Con M where
  r := Good S
  iseqv := ⟨fun a => good_of_joined (.refl a), Good.symm, Good.trans⟩
  mul' := Good.mul

/-- If `π : M → G` is a surjection onto a group whose fibres are the path components, elements with the same
image in the abelianization of `G` are good. -/
theorem good_of_abelianization [ContinuousMul M₁] [ContinuousMul M₂] [ContinuousMul N]
    [PathConnectedSpace M₁] [PathConnectedSpace M₂] {G : Type*} [Group G]
    (π : M →* G) (hπ : Function.Surjective π) (hj : ∀ a b, π a = π b → Joined a b) {a b : M}
    (h : Group.Abelianization.of (π a) = Group.Abelianization.of (π b)) : Good S a b := by
  let Q := (goodCon S).Quotient
  let _ : CommMonoid Q :=
    { (inferInstance : Monoid Q) with
      mul_comm := fun x y => Con.induction_on₂ x y fun g w => (Con.eq _).2 (good_mul_comm g w) }
  let q : M →* Q := (goodCon S).mk'
  have hq (a b : M) (h : π a = π b) : q a = q b := (Con.eq _).2 (good_of_joined (hj a b h))
  let f : G →* Q :=
    { toFun := fun x => q (hπ x).choose
      map_one' := (hq _ 1 (by rw [(hπ 1).choose_spec, map_one])).trans (map_one q)
      map_mul' := fun x y => (hq _ ((hπ x).choose * (hπ y).choose) (by
        rw [(hπ _).choose_spec, map_mul, (hπ x).choose_spec, (hπ y).choose_spec])).trans (map_mul q _ _) }
  have hf (a : M) : f (π a) = q a := hq _ _ (hπ _).choose_spec
  have h' := congrArg (fun z => ((Group.Abelianization.lift f.toHomUnits z : Qˣ) : Q)) h
  simp only [Group.Abelianization.lift_apply_of, MonoidHom.coe_toHomUnits, hf] at h'
  exact (Con.eq _).1 h'

end Monoids

end RelativeAC.Top
