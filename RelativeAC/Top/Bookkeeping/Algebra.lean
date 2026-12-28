/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Moves
import RelativeAC.TheoremB
import Mathlib.GroupTheory.Perm.Sign

/-!
# Theorem A, part (i): algebra of tuples

* `ACEquivalent` is compatible with homomorphisms, change of index type, additional entries, permutations,
  conjugation and inversion of single entries, multiplication by the normal closure of the other entries.
* `AlgGood P j T`, for a tuple `P` in any group `G`: a tuple `T` in a group `Γ` under `G` is, after stabilization,
  equivalent to the image of `(P, t₁, …, t_k)` under an isomorphism `G ∗ F_k ≅ Γ ∗ F_s` over `G`. Invariance under
  equivalence, isomorphisms over `G`, and a new free generator which is also a new entry (`algGood_withGen`).
* `AlgGood.exists_equiv`: for `Γ = G` and tuples of the same finite length the isomorphism is an automorphism of
  `G ∗ F_k` over `G`.
* `not_algGood_P₂`: `P₂` is not good for `P₁`, by Theorem B.
-/

namespace RelativeAC.Top

open Function

section Moves

variable {ι κ H K : Type*} [DecidableEq ι] [DecidableEq κ] [Group H] [Group K]

theorem ac_refl (w : ι → H) : ACEquivalent w w := Relation.EqvGen.refl _
theorem ac_symm {w w' : ι → H} (h : ACEquivalent w w') : ACEquivalent w' w := Relation.EqvGen.symm _ _ h
theorem ac_trans {w w' w'' : ι → H} (h : ACEquivalent w w') (h' : ACEquivalent w' w'') :
    ACEquivalent w w'' := Relation.EqvGen.trans _ _ _ h h'
theorem ac_of_move {w w' : ι → H} (h : ACMove w w') : ACEquivalent w w' := Relation.EqvGen.rel _ _ h

theorem ac_of_eq {w w' : ι → H} (h : w = w') : ACEquivalent w w' := h ▸ ac_refl w

/-- A function of tuples which carries moves to equivalences carries equivalences to equivalences. -/
theorem ac_lift (F : (ι → H) → (κ → K)) (hF : ∀ w w', ACMove w w' → ACEquivalent (F w) (F w'))
    {w w' : ι → H} (h : ACEquivalent w w') : ACEquivalent (F w) (F w') := by
  unfold ACEquivalent at h
  induction h with
  | rel x y hxy => exact hF x y hxy
  | refl x => exact ac_refl _
  | symm x y _ ih => exact ac_symm ih
  | trans x y z _ _ ih1 ih2 => exact ac_trans ih1 ih2

theorem ac_map (f : H →* K) {w w' : ι → H} (h : ACEquivalent w w') :
    ACEquivalent (fun i => f (w i)) (fun i => f (w' i)) := by
  refine ac_lift (fun w i => f (w i)) (fun w w' h => ?_) h
  refine ACMove.cases' (Q := fun w w' => ACEquivalent (fun i => f (w i)) (fun i => f (w' i))) ?_ ?_ ?_ h
  · intro w i
    refine ac_trans (ac_of_move (ACMove.inv _ i)) (ac_of_eq ?_)
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  · intro w i j hij
    refine ac_trans (ac_of_move (ACMove.mul _ i j hij)) (ac_of_eq ?_)
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  · intro w i g
    refine ac_trans (ac_of_move (ACMove.conj _ i (f g))) (ac_of_eq ?_)
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]

theorem ac_inv (w : ι → H) (i : ι) (x : H) (hx : x = (w i)⁻¹) : ACEquivalent w (update w i x) :=
  hx ▸ ac_of_move (ACMove.inv w i)
theorem ac_conj (w : ι → H) (i : ι) (g x : H) (hx : x = g * w i * g⁻¹) : ACEquivalent w (update w i x) :=
  hx ▸ ac_of_move (ACMove.conj w i g)
theorem ac_mul (w : ι → H) {i j : ι} (hij : j ≠ i) (x : H) (hx : x = w i * w j) :
    ACEquivalent w (update w i x) := hx ▸ ac_of_move (ACMove.mul w i j hij)

/-- Change of the index type. -/
theorem ac_reindex (τ : κ ≃ ι) {w w' : ι → H} (h : ACEquivalent w w') :
    ACEquivalent (fun i => w (τ i)) (fun i => w' (τ i)) := by
  have key : ∀ (w : ι → H) i x, (fun l => update w i x (τ l)) = update (fun l => w (τ l)) (τ.symm i) x := by
    intro w i x
    funext l
    by_cases hl : τ l = i
    · subst hl; simp
    · have : l ≠ τ.symm i := fun h => hl (by simp [h])
      simp [hl, this]
  refine ac_lift (fun w i => w (τ i)) (fun w w' h => ?_) h
  refine ACMove.cases' (Q := fun w w' => ACEquivalent (fun i => w (τ i)) (fun i => w' (τ i))) ?_ ?_ ?_ h
  · intro w i
    rw [key]
    exact ac_inv _ _ _ (by simp only [Equiv.apply_symm_apply])
  · intro w i j hij
    rw [key]
    exact ac_mul _ (j := τ.symm j) (fun h => hij (τ.symm.injective h)) _
      (by simp only [Equiv.apply_symm_apply])
  · intro w i g
    rw [key]
    exact ac_conj _ _ g _ (by simp only [Equiv.apply_symm_apply])

/-- Additional entries. -/
theorem ac_sum (v : κ → H) {w w' : ι → H} (h : ACEquivalent w w') :
    ACEquivalent (Sum.elim w v) (Sum.elim w' v) := by
  have key : ∀ (w : ι → H) i x, Sum.elim (update w i x) v = update (Sum.elim w v) (Sum.inl i) x := by
    intro w i x
    funext l
    rcases l with l | l
    · by_cases hl : l = i
      · subst hl; simp
      · simp [hl]
    · simp
  refine ac_lift (fun w => Sum.elim w v) (fun w w' h => ?_) h
  refine ACMove.cases' (Q := fun w w' => ACEquivalent (Sum.elim w v) (Sum.elim w' v)) ?_ ?_ ?_ h
  · intro w i
    rw [key]
    exact ac_inv _ _ _ rfl
  · intro w i j hij
    rw [key]
    exact ac_mul _ (j := Sum.inl j) (fun h => hij (Sum.inl_injective h)) _ rfl
  · intro w i g
    rw [key]
    exact ac_conj _ _ g _ rfl

theorem ac_mul_inv (w : ι → H) {i j : ι} (hij : j ≠ i) (x : H) (hx : x = w i * (w j)⁻¹) :
    ACEquivalent w (update w i x) := by
  refine ac_symm (ac_trans (ac_mul (update w i x) hij (w i) ?_) (ac_of_eq ?_))
  · simp [hij, hx]
  · simp

/-- Multiplication of an entry by an element of the normal closure of the others. -/
theorem ac_mul_mem (w : ι → H) (i : ι) {x : H} (hx : x ∈ Subgroup.normalClosure (w '' {i}ᶜ)) :
    ACEquivalent w (update w i (w i * x)) := by
  have hmul : ∀ (w : ι → H) (j : ι), j ≠ i → ∀ g : H,
      ACEquivalent w (update w i (w i * (g * w j * g⁻¹))) := by
    intro w j hj g
    have h1 := ac_conj w j g _ rfl
    have h2 := ac_mul (update w j (g * w j * g⁻¹)) hj _ rfl
    have h3 := ac_conj (update (update w j (g * w j * g⁻¹)) i
      (update w j (g * w j * g⁻¹) i * update w j (g * w j * g⁻¹) j)) j g⁻¹ (w j) (by
        simp [hj, mul_assoc])
    refine ac_trans h1 (ac_trans h2 (ac_trans h3 (ac_of_eq ?_)))
    funext l
    by_cases hl : l = j
    · subst hl; simp [hj]
    · by_cases hi : l = i
      · subst hi; simp [hl]
      · simp [hl, hi]
  suffices H : ∀ v : ι → H, (∀ j, j ≠ i → v j = w j) → ACEquivalent v (update v i (v i * x)) from
    H w fun _ _ => rfl
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    intro v hv
    obtain ⟨a, ⟨j, hj, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨g, rfl⟩ := isConj_iff.1 hc
    rw [← hv j hj]
    exact hmul v j hj g
  | one => intro v _; simpa using ac_refl v
  | mul y z _ _ ihy ihz =>
    intro v hv
    have h2 := ihz (update v i (v i * y)) fun j hj => by simp [hj, hv j hj]
    exact ac_trans (ihy v hv) (ac_trans h2 (ac_of_eq (by simp [mul_assoc])))
  | inv y _ ih =>
    intro v hv
    have h := ih (update v i (v i * y⁻¹)) fun j hj => by simp [hj, hv j hj]
    refine ac_symm (ac_trans h (ac_of_eq (by simp)))

/-- Two tuples whose entries are pairwise conjugate up to inversion are equivalent. -/
theorem ac_of_conj [Finite ι] {w w' : ι → H} (h : ∀ i, IsConj (w i) (w' i) ∨ IsConj (w i)⁻¹ (w' i)) :
    ACEquivalent w w' := by
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ACEquivalent w (fun i => if i ∈ s then w' i else w i) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using ac_refl w
  | insert a s ha ih =>
    refine ac_trans ih ?_
    set v : ι → H := fun i => if i ∈ s then w' i else w i with hv
    have hva : v a = w a := by simp [hv, ha]
    have e : (fun i => if i ∈ insert a s then w' i else w i) = update v a (w' a) := by
      funext l
      by_cases hl : l = a
      · subst hl; simp
      · simp [hv, hl]
    rw [e]
    rcases h a with h | h
    · obtain ⟨g, hg⟩ := isConj_iff.1 h
      exact ac_conj v a g _ (by rw [hva, hg])
    · obtain ⟨g, hg⟩ := isConj_iff.1 h
      refine ac_trans (ac_inv v a _ rfl) (ac_trans (ac_conj _ a g (w' a) ?_) (ac_of_eq (by simp)))
      rw [update_self, hva, hg]

theorem ac_swap (w : ι → H) {i j : ι} (hij : i ≠ j) : ACEquivalent w (fun l => w (Equiv.swap i j l)) := by
  have hji := hij.symm
  -- `(a, b) → (ab, b) → (ab, b⁻¹) → (ab, a) → (ba, a) → (b, a)`
  have h1 := ac_mul w hji (w i * w j) rfl
  set w1 := update w i (w i * w j) with hw1
  have h2 := ac_inv w1 j (w j)⁻¹ (by simp [hw1, hji])
  set w2 := update w1 j (w j)⁻¹ with hw2
  have h3 := ac_mul w2 (i := j) (j := i) hij ((w j)⁻¹ * (w i * w j)) (by simp [hw2, hw1, hij])
  set w3 := update w2 j ((w j)⁻¹ * (w i * w j)) with hw3
  have h4 := ac_conj w3 j (w j) (w i) (by simp [hw3])
  set w4 := update w3 j (w i) with hw4
  have h5 := ac_conj w4 i (w i)⁻¹ (w j * w i) (by simp [hw4, hw3, hw2, hw1, hij])
  set w5 := update w4 i (w j * w i) with hw5
  have h6 := ac_mul_inv w5 hji (w j) (by simp [hw5, hw4, hji])
  refine ac_trans h1 (ac_trans h2 (ac_trans h3 (ac_trans h4 (ac_trans h5 (ac_trans h6 (ac_of_eq ?_))))))
  funext l
  by_cases hi : l = i
  · subst hi; simp
  · by_cases hj : l = j
    · subst hj; simp [hw5, hw4, hi]
    · simp [hw5, hw4, hw3, hw2, hw1, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- A permutation of the entries is a composition of moves. -/
theorem ac_perm [Finite ι] (w : ι → H) (σ : Equiv.Perm ι) : ACEquivalent w (fun l => w (σ l)) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing w with
  | one => exact ac_refl w
  | swap_mul f x y hxy ih => exact ac_trans (ac_swap w hxy) (ih fun l => w (Equiv.swap x y l))

end Moves

/-! ### Good tuples -/

/-- `Γ ∗ F_s`. -/
abbrev ST (Γ : Type) [Group Γ] (s : ℕ) : Type := Monoid.Coprod Γ (FreeGroup (Fin s))

instance (Γ : Type) [Group Γ] (s : ℕ) : Group (ST Γ s) := Monoid.Coprod.instGroup.{0, 0}

/-- The stabilized tuple `(T, t₁, …, t_s)` in `Γ ∗ F_s`. -/
def stabT {Γ ι : Type} [Group Γ] (s : ℕ) (T : ι → Γ) : ι ⊕ Fin s → ST Γ s :=
  Sum.elim (fun i => Monoid.Coprod.inl (T i)) (fun j => Monoid.Coprod.inr (FreeGroup.of j))

/-- There are `k`, `s`, an isomorphism `θ : G ∗ F_k ≅ Γ ∗ F_s` over `G`, and a bijection of the index sets, such that
`θ(P, t₁, …, t_k)` and `(T, t₁, …, t_s)` are equivalent. -/
def AlgGood {G κ Γ ι : Type} [Group G] [DecidableEq κ] [Group Γ] (P : κ → G) (j : G →* Γ) (T : ι → Γ) : Prop :=
  ∃ (k s : ℕ) (θ : ST G k ≃* ST Γ s) (σ : κ ⊕ Fin k ≃ ι ⊕ Fin s),
    (∀ x, θ (Monoid.Coprod.inl x) = Monoid.Coprod.inl (j x)) ∧
      ACEquivalent (fun a => θ (stabT k P a)) (fun a => stabT s T (σ a))

section Good

variable {G κ Γ Γ' ι ι' : Type} [Group G] [DecidableEq κ] [Group Γ] [Group Γ'] {P : κ → G}

theorem AlgGood.congr [DecidableEq ι] {j : G →* Γ} {T T' : ι → Γ} (h : AlgGood P j T) (hT : ACEquivalent T T') :
    AlgGood P j T' := by
  obtain ⟨k, s, θ, σ, hθ, hac⟩ := h
  refine ⟨k, s, θ, σ, hθ, ac_trans hac ?_⟩
  exact ac_reindex σ (ac_sum _ (ac_map (Monoid.Coprod.inl : Γ →* ST Γ s) hT))

theorem AlgGood.iso {j : G →* Γ} {T : ι → Γ} (h : AlgGood P j T) (e : Γ ≃* Γ') (τ : ι ≃ ι') {j' : G →* Γ'}
    {T' : ι' → Γ'} (hj : ∀ x, j' x = e (j x)) (hT : ∀ i, T' (τ i) = e (T i)) : AlgGood P j' T' := by
  obtain ⟨k, s, θ, σ, hθ, hac⟩ := h
  let E : ST Γ s ≃* ST Γ' s := MulEquiv.coprodCongr e (MulEquiv.refl _)
  have hl : ∀ x, E (Monoid.Coprod.inl x) = Monoid.Coprod.inl (e x) := fun x => by simp [E]
  have hr : ∀ x, E (Monoid.Coprod.inr x) = Monoid.Coprod.inr x := fun x => by simp [E]
  refine ⟨k, s, θ.trans E, σ.trans (Equiv.sumCongr τ (Equiv.refl _)), fun x => ?_, ?_⟩
  · rw [MulEquiv.trans_apply, hθ, hl, hj]
  · refine ac_trans (ac_map E.toMonoidHom hac) (ac_of_eq ?_)
    funext a
    rcases h : σ a with i | i
    · simp [stabT, h, hl, hT]
    · simp [stabT, h, hr]

end Good

/-! ### A new free generator -/

section NewGenerator

variable (M : Type) [Group M]

/-- `M ∗ ⟨x⟩`. -/
abbrev Free1 : Type := Monoid.Coprod M (FreeGroup Unit)

instance : Group (Free1 M) := Monoid.Coprod.instGroup.{0, 0}

/-- The generator `x` of `M ∗ ⟨x⟩`. -/
abbrev newGen : Free1 M := Monoid.Coprod.inr (FreeGroup.of ())

/-- `Fin (n + 1) ≃ Fin n ⊕ Unit`, the last element corresponding to `()`. -/
def finSucc (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit where
  toFun := Fin.lastCases (Sum.inr ()) Sum.inl
  invFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  left_inv i := by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  right_inv i := by rcases i with i | i <;> simp

/-- `M ∗ F_{n+1} ≅ (M ∗ F_n) ∗ ⟨x⟩`. -/
def isoSucc (n : ℕ) : ST M (n + 1) ≃* Free1 (ST M n) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (Monoid.Coprod.inl.comp Monoid.Coprod.inl)
      (FreeGroup.lift fun i => Sum.elim (fun i => Monoid.Coprod.inl (Monoid.Coprod.inr (FreeGroup.of i)))
        (fun _ => newGen _) (finSucc n i)))
    (Monoid.Coprod.lift (Monoid.Coprod.lift Monoid.Coprod.inl
        (FreeGroup.lift fun i => Monoid.Coprod.inr (FreeGroup.of i.castSucc)))
      (FreeGroup.lift fun _ => Monoid.Coprod.inr (FreeGroup.of (Fin.last n))))
    (by
      ext x
      · simp
      · refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [finSucc])
    (by
      ext x <;> simp [finSucc])

/-- `(M ∗ ⟨x⟩) ∗ F_n ≅ (M ∗ F_n) ∗ ⟨x⟩`. -/
def isoSwap (n : ℕ) : ST (Free1 M) n ≃* Free1 (ST M n) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (Monoid.Coprod.lift (Monoid.Coprod.inl.comp Monoid.Coprod.inl) Monoid.Coprod.inr)
      (Monoid.Coprod.inl.comp Monoid.Coprod.inr))
    (Monoid.Coprod.lift (Monoid.Coprod.lift (Monoid.Coprod.inl.comp Monoid.Coprod.inl) Monoid.Coprod.inr)
      (Monoid.Coprod.inl.comp Monoid.Coprod.inr))
    (by ext x <;> simp) (by ext x <;> simp)

variable {M} {ι : Type} {G κ : Type} [Group G] [DecidableEq κ] {P : κ → G}

/-- The tuple with the new generator as a new entry. -/
def withGen (T : ι → M) : ι ⊕ Unit → Free1 M := Sum.elim (fun i => Monoid.Coprod.inl (T i)) fun _ => newGen _

def idxSucc (ι : Type) (n : ℕ) : ι ⊕ Fin (n + 1) ≃ (ι ⊕ Fin n) ⊕ Unit :=
  (Equiv.sumCongr (Equiv.refl ι) (finSucc n)).trans (Equiv.sumAssoc _ _ _).symm

def idxSwap (ι : Type) (n : ℕ) : (ι ⊕ Unit) ⊕ Fin n ≃ (ι ⊕ Fin n) ⊕ Unit where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  left_inv i := by rcases i with (i | i) | i <;> rfl
  right_inv i := by rcases i with (i | i) | i <;> rfl

theorem isoSucc_stabT (n : ℕ) (T : ι → M) (a : ι ⊕ Fin (n + 1)) :
    isoSucc M n (stabT (n + 1) T a) = withGen (stabT n T) (idxSucc ι n a) := by
  rcases a with a | a
  · simp [isoSucc, stabT, withGen, idxSucc]
  · refine Fin.lastCases ?_ (fun i => ?_) a <;> simp [isoSucc, stabT, withGen, idxSucc, finSucc]

theorem isoSwap_stabT (n : ℕ) (T : ι → M) (a : (ι ⊕ Unit) ⊕ Fin n) :
    isoSwap M n (stabT n (withGen T) a) = withGen (stabT n T) (idxSwap ι n a) := by
  rcases a with (a | a) | a <;> simp [isoSwap, stabT, withGen, idxSwap]

/-- Adding a free generator to the group and to the tuple does not change whether the tuple is good. -/
theorem algGood_withGen {j : G →* M} {T : ι → M} :
    AlgGood P ((Monoid.Coprod.inl : M →* Free1 M).comp j) (withGen T) ↔ AlgGood P j T := by
  constructor
  · rintro ⟨k, s, θ, σ, hθ, hac⟩
    refine ⟨k, s + 1, (θ.trans (isoSwap M s)).trans (isoSucc M s).symm,
      (σ.trans (idxSwap ι s)).trans (idxSucc ι s).symm, fun x => ?_, ?_⟩
    · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, hθ, MulEquiv.symm_apply_eq]
      simp [isoSwap, isoSucc]
    · refine ac_trans (ac_map ((isoSwap M s).trans (isoSucc M s).symm).toMonoidHom hac) (ac_of_eq ?_)
      funext a
      change (isoSucc M s).symm (isoSwap M s (stabT s (withGen T) (σ a))) = _
      rw [MulEquiv.symm_apply_eq, isoSwap_stabT, isoSucc_stabT]
      simp
  · rintro ⟨k, s, θ, σ, hθ, hac⟩
    refine ⟨k + 1, s, ((isoSucc G k).trans (MulEquiv.coprodCongr θ (MulEquiv.refl _))).trans (isoSwap M s).symm,
      ((idxSucc _ k).trans (Equiv.sumCongr σ (Equiv.refl _))).trans (idxSwap ι s).symm, fun x => ?_, ?_⟩
    · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
      have h := hθ x
      simp [isoSwap, isoSucc, h]
    · have h1 := ac_sum (fun _ : Unit => newGen (ST M s))
        (ac_map (Monoid.Coprod.inl : ST M s →* Free1 (ST M s)) hac)
      have h2 := ac_map (isoSwap M s).symm.toMonoidHom (ac_reindex (idxSucc _ k) h1)
      refine ac_trans (ac_of_eq ?_) (ac_trans h2 (ac_of_eq ?_))
      · funext a
        change (isoSwap M s).symm (MulEquiv.coprodCongr θ (MulEquiv.refl _) (isoSucc G k (stabT (k + 1) P a))) =
          (isoSwap M s).symm _
        rw [isoSucc_stabT]
        rcases idxSucc _ k a with b | b
        · simp [withGen]
        · simp [withGen]
      · funext a
        change (isoSwap M s).symm _ = stabT s (withGen T) ((idxSwap ι s).symm _)
        rw [MulEquiv.symm_apply_eq, isoSwap_stabT]
        simp only [Equiv.apply_symm_apply]
        change _ = withGen (stabT s T) (Equiv.sumCongr σ (Equiv.refl _) (idxSucc _ k a))
        rcases idxSucc _ k a with b | b <;> simp [withGen]

end NewGenerator

/-- `P` itself is good. -/
theorem algGood_self {G κ : Type} [Group G] [DecidableEq κ] (P : κ → G) : AlgGood P (MonoidHom.id G) P :=
  ⟨0, 0, MulEquiv.refl _, Equiv.refl _, fun _ => rfl, ac_refl _⟩

/-- If `Q` is good for `P`, both tuples in `G` with the same finite index set, then `(P, t₁, …, t_k)` is equivalent to
`φ(Q, t₁, …, t_k)` for some `k` and some automorphism `φ` of `G ∗ F_k` which is the identity on `G`. -/
theorem AlgGood.exists_equiv {G κ : Type} [Group G] [DecidableEq κ] [Finite κ] {P Q : κ → G}
    (h : AlgGood P (MonoidHom.id G) Q) : ∃ (k : ℕ) (φ : ST G k ≃* ST G k),
      (∀ x : G, φ (Monoid.Coprod.inl x) = Monoid.Coprod.inl x) ∧
        ACEquivalent (stabT k P) (fun a => φ (stabT k Q a)) := by
  obtain ⟨k, s, θ, σ, hθ, hac⟩ := h
  have := Fintype.ofFinite κ
  have hks : k = s := by
    have := Fintype.card_congr σ
    simpa using this
  subst hks
  refine ⟨k, θ.symm, fun x => ?_, ?_⟩
  · rw [MulEquiv.symm_apply_eq]
    exact (hθ x).symm
  · have h1 := ac_map θ.symm.toMonoidHom (ac_trans hac (ac_symm (ac_perm (stabT k Q) σ)))
    refine ac_trans (ac_of_eq ?_) h1
    funext a
    exact (θ.symm_apply_apply _).symm

/-- `P₂` is not good for `P₁`, by Theorem B. -/
theorem not_algGood_P₂ : ¬ AlgGood P₁ (MonoidHom.id 𝒢) P₂ := fun h =>
  let ⟨k, φ, hφ, hac⟩ := h.exists_equiv
  theoremB.2.2 k φ hφ hac

end RelativeAC.Top
