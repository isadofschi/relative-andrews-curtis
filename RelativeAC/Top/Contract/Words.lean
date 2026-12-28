/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Contract.Squares
import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex

/-!
# Contractible complexes of presentations

`Wedge S` is the wedge of circles indexed by `S`. For loops `γ i` in it, `cls (γ i)` is the class in the free group.

* `contractible_replace`: one of the loops may be replaced by a loop whose class is the same modulo the classes of the
  other loops. (So the relators of a presentation may be changed by consequences of the others.)
* `contractible_words`, `contractible_inv`: the same for words, and the inverse of a word.
* `contractible_gens`: the wedge with a disc attached along every circle is contractible.
* `contractible_iterated`: 2-cells attached one after the other, or at once.
-/

open TauCeti ContinuousMap Set

local notation "I" => unitInterval

namespace RelativeAC.Top.Contract

/-! ### Cells attached one after the other -/

/-- Attach cells along `γ`, and then along loops `ν` in `X`. If the space with all cells attached at once is contractible, so
is this one. -/
theorem contractible_iterated {X : Type} [TopologicalSpace X] {x : X} {ι κ : Type} (γ : κ → Path x x) (ν : ι → Path x x)
    (h : ContractibleSpace (TwoCellAttachment (Sum.elim γ ν))) :
    ContractibleSpace (TwoCellAttachment fun i => (ν i).map (TwoCellAttachment.incl γ).continuous) := by
  let ν' : ι → Path (TwoCellAttachment.incl γ x) (TwoCellAttachment.incl γ x) :=
    fun i => (ν i).map (TwoCellAttachment.incl γ).continuous
  let φ₀ : C(TwoCellAttachment γ, TwoCellAttachment (Sum.elim γ ν)) :=
    liftSq (TwoCellAttachment.incl _) _ fun k => isSq_cell (Sum.elim γ ν) (.inl k)
  have e₀ (y : X) : φ₀ (TwoCellAttachment.incl γ y) = TwoCellAttachment.incl (Sum.elim γ ν) y := liftSq_incl _ _ _ y
  have hφ (i : ι) : IsSq φ₀ (ν' i) (TwoCellAttachment.cell (Sum.elim γ ν) (.inr i)) := by
    have hs := isSq_cell (Sum.elim γ ν) (.inr i)
    exact
      { zero := fun t => (hs.zero t).trans (e₀ _).symm
        one := fun t => (hs.one t).trans (e₀ _).symm
        source := fun t => (hs.source t).trans (e₀ _).symm
        target := fun t => (hs.target t).trans (e₀ _).symm }
  let φ : C(TwoCellAttachment ν', TwoCellAttachment (Sum.elim γ ν)) := liftSq φ₀ _ hφ
  let j : C(X, TwoCellAttachment ν') := (TwoCellAttachment.incl ν').comp (TwoCellAttachment.incl γ)
  let K : κ ⊕ ι → C(I × I, TwoCellAttachment ν')
    | .inl k => (TwoCellAttachment.incl ν').comp (TwoCellAttachment.cell γ k)
    | .inr i => TwoCellAttachment.cell ν' i
  have hψ : ∀ o, IsSq j (Sum.elim γ ν o) (K o) := by
    rintro (k | i)
    · have hs := isSq_cell γ k
      exact
        { zero := fun t => congrArg (TwoCellAttachment.incl ν') (hs.zero t)
          one := fun t => congrArg (TwoCellAttachment.incl ν') (hs.one t)
          source := fun t => congrArg (TwoCellAttachment.incl ν') (hs.source t)
          target := fun t => congrArg (TwoCellAttachment.incl ν') (hs.target t) }
    · have hs := isSq_cell ν' i
      exact { zero := hs.zero, one := hs.one, source := hs.source, target := hs.target }
  let ψ := liftSq j K hψ
  refine contractible_of_comp φ ψ ?_
  rw [eq_id_of_cells (ψ.comp φ) (fun y => ?_) fun i q => ?_]
  · rw [ContinuousMap.comp_apply, liftSq_incl]
    induction y using TwoCellAttachment.ind with
    | incl y => rw [e₀, liftSq_incl]; rfl
    | cell k q =>
      have e : φ₀ (TwoCellAttachment.cell γ k q) = TwoCellAttachment.cell (Sum.elim γ ν) (.inl k) q := liftSq_cell _ _ _ k q
      rw [e]
      exact liftSq_cell j K hψ (.inl k) q
  · rw [ContinuousMap.comp_apply, liftSq_cell, liftSq_cell]

/-! ### Loops in a wedge of circles -/

variable {S : Type}

/-- The wedge of circles. -/
abbrev Wedge (S : Type) : Type := WedgeSum fun _ : S => (1 : Circle)

/-- The wedge point. -/
noncomputable abbrev wpt (S : Type) : Wedge S := WedgeSum.base fun _ : S => (1 : Circle)

/-- The class of a loop in the free group. -/
noncomputable def cls (γ : Path (wpt S) (wpt S)) : FreeGroup S :=
  WedgeSum.circleFundamentalGroupMulEquiv S (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

theorem cls_attachingLoop (w : FreeGroup S) : cls (PresentationComplex.attachingLoop w) = w :=
  PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop w

/-- Loops with the same class modulo the classes of the loops `δ k` are homotopic after attaching cells along the `δ k`. -/
theorem homotopic_of_cls {κ : Type} (δ : κ → Path (wpt S) (wpt S)) (g g' : Path (wpt S) (wpt S))
    (h : cls g * (cls g')⁻¹ ∈ Subgroup.normalClosure (range fun k => cls (δ k))) :
    (g.map (TwoCellAttachment.incl δ).continuous).Homotopic (g'.map (TwoCellAttachment.incl δ).continuous) := by
  let f : FreeGroup S →* FundamentalGroup (TwoCellAttachment δ) (TwoCellAttachment.incl δ (wpt S)) :=
    (FundamentalGroup.map (TwoCellAttachment.incl δ) (wpt S)).comp
      (WedgeSum.circleFundamentalGroupMulEquiv S).symm.toMonoidHom
  have hf (γ : Path (wpt S) (wpt S)) : f (cls γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map (TwoCellAttachment.incl δ).continuous)) := by
    change FundamentalGroup.map _ _ ((WedgeSum.circleFundamentalGroupMulEquiv S).symm (cls γ)) = _
    rw [cls, MulEquiv.symm_apply_apply]
    exact TauCeti.FundamentalGroup.map_fromPath _ _ _
  have hk : Subgroup.normalClosure (range fun k => cls (δ k)) ≤ f.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    refine MonoidHom.mem_ker.2 ((hf (δ k)).trans ((TauCeti.FundamentalGroup.map_fromPath _ _ _).symm.trans ?_))
    exact TwoCellAttachment.map_incl_fromPath k
  have h1 := MonoidHom.mem_ker.1 (hk h)
  rw [map_mul, map_inv, mul_inv_eq_one, hf, hf] at h1
  exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h1)

/-- **Changing one relator.** The loop `γ i` may be replaced by a loop `g'` if `γ i` and `g'` have the same class modulo
the classes of the other loops. -/
theorem contractible_replace {ι : Type} [DecidableEq ι] (γ : ι → Path (wpt S) (wpt S)) (i : ι) (g' : Path (wpt S) (wpt S))
    (h : cls (γ i) * (cls g')⁻¹ ∈ Subgroup.normalClosure (range fun j : {j // j ≠ i} => cls (γ j)))
    (hc : ContractibleSpace (TwoCellAttachment (Function.update γ i g'))) : ContractibleSpace (TwoCellAttachment γ) := by
  let δ : {j // j ≠ i} → Path (wpt S) (wpt S) := fun j => γ j
  let e := Equiv.optionSubtypeNe i
  have e1 : (fun o => γ (e o)) = cons (γ i) δ := by
    funext o
    cases o <;> simp [e, cons, δ]
  have e2 : (fun j => cons g' δ (e.symm j)) = Function.update γ i g' := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [e, cons]
    · simp [e, cons, δ, hj, Equiv.optionSubtypeNe_symm_of_ne hj]
  refine contractible_of_equiv γ e ?_
  rw [e1]
  refine contractible_of_homotopic (γ i) g' δ (homotopic_of_cls δ _ _ h) ?_
  refine contractible_of_equiv _ e.symm ?_
  rw [e2]
  exact hc

/-! ### A disc on every circle -/

/-- The loop around the circle `s`. -/
noncomputable def genLoop (s : S) : Path (wpt S) (wpt S) :=
  (Circle.expLoop.map (WedgeSum.incl (fun _ : S => (1 : Circle)) s).continuous).cast
    (WedgeSum.incl_apply_self s).symm (WedgeSum.incl_apply_self s).symm

theorem genLoop_apply (s : S) (t : I) : genLoop s t = WedgeSum.incl (fun _ : S => (1 : Circle)) s (unitToCircle t) := by
  rw [unitToCircle_apply]
  rfl

theorem cls_genLoop (s : S) : cls (genLoop s) = FreeGroup.of s := by
  refine Eq.trans ?_ (WedgeSum.circleFundamentalGroupMulEquiv_expLoop s)
  rw [cls, FundamentalGroup.mapOfEq_apply]
  rfl

theorem cls_symm (γ : Path (wpt S) (wpt S)) : cls γ.symm = (cls γ)⁻¹ := by
  rw [cls, cls, ← map_inv]
  rfl

/-- The point `max s u`. -/
def maxPt : C(I × I, I) := ⟨fun p => max p.1 p.2, by fun_prop⟩

/-- **The wedge with a disc on every circle is contractible**: at time `u`, the point `(s,t)` of a disc is moved to
`(max s u, t)`. -/
theorem contractible_gens : ContractibleSpace (TwoCellAttachment (genLoop (S := S))) := by
  let Z := TwoCellAttachment (genLoop (S := S))
  let c (s : S) : C(I × I, Z) := TwoCellAttachment.cell genLoop s
  let z₀ : Z := TwoCellAttachment.incl genLoop (wpt S)
  have hc (s : S) := isSq_cell (genLoop (S := S)) s
  let k₀ : C(I, Z) := ContinuousMap.const I z₀
  -- on the circles
  let ℓ (s : S) : Path k₀ k₀ :=
    { toContinuousMap := ContinuousMap.curry ⟨fun p : I × I => c s (p.2, p.1), by fun_prop⟩
      source' := ContinuousMap.ext fun u => (hc s).source u
      target' := ContinuousMap.ext fun u => (hc s).target u }
  let f : C(Wedge S, C(I, Z)) := WedgeSum.lift (fun s => (ℓ s).toCircle) k₀ fun s => (ℓ s).toCircle_one
  have hf₀ : f (wpt S) = k₀ := WedgeSum.lift_base _ _ _
  have hf (s : S) (t u : I) : f (genLoop s t) u = c s (u, t) := by
    rw [genLoop_apply]
    refine (congrArg (fun g : C(I, Z) => g u) (WedgeSum.lift_incl _ _ _ s _)).trans ?_
    exact congrArg (fun g : C(I, Z) => g u) ((ℓ s).toCircle_unitToCircle t)
  -- on the discs
  let K (s : S) : C(I × I, C(I, Z)) :=
    ContinuousMap.curry ⟨fun p : (I × I) × I => c s (maxPt (p.1.1, p.2), p.1.2), by fun_prop⟩
  have hK (s : S) : IsSq f (genLoop s) (K s) :=
    { zero := fun t => ContinuousMap.ext fun u => by
        rw [hf]
        exact congrArg (fun v => c s (v, t)) (max_eq_right u.2.1)
      one := fun t => by
        rw [hf₀]
        exact ContinuousMap.ext fun u => (congrArg (fun v => c s (v, t)) (max_eq_left u.2.2)).trans ((hc s).one t)
      source := fun r => by
        rw [hf₀]
        exact ContinuousMap.ext fun u => (hc s).source _
      target := fun r => by
        rw [hf₀]
        exact ContinuousMap.ext fun u => (hc s).target _ }
  let T : C(Z, C(I, Z)) := liftSq f K hK
  have T1 (y : Wedge S) (u : I) : T (TwoCellAttachment.incl genLoop y) u = f y u :=
    congrArg (fun g : C(I, Z) => g u) (liftSq_incl f K hK y)
  have T2 (s : S) (q : I × I) (u : I) : T (c s q) u = c s (maxPt (q.1, u), q.2) :=
    congrArg (fun g : C(I, Z) => g u) (liftSq_cell f K hK s q)
  -- every point of a circle is on its loop
  have hw (y : Wedge S) : y = wpt S ∨ ∃ s t, y = genLoop s t := by
    induction y using WedgeSum.ind with
    | base => exact Or.inl rfl
    | incl s z =>
      obtain ⟨t, rfl⟩ := unitToCircle_surjective z
      exact Or.inr ⟨s, t, (genLoop_apply s t).symm⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨z₀, ⟨{ toFun := fun p => T p.2 p.1
                 continuous_toFun := by fun_prop
                 map_zero_left := fun z => ?_
                 map_one_left := fun z => ?_ }⟩⟩
  · change T z 0 = z
    induction z using TwoCellAttachment.ind with
    | incl y =>
      rw [T1]
      rcases hw y with rfl | ⟨s, t, rfl⟩
      · rw [hf₀]; rfl
      · rw [hf]; exact (hc s).zero t
    | cell s q =>
      refine (T2 s q 0).trans (congrArg (fun v => c s (v, q.2)) (max_eq_left q.1.2.1))
  · change T z 1 = z₀
    induction z using TwoCellAttachment.ind with
    | incl y =>
      rw [T1]
      rcases hw y with rfl | ⟨s, t, rfl⟩
      · rw [hf₀]; rfl
      · rw [hf]; exact (hc s).one t
    | cell s q =>
      refine (T2 s q 1).trans ((congrArg (fun v => c s (v, q.2)) (max_eq_right q.1.2.2)).trans ((hc s).one q.2))

/-! ### Words -/

/-- Loops with the same classes give complexes which are contractible at the same time. -/
theorem contractible_congr {ι : Type} [Fintype ι] (γ γ' : ι → Path (wpt S) (wpt S)) (h : ∀ i, cls (γ i) = cls (γ' i))
    (hc : ContractibleSpace (TwoCellAttachment γ')) : ContractibleSpace (TwoCellAttachment γ) := by
  classical
  have key (s : Finset ι) : ContractibleSpace (TwoCellAttachment (s.piecewise γ γ')) := by
    induction s using Finset.induction_on with
    | empty => rwa [Finset.piecewise_empty]
    | insert j s hj ih =>
      rw [Finset.piecewise_insert]
      refine contractible_replace _ j (s.piecewise γ γ' j) ?_ ?_
      · rw [Function.update_self, Finset.piecewise_eq_of_notMem _ _ _ hj, h, mul_inv_cancel]
        exact one_mem _
      · rw [Function.update_idem, Function.update_eq_self]
        exact ih
  have := key Finset.univ
  rwa [Finset.piecewise_univ] at this

/-- The wedge of circles with a cell along every word `v i`. -/
abbrev WordCx {ι : Type} (v : ι → FreeGroup S) : Type :=
  TwoCellAttachment fun i => PresentationComplex.attachingLoop (v i)

/-- **Changing one word.** `v i` may be replaced by `g` if every homomorphism which kills the other words has the same
value on `v i` and `g`. -/
theorem contractible_words {ι : Type} [DecidableEq ι] (v : ι → FreeGroup S) (i : ι) (g : FreeGroup S)
    (h : ∀ (H : Type) (_ : Group H) (f : FreeGroup S →* H), (∀ j, j ≠ i → f (v j) = 1) → f (v i) = f g)
    (hc : ContractibleSpace (WordCx (Function.update v i g))) : ContractibleSpace (WordCx v) := by
  refine contractible_replace _ i (PresentationComplex.attachingLoop g) ?_ ?_
  · rw [cls_attachingLoop, cls_attachingLoop]
    simp only [cls_attachingLoop]
    let N := Subgroup.normalClosure (range fun j : {j // j ≠ i} => v j)
    have h1 := h (FreeGroup S ⧸ N) inferInstance (QuotientGroup.mk' N) fun j hj =>
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨⟨j, hj⟩, rfl⟩)
    refine (QuotientGroup.eq_one_iff (N := N) _).1 ?_
    change QuotientGroup.mk' N (v i * g⁻¹) = 1
    rw [map_mul, h1, map_inv, mul_inv_cancel]
  · have e : Function.update (fun j => PresentationComplex.attachingLoop (v j)) i (PresentationComplex.attachingLoop g) =
        fun j => PresentationComplex.attachingLoop (Function.update v i g j) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [e]
    exact hc

/-- A word may be replaced by its inverse. -/
theorem contractible_inv {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → FreeGroup S) (i : ι)
    (hc : ContractibleSpace (WordCx (Function.update v i (v i)⁻¹))) : ContractibleSpace (WordCx v) := by
  let γ (j : ι) : Path (wpt S) (wpt S) := PresentationComplex.attachingLoop (v j)
  let δ : {j // j ≠ i} → Path (wpt S) (wpt S) := fun j => γ j
  let e := Equiv.optionSubtypeNe i
  have e1 : (fun o => γ (e o)) = cons (γ i) δ := by
    funext o
    cases o <;> simp [e, cons, δ]
  have e2 : (fun j => cons (γ i).symm δ (e.symm j)) = Function.update γ i (γ i).symm := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [e, cons]
    · simp [e, cons, δ, hj, Equiv.optionSubtypeNe_symm_of_ne hj]
  refine contractible_of_equiv γ e ?_
  rw [e1]
  refine contractible_of_symm (γ i) δ ?_
  refine contractible_of_equiv _ e.symm ?_
  rw [e2]
  refine contractible_congr _ _ (fun j => ?_) hc
  rw [cls_attachingLoop]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self, cls_symm, cls_attachingLoop]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, cls_attachingLoop]

/-- If the words are the generators, the complex is contractible. -/
theorem contractible_of_gens {ι : Type} [Fintype ι] (e : ι ≃ S) :
    ContractibleSpace (WordCx fun i => FreeGroup.of (e i)) := by
  refine contractible_congr _ (fun i => genLoop (e i)) (fun i => by rw [cls_attachingLoop, cls_genLoop]) ?_
  refine contractible_of_equiv _ e.symm ?_
  have h : (fun s => genLoop (e (e.symm s))) = genLoop (S := S) := by
    funext s
    rw [Equiv.apply_symm_apply]
  rw [h]
  exact contractible_gens

end RelativeAC.Top.Contract
