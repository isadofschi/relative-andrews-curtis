/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Bookkeeping.System
import RelativeAC.Top.Bookkeeping.Algebra

/-!
# Theorem A, part (i): the property `GoodIn` and its invariance

`GoodIn` is a property of a system of cells in one space `X`: the complex
`K₁ ∪ ⋃ C₂ ∪ ⋃ C₃` goes by collapses of dimension `3` to a complex `K₁ ∪ ⋃ N`, whose boundary classes form a tuple
in `π₁(K₁)` which is good for a given tuple `P` in `G ≅ π₁(L)` (`AlgGood`). Invariance under expansions and collapses:
* `goodIn_base`: dimension `1`;
* `goodIn_edge`: dimension `2`;
* `GoodIn.expand₃`, `GoodIn.collapse₃`: dimension `3`.
-/

open Set Metric Topology

namespace RelativeAC.Top

variable {X : Type} [TopologicalSpace X] [T2Space X] {K₁ : Set X} {C₂ C₃ A B N : Set (Set X)}

/-! ### Fundamental groups -/

/-- Collapses of dimension `3` do not change the fundamental group. -/
theorem Matched.pi (I3 : ExpansionStatement) (h : Matched K₁ A B N) (hS : Sys K₁ C₂ C₃) (hA : A ⊆ C₂) (hB : B ⊆ C₃)
    (hN : PathConnectedSpace (un K₁ N)) : PathConnectedSpace (un K₁ (A ∪ B)) ∧
      ∀ (hs : un K₁ N ⊆ un K₁ (A ∪ B)) (z : un K₁ N), Function.Bijective (piMap hs z) := by
  induction h with
  | base A =>
    rw [union_empty]
    exact ⟨hN, fun hs z => piMap_bijective_of_eq hs rfl z⟩
  | @step A B N f E Ψ h hf hE hΨ hE' hF ih =>
    have hA' := (subset_insert f A).trans hA
    have hB' := (subset_insert E B).trans hB
    obtain ⟨h1, h2⟩ := ih hA' hB' hN
    have eW : un K₁ (insert f A ∪ insert E B) = (un K₁ (A ∪ B) ∪ f) ∪ E := by
      rw [insert_union, un_insert, union_insert, un_insert, union_right_comm]
    obtain ⟨Φ, hΦ, hf'⟩ := (hS.cell₂ f (hA (mem_insert _ _))).mono ((subset_un K₁ (A ∪ B)))
      (hS.isClosed_un₃ h hA') (hS.disjoint_un₂ hA' hB' (hA (mem_insert _ _)) hf)
    have hEc := hB (mem_insert E B)
    have hE2 : AttachedCell (un K₁ (A ∪ B) ∪ f) ((un K₁ (A ∪ B) ∪ f) ∪ E) Ψ := by
      refine hΨ.rebase hE' hf'.isClosed_union ?_ ?_
      · exact disjoint_union_left.2 ⟨hS.disjoint_un₃ hA' hB' hEc hE, hS.disj₂₃ f (hA (mem_insert _ _)) E hEc⟩
      · rw [un_insert]
        exact fun x hx => hx.2.imp (fun h => un_mono subset_rfl subset_union_left h) id
    rw [eW]
    have hZW : un K₁ (A ∪ B) ⊆ (un K₁ (A ∪ B) ∪ f) ∪ E := subset_union_left.trans subset_union_left
    obtain ⟨h3, h4⟩ := I3 X 2 _ _ _ Φ Ψ hf' hE2 (hΦ ▸ hF) hZW
    refine ⟨h3.1 h1, fun hs z => ?_⟩
    have hs' : un K₁ N ⊆ un K₁ (A ∪ B) := un_mono subset_rfl (h.subset.trans subset_union_left)
    have e : piMap hs z = (piMap hZW _).comp (piMap hs' z) := piMap_trans hs' hZW z
    rw [e, MonoidHom.coe_comp]
    exact (h4 _).comp (h2 hs' z)

/-- The kernel of `π₁(K₁) → π₁(K₁ ∪ ⋃ N)` is the normal closure of the boundary classes of the cells in `N`. -/
theorem Sys.pi_un (I1 : CellClassStatement) (I2 : KernelStatement) (hS : Sys K₁ C₂ C₃) [hK : PathConnectedSpace K₁]
    (hN : N ⊆ C₂) : PathConnectedSpace (un K₁ N) ∧ ∀ (hs : K₁ ⊆ un K₁ N) (z : K₁),
      Function.Surjective (piMap hs z) ∧ (piMap hs z).ker = Subgroup.normalClosure (⋃ e ∈ N, cls K₁ e z) := by
  induction N, hS.finite.subset hN using Set.Finite.induction_on with
  | empty =>
    rw [un_empty]
    refine ⟨hK, fun hs z => ?_⟩
    have h := piMap_bijective_of_eq hs rfl z
    refine ⟨h.2, ?_⟩
    rw [(MonoidHom.ker_eq_bot_iff _).2 h.1]
    simp
  | @insert e N heN _ ih =>
    have hN' := (subset_insert e N).trans hN
    have he := hN (mem_insert e N)
    obtain ⟨h1, h2⟩ := ih hN'
    have hd : Disjoint (un K₁ N) e := by
      simpa using hS.disjoint_un₂ (B := ∅) hN' (empty_subset _) he heN
    have hcl := hS.isClosed_un hN'
    obtain ⟨Φ, hΦ, hf⟩ := (hS.cell₂ e he).mono (subset_un K₁ N) hcl hd
    rw [un_insert]
    have hZY : un K₁ N ⊆ un K₁ N ∪ e := subset_union_left
    refine ⟨(I2 X _ _ Φ hf hZY ⟨_, subset_un K₁ N (Classical.arbitrary K₁).2⟩ h1).1, fun hs z => ?_⟩
    have hs' : K₁ ⊆ un K₁ N := subset_un K₁ N
    obtain ⟨-, h3, h4⟩ := I2 X _ _ Φ hf hZY (Set.inclusion hs' z) h1
    obtain ⟨h5, h6⟩ := h2 hs' z
    have e1 : piMap hs z = (piMap hZY _).comp (piMap hs' z) := piMap_trans hs' hZY z
    rw [← cls_eq I1 _ hΦ hf] at h4
    rw [e1]
    refine ⟨h3.comp h5, ?_⟩
    rw [ker_step _ _ h5 h6 h4 (cls_nonempty I1 z (hS.cell₂ e he)) (fun t ht => cls_piMap z hs' hcl hd ht)
      fun b hb b' hb' => conjInv_of_cls I1 _ hb hb']
    rw [biUnion_insert, union_comm]

/-! ### The property `GoodIn` -/

section Good

variable {G κ : Type} [Group G] [DecidableEq κ] {P : κ → G}
  {L : Type} [TopologicalSpace L] {l₀ : L} (ε : G ≃* FundamentalGroup L l₀) (i : C(L, X))

/-- A map into `X` with values in `K₁`, as a map into `K₁`. -/
def toSub (hi : ∀ l, i l ∈ K₁) : C(L, K₁) := ⟨fun l => ⟨i l, hi l⟩, i.continuous.subtype_mk _⟩

/-- The homomorphism `G ≅ π₁(L) → π₁(K₁)`. -/
noncomputable def jj (hi : ∀ l, i l ∈ K₁) : G →* FundamentalGroup K₁ (toSub i hi l₀) :=
  (FundamentalGroup.map (toSub i hi) l₀).comp ε.toMonoidHom

omit [T2Space X] in
theorem jj_piMap {K₁' : Set X} (h : K₁ ⊆ K₁') (hi : ∀ l, i l ∈ K₁) (hi' : ∀ l, i l ∈ K₁') (x : G) :
    jj ε i hi' x = piMap h (toSub i hi l₀) (jj ε i hi x) :=
  DFunLike.congr_fun (FundamentalGroup.map_comp (inclusionMap h) (toSub i hi) l₀) (ε x)

variable (P) in
/-- See the head of the file. -/
def GoodIn (K₁ : Set X) (C₂ C₃ : Set (Set X)) : Prop :=
  ∃ hi : ∀ l, i l ∈ K₁, PathConnectedSpace K₁ ∧ ∃ N, Matched K₁ C₂ C₃ N ∧
    ∃ T : N → FundamentalGroup K₁ (toSub i hi l₀), (∀ e : N, T e ∈ cls K₁ (e : Set X) (toSub i hi l₀)) ∧ AlgGood P (jj ε i hi) T

open Classical in
/-- Two choices of representatives of the boundary classes are equivalent. -/
theorem ac_of_cls (I1 : CellClassStatement) [PathConnectedSpace K₁] {z : K₁} [Finite N]
    {T T' : N → FundamentalGroup K₁ z} (hT : ∀ e : N, T e ∈ cls K₁ (e : Set X) z) (hT' : ∀ e : N, T' e ∈ cls K₁ (e : Set X) z) :
    ACEquivalent T T' :=
  ac_of_conj fun e => conjInv_of_cls I1 z (hT e) (hT' e)

/-- **Dimension 1.** Change of `K₁` to a larger set with the same fundamental group. -/
theorem goodIn_base (I1 : CellClassStatement) {K₁' : Set X} (hK : K₁ ⊆ K₁') (hS : Sys K₁ C₂ C₃)
    (hS' : Sys K₁' C₂ C₃) (hi : ∀ l, i l ∈ K₁) (hpc : PathConnectedSpace K₁ ↔ PathConnectedSpace K₁')
    (hbij : ∀ z, Function.Bijective (piMap hK z)) : GoodIn P ε i K₁ C₂ C₃ ↔ GoodIn P ε i K₁' C₂ C₃ := by
  classical
  have hi' : ∀ l, i l ∈ K₁' := fun l => hK (hi l)
  let e := MulEquiv.ofBijective _ (hbij (toSub i hi l₀))
  constructor
  · rintro ⟨_, h1, N, hM, T, hT, hG⟩
    have h1' := hpc.1 h1
    refine ⟨hi', h1', N, hM.rebase hS' subset_rfl subset_rfl
      fun E hE A' hA' x hx => un_mono hK subset_rfl hx.2, fun n => e (T n), fun n : N => ?_, ?_⟩
    · exact cls_piMap _ hK hS'.closed (hS'.disj₁₂ (hM.subset n.2)) (hT n)
    · exact hG.iso e (Equiv.refl _) (jj_piMap ε i hK hi hi') fun _ => rfl
  · rintro ⟨_, h1', N, hM, T', hT', hG⟩
    have h1 := hpc.2 h1'
    have hM' : Matched K₁ C₂ C₃ N := by
      refine hM.rebase hS subset_rfl subset_rfl fun E hE A' hA' x hx => ?_
      rcases mem_un.1 hx.2 with h | ⟨a, ha, hxa⟩
      · rcases hS.closure₃ E hE hx.1 with h' | h'
        · rcases mem_un.1 h' with h' | ⟨a, ha, hxa⟩
          · exact subset_un _ _ h'
          · exact absurd hxa (disjoint_left.1 (hS'.disj₁₂ ha) h)
        · exact absurd h' (disjoint_left.1 (hS'.disj₁₃ E hE) h)
      · exact cell_subset_un _ ha hxa
    have hfin : Finite N := (hS.finite.subset hM.subset).to_subtype
    choose T hT using fun n : N => cls_nonempty I1 (toSub i hi l₀) (hS.cell₂ n (hM.subset n.2))
    refine ⟨hi, h1, N, hM', T, hT, ?_⟩
    have h2 : ACEquivalent T' fun n => e (T n) := ac_of_cls I1 hT' fun n : N =>
      cls_piMap _ hK hS'.closed (hS'.disj₁₂ (hM.subset n.2)) (hT n)
    refine (hG.congr h2).iso e.symm (Equiv.refl _) (fun x => ?_) fun n => ?_
    · exact e.eq_symm_apply.2 (jj_piMap ε i hK hi hi' x).symm
    · exact (e.symm_apply_apply (T n)).symm

/-- **Dimension 2.** `K₁' = K₁ ∪ f` for a `1`-cell `f`, and `D` is a `2`-cell with free face `f`. -/
theorem goodIn_edge (I1 : CellClassStatement) (I4 : EdgeStatement) {f D : Set X} {Φ : (Fin 1 → ℝ) → X}
    {Ψ : (Fin 2 → ℝ) → X} (hf : AttachedCell K₁ (K₁ ∪ f) Φ) (hΦ : Φ '' ball 0 1 = f)
    (hD : AttachedCell (K₁ ∪ f) ((K₁ ∪ f) ∪ D) Ψ) (hΨ : Ψ '' ball 0 1 = D) (hF : FreeFace f Ψ) (hDC : D ∉ C₂)
    (hS : Sys K₁ C₂ C₃) (hS' : Sys (K₁ ∪ f) (insert D C₂) C₃) (hi : ∀ l, i l ∈ K₁) :
    GoodIn P ε i K₁ C₂ C₃ ↔ GoodIn P ε i (K₁ ∪ f) (insert D C₂) C₃ := by
  classical
  have hK : K₁ ⊆ K₁ ∪ f := subset_union_left
  have hi' : ∀ l, i l ∈ K₁ ∪ f := fun l => hK (hi l)
  obtain ⟨hpc, hex⟩ := I4 X _ _ _ Φ Ψ hf hD (hΦ ▸ hF) hK
  have hDmem := mem_insert D C₂
  have key : ∀ [PathConnectedSpace K₁] [PathConnectedSpace (K₁ ∪ f : Set X)] (N : Set (Set X)) (_ : N ⊆ C₂)
      (T : N → FundamentalGroup K₁ (toSub i hi l₀)) (_ : ∀ e : N, T e ∈ cls K₁ (e : Set X) (toSub i hi l₀))
      (T' : ↥(insert D N : Set (Set X)) → FundamentalGroup (K₁ ∪ f : Set X) (toSub i hi' l₀))
      (_ : ∀ e : (insert D N : Set (Set X)), T' e ∈ cls (K₁ ∪ f) (e : Set X) (toSub i hi' l₀)), AlgGood P (jj ε i hi) T ↔ AlgGood P (jj ε i hi') T' := by
    intro h1 h1' N hN T hT T' hT'
    have hfin : Finite (insert D N : Set (Set X)) :=
      (hS'.finite.subset (insert_subset_insert hN)).to_subtype
    obtain ⟨y, hy, hbij⟩ := hex h1 (toSub i hi l₀)
    let E := MulEquiv.ofBijective _ hbij
    have hy' : y ∈ cls (K₁ ∪ f) D (toSub i hi' l₀) := ⟨Ψ, hΨ, hD, hy⟩
    let τ : N ⊕ Unit ≃ (insert D N : Set (Set X)) := ((Equiv.Set.insert fun h => hDC (hN h)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit _))).symm
    have hτl : ∀ n, (τ (Sum.inl n) : Set X) = n := fun n => rfl
    have hτr : ∀ u, (τ (Sum.inr u) : Set X) = D := fun u => rfl
    let T'' : ↥(insert D N : Set (Set X)) → FundamentalGroup (K₁ ∪ f : Set X) (toSub i hi' l₀) :=
      fun e => E (withGen T (τ.symm e))
    have hT'' : ∀ e : (insert D N : Set (Set X)), T'' e ∈ cls (K₁ ∪ f) (e : Set X) (toSub i hi' l₀) := by
      intro e
      obtain ⟨a, rfl⟩ := τ.surjective e
      simp only [T'', Equiv.symm_apply_apply]
      rcases a with n | u
      · have : E (withGen T (Sum.inl n)) = piMap hK _ (T n) := by simp [E, withGen]
        rw [this, hτl]
        exact cls_piMap _ hK hS'.closed (hS'.disj₁₂ (mem_insert_of_mem _ (hN n.2))) (hT n)
      · have : E (withGen T (Sum.inr u)) = y := by simp [E, withGen]
        rw [this, hτr]
        exact hy'
    have hj : ∀ x, jj ε i hi' x = E (((Monoid.Coprod.inl).comp (jj ε i hi)) x) := by
      intro x
      have : E (Monoid.Coprod.inl (jj ε i hi x)) = piMap hK _ (jj ε i hi x) := by simp [E]
      exact (jj_piMap ε i hK hi hi' x).trans this.symm
    have h2 : AlgGood P (jj ε i hi') T'' ↔ AlgGood P (jj ε i hi') T' :=
      ⟨fun h => h.congr (ac_of_cls I1 hT'' hT'), fun h => h.congr (ac_of_cls I1 hT' hT'')⟩
    rw [← h2, ← algGood_withGen]
    constructor
    · exact fun h => h.iso E τ hj fun a => by simp [T'']
    · refine fun h => h.iso E.symm τ.symm (fun x => ?_) fun a => ?_
      · exact E.eq_symm_apply.2 (hj x).symm
      · exact (E.symm_apply_apply _).symm
  have hSm : Sys (K₁ ∪ f) C₂ C₃ :=
    { closed := hS'.closed
      finite := hS.finite
      cell₂ := fun e he => hS'.cell₂ e (mem_insert_of_mem _ he)
      disj₂ := hS.disj₂
      disj₁₃ := hS'.disj₁₃
      disj₂₃ := hS.disj₂₃
      disj₃ := hS.disj₃
      closure₃ := fun E hE => (hS.closure₃ E hE).trans (union_subset_union_left _ (un_mono hK subset_rfl)) }
  constructor
  · rintro ⟨_, h1, N, hM, T, hT, hG⟩
    have h1' := hpc.1 h1
    have hM' : Matched (K₁ ∪ f) (insert D C₂) C₃ (insert D N) :=
      (hM.rebase hSm subset_rfl subset_rfl fun E hE A' hA' x hx => un_mono hK subset_rfl hx.2).insert₂
        hS' subset_rfl subset_rfl hDC
    choose T' hT' using fun n : (insert D N : Set (Set X)) =>
      cls_nonempty I1 (toSub i hi' l₀) (hS'.cell₂ n (hM'.subset n.2))
    exact ⟨hi', h1', _, hM', T', hT', (key N hM.subset T hT T' hT').1 hG⟩
  · rintro ⟨_, h1', N, hM, T', hT', hG⟩
    have h1 := hpc.2 h1'
    have hav : ∀ E ∈ C₃, Disjoint (closure E) D := fun E hE => by
      refine Disjoint.mono_left (hS.closure₃ E hE) (disjoint_union_left.2 ⟨disjoint_un ?_ ?_, ?_⟩)
      · exact (hS'.disj₁₂ hDmem).mono_left hK
      · exact fun e he => hS'.disj₂ e (mem_insert_of_mem _ he) D hDmem fun h => hDC (h ▸ he)
      · exact (hS'.disj₂₃ D hDmem E hE).symm
    obtain ⟨hDN, hM1⟩ := hM.erase₂ hS' subset_rfl subset_rfl hDmem hav
    have eC : insert D C₂ \ {D} = C₂ := by simp [hDC]
    rw [eC] at hM1
    have hM' : Matched K₁ C₂ C₃ (N \ {D}) := by
      refine hM1.rebase hS subset_rfl subset_rfl fun E hE A' hA' x hx => ?_
      rcases mem_un.1 hx.2 with h | ⟨a, ha, hxa⟩
      · rcases hS.closure₃ E hE hx.1 with h' | h'
        · rcases mem_un.1 h' with h' | ⟨a, ha, hxa⟩
          · exact subset_un _ _ h'
          · exact absurd hxa (disjoint_left.1 (hS'.disj₁₂ (mem_insert_of_mem _ ha)) h)
        · exact absurd h' (disjoint_left.1 (hS'.disj₁₃ E hE) h)
      · exact cell_subset_un _ ha hxa
    obtain ⟨N₀, rfl, hN₀⟩ : ∃ N₀, insert D N₀ = N ∧ N₀ = N \ {D} := ⟨N \ {D}, by simp [hDN], rfl⟩
    rw [← hN₀] at hM'
    choose T hT using fun n : N₀ => cls_nonempty I1 (toSub i hi l₀) (hS.cell₂ n (hM'.subset n.2))
    exact ⟨hi, h1, _, hM', T, hT, (key N₀ hM'.subset T hT T' hT').2 hG⟩

omit [T2Space X] in
/-- **Dimension 3, expansion.** -/
theorem GoodIn.expand₃ {f E : Set X} {Ψ : (Fin 3 → ℝ) → X} (h : GoodIn P ε i K₁ C₂ C₃) (hf : f ∉ C₂) (hE : E ∉ C₃)
    (hΨ : AttachedCell (un K₁ (insert f C₂)) (un K₁ (insert f C₂) ∪ E) Ψ) (hE' : Ψ '' ball 0 1 = E)
    (hF : FreeFace f Ψ) : GoodIn P ε i K₁ (insert f C₂) (insert E C₃) := by
  obtain ⟨hi, h1, N, hM, h2⟩ := h
  exact ⟨hi, h1, N, hM.step hf hE hΨ hE' hF, h2⟩

/-- **Dimension 3, collapse** (the exchange step). -/
theorem GoodIn.collapse₃ (I1 : CellClassStatement) (I2 : KernelStatement) (I3 : ExpansionStatement)
    (I5 : TwoFacesStatement) {f' E : Set X} {Ψ' : (Fin 3 → ℝ) → X} (hS : Sys K₁ (insert f' C₂) (insert E C₃))
    (hf' : f' ∉ C₂) (hE : E ∉ C₃)
    (hΨ' : AttachedCell (un K₁ (insert f' C₂)) (un K₁ (insert f' C₂) ∪ E) Ψ') (hE' : Ψ' '' ball 0 1 = E)
    (hF' : FreeFace f' Ψ') (hcl : ∀ E₁ ∈ C₃, closure E₁ ⊆ un K₁ C₂ ∪ E₁)
    (h : GoodIn P ε i K₁ (insert f' C₂) (insert E C₃)) : GoodIn P ε i K₁ C₂ C₃ := by
  classical
  obtain ⟨hi, h1, N, hM, T, hT, hG⟩ := h
  have hf'm := mem_insert f' C₂
  have hEm := mem_insert E C₃
  have hav : ∀ E₁ ∈ insert E C₃, E₁ ≠ E → Disjoint (closure E₁) f' := by
    intro E₁ hE₁ hne
    have hE₁' := hE₁.resolve_left hne
    refine Disjoint.mono_left (hcl E₁ hE₁') (disjoint_union_left.2 ⟨disjoint_un (hS.disj₁₂ hf'm) ?_, ?_⟩)
    · exact fun e he => hS.disj₂ e (mem_insert_of_mem _ he) f' hf'm fun h => hf' (h ▸ he)
    · exact (hS.disj₂₃ f' hf'm E₁ hE₁).symm
  have eA : insert f' C₂ \ {f'} = C₂ := by simp [hf']
  have eB : insert E C₃ \ {E} = C₃ := by simp [hE]
  have hrem := hM.remove hS subset_rfl subset_rfl hf'm hEm hav
  rw [eA, eB] at hrem
  rcases hrem with hM1 | ⟨f, A₀, B₀, Ψ, hfN', hfA, hfN, hff, hM1, hM0, hA₀, hB₀, hf'A₀, hfA₀, hEB₀, hΨ, hΨE, hF⟩
  · exact ⟨hi, h1, N, hM1, T, hT, hG⟩
  let z : K₁ := toSub i hi l₀
  have hfin : Finite N := (hS.finite.subset hM.subset).to_subtype
  -- the group `π₁(Z)`, `Z = K₁ ∪ ⋃ A₀ ∪ ⋃ B₀`, is the quotient of `π₁(K₁)` by the entries other than `∂f'`
  have hN0 : N \ {f'} ⊆ insert f' C₂ := sdiff_subset.trans hM.subset
  obtain ⟨hpN, hkN⟩ := hS.pi_un I1 I2 hN0
  obtain ⟨hpZ, hbZ⟩ := hM0.pi I3 hS hA₀ hB₀ hpN
  have hs1 : K₁ ⊆ un K₁ (N \ {f'}) := subset_un _ _
  have hs2 : un K₁ (N \ {f'}) ⊆ un K₁ (A₀ ∪ B₀) := un_mono subset_rfl (hM0.subset.trans subset_union_left)
  have hs : K₁ ⊆ un K₁ (A₀ ∪ B₀) := subset_un _ _
  have hq : piMap hs z = (piMap hs2 _).comp (piMap hs1 z) := piMap_trans hs1 hs2 z
  have hsurj : Function.Surjective (piMap hs z) := by
    rw [hq]
    exact (hbZ hs2 _).2.comp (hkN hs1 z).1
  have hker : ∀ x, piMap hs z x = 1 → x ∈ Subgroup.normalClosure (⋃ e ∈ N \ {f'}, cls K₁ e z) := by
    intro x hx
    rw [← (hkN hs1 z).2, MonoidHom.mem_ker]
    refine (hbZ hs2 _).1 ?_
    rw [map_one, ← hx, hq]
    rfl
  -- the two free faces
  have hclZ := hS.isClosed_un₃ hM0 hA₀
  have hd : Disjoint (un K₁ (A₀ ∪ B₀)) f := hS.disjoint_un₂ hA₀ hB₀ hfA hfA₀
  have hd' : Disjoint (un K₁ (A₀ ∪ B₀)) f' := hS.disjoint_un₂ hA₀ hB₀ hf'm hf'A₀
  obtain ⟨Φ₁, hΦ₁, a₁⟩ := (hS.cell₂ f hfA).mono hs hclZ hd
  obtain ⟨Φ₂, hΦ₂, a₂⟩ := (hS.cell₂ f' hf'm).mono hs hclZ hd'
  have hclY : IsClosed ((un K₁ (A₀ ∪ B₀) ∪ f) ∪ (un K₁ (A₀ ∪ B₀) ∪ f')) := a₁.isClosed_union.union a₂.isClosed_union
  have hZE : Disjoint (un K₁ (A₀ ∪ B₀)) E := hS.disjoint_un₃ hA₀ hB₀ hEm hEB₀
  have hdY : Disjoint ((un K₁ (A₀ ∪ B₀) ∪ f) ∪ (un K₁ (A₀ ∪ B₀) ∪ f')) E :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hZE, hS.disj₂₃ f hfA E hEm⟩,
      disjoint_union_left.2 ⟨hZE, hS.disj₂₃ f' hf'm E hEm⟩⟩
  have hsub : un K₁ (insert f (insert f' A₀)) ⊆ (un K₁ (A₀ ∪ B₀) ∪ f) ∪ (un K₁ (A₀ ∪ B₀) ∪ f') := by
    rw [un_insert, un_insert]
    have : un K₁ A₀ ⊆ un K₁ (A₀ ∪ B₀) := un_mono subset_rfl subset_union_left
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl (this hx))
    · exact Or.inr (Or.inr hx)
    · exact Or.inl (Or.inr hx)
  have b₁ := hΨ.rebase hΨE hclY hdY fun x hx => hsub hx.2
  have b₂ := hΨ'.rebase hE' hclY hdY fun x hx => by
    rcases (hΨE ▸ hΨ.closure_subset : closure E ⊆ _) hx.1 with h | h
    · exact hsub h
    · exact absurd h (disjoint_left.1 hΨ'.disjoint hx.2 ∘ fun h => hE' ▸ h)
  have hff' : Disjoint (Φ₁ '' ball 0 1) (Φ₂ '' ball 0 1) := by
    rw [hΦ₁, hΦ₂]
    exact hS.disj₂ f hfA f' hf'm hff
  have hcls : cls (un K₁ (A₀ ∪ B₀)) f (Set.inclusion hs z) = cls (un K₁ (A₀ ∪ B₀)) f' (Set.inclusion hs z) := by
    rw [cls_eq I1 _ hΦ₁ a₁, cls_eq I1 _ hΦ₂ a₂]
    exact I5 X _ _ _ _ Φ₁ Φ₂ Ψ Ψ' a₁ a₂ hff' b₁ b₂ (hΦ₁ ▸ hF) (hΦ₂ ▸ hF') hpZ _
  -- the exchange of one entry
  obtain ⟨g, hg⟩ := cls_nonempty I1 z (hS.cell₂ f hfA)
  let n' : N := ⟨f', hfN'⟩
  have h2 : ConjInv (piMap hs z (T n')) (piMap hs z g) :=
    conjInv_of_cls I1 _ (cls_piMap z hs hclZ hd' (hT n')) (hcls ▸ cls_piMap z hs hclZ hd hg)
  obtain ⟨c, hc1, hc2⟩ : ∃ c, ConjInv (T n') c ∧ piMap hs z c = piMap hs z g := by
    rcases h2 with h2 | h2 <;> obtain ⟨x, hx⟩ := isConj_iff.1 h2 <;> obtain ⟨y, rfl⟩ := hsurj x
    · exact ⟨y * T n' * y⁻¹, Or.inl (isConj_iff.2 ⟨y, rfl⟩), by simpa using hx⟩
    · exact ⟨y * (T n')⁻¹ * y⁻¹, Or.inr (isConj_iff.2 ⟨y, rfl⟩), by simpa using hx⟩
  have h3 : ACEquivalent T (Function.update T n' c) := by
    refine ac_of_conj fun e => ?_
    by_cases he : e = n'
    · subst he
      rw [Function.update_self]
      exact hc1
    · rw [Function.update_of_ne he]
      exact Or.inl (IsConj.refl _)
  have h4 : c⁻¹ * g ∈ Subgroup.normalClosure (Function.update T n' c '' {n'}ᶜ) := by
    have h5 := hker (c⁻¹ * g) (by rw [map_mul, map_inv, hc2, inv_mul_cancel])
    refine (Subgroup.normalClosure_le_normal ?_) h5
    refine iUnion₂_subset fun e he b hb => ?_
    have hne : (⟨e, he.1⟩ : N) ≠ n' := fun h => he.2 (congrArg Subtype.val h)
    refine (conjInv_of_cls I1 z (hT ⟨e, he.1⟩) hb).mem (Subgroup.subset_normalClosure ⟨⟨e, he.1⟩, hne, ?_⟩)
    rw [Function.update_of_ne hne]
  have h6 : ACEquivalent T (Function.update T n' g) := by
    refine ac_trans h3 (ac_trans (ac_mul_mem _ n' h4) (ac_of_eq ?_))
    simp
  -- the bijection of the index sets
  let τ₁ : (N \ {f'} : Set (Set X)) ⊕ Unit ≃ N :=
    (((Equiv.Set.insert (a := f') (s := N \ {f'}) (fun h => h.2 rfl)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit _))).symm).trans (Equiv.subtypeEquivRight fun x => by
      rw [show insert f' (N \ {f'}) = N by simp [hfN']])
  let τ₂ : (N \ {f'} : Set (Set X)) ⊕ Unit ≃ (insert f (N \ {f'}) : Set (Set X)) :=
    ((Equiv.Set.insert (a := f) (s := N \ {f'}) (fun h => hfN h.1)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit _))).symm
  have t1 : ∀ n, (τ₁ (Sum.inl n) : Set X) = n := fun _ => rfl
  have t2 : ∀ u, τ₁ (Sum.inr u) = n' := fun _ => rfl
  have t3 : ∀ n, (τ₂ (Sum.inl n) : Set X) = n := fun _ => rfl
  have t4 : ∀ u, (τ₂ (Sum.inr u) : Set X) = f := fun _ => rfl
  let T' : ↥(insert f (N \ {f'}) : Set (Set X)) → FundamentalGroup K₁ z :=
    fun e => Function.update T n' g (τ₁ (τ₂.symm e))
  refine ⟨hi, h1, _, hM1, T', fun e => ?_, (hG.congr h6).iso (MulEquiv.refl _) (τ₁.symm.trans τ₂)
    (fun _ => rfl) fun n => by simp [T']⟩
  obtain ⟨a, rfl⟩ := τ₂.surjective e
  simp only [T', Equiv.symm_apply_apply]
  rcases a with n | u
  · have hne : τ₁ (Sum.inl n) ≠ n' := fun h => n.2.2 (congrArg Subtype.val h)
    rw [Function.update_of_ne hne, t3, ← t1]
    exact hT _
  · rw [t2, Function.update_self, t4]
    exact hg

end Good

end RelativeAC.Top
