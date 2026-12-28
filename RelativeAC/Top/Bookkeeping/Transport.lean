/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Bookkeeping.Good
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic

/-!
# Theorem A, part (i): transport along a closed embedding

`goodIn_image`: for a closed embedding `φ : X → X'` the property `GoodIn` holds for a system in `X` if and only if it holds
for the image system in `X'`. Characteristic maps play no role, since the cells are subsets.
-/

open Set Metric Topology

namespace RelativeAC.Top

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {φ : X → X'} {n : ℕ}

theorem AttachedCell.push (hφ : IsClosedEmbedding φ) {Z Y : Set X} {Φ : (Fin n → ℝ) → X}
    (h : AttachedCell Z Y Φ) : AttachedCell (φ '' Z) (φ '' Y) (φ ∘ Φ) where
  isClosed := hφ.isClosedMap _ h.isClosed
  continuousOn := hφ.continuous.comp_continuousOn h.continuousOn
  injOn := hφ.injective.comp_injOn h.injOn
  disjoint := by
    rw [image_comp]
    exact (disjoint_image_iff hφ.injective).2 h.disjoint
  mapsTo x hx := mem_image_of_mem φ (h.mapsTo hx)
  eq_union := by rw [h.eq_union, image_union, image_comp]

theorem AttachedCell.pull [T2Space X'] (hφ : IsClosedEmbedding φ) {Z e : Set X} {Φ' : (Fin n → ℝ) → X'}
    (h : AttachedCell (φ '' Z) (φ '' Z ∪ φ '' e) Φ') (he : Φ' '' ball 0 1 = φ '' e) (hZ : IsClosed Z) :
    ∃ Φ : (Fin n → ℝ) → X, (∀ x ∈ closedBall 0 1, φ (Φ x) = Φ' x) ∧ Φ '' ball 0 1 = e ∧
      AttachedCell Z (Z ∪ e) Φ := by
  have hex : ∀ x : Fin n → ℝ, ∃ y : X, x ∈ closedBall (0 : Fin n → ℝ) 1 → φ y = Φ' x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Fin n → ℝ) 1
    · have h1 : Φ' x ∈ φ '' Z ∪ φ '' e := by
        rcases (mem_closedBall.1 hx).lt_or_eq with h1 | h1
        · exact Or.inr (he ▸ ⟨x, h1, rfl⟩)
        · exact Or.inl (h.mapsTo h1)
      rw [← image_union] at h1
      obtain ⟨y, -, hy⟩ := h1
      exact ⟨y, fun _ => hy⟩
    · have : Nonempty X := by
        have : Φ' 0 ∈ φ '' e := he ▸ ⟨0, mem_ball_self one_pos, rfl⟩
        obtain ⟨y, -⟩ := this
        exact ⟨y⟩
      exact ⟨Classical.arbitrary X, fun h => absurd h hx⟩
  choose Φ hΦ using hex
  have hball : Φ '' ball 0 1 = e := by
    refine hφ.injective.image_injective ?_
    rw [← he, ← image_comp]
    exact image_congr fun x hx => hΦ x (ball_subset_closedBall hx)
  refine ⟨Φ, hΦ, hball, hZ, ?_, ?_, ?_, ?_, by rw [hball]⟩
  · rw [hφ.isInducing.continuousOn_iff]
    exact h.continuousOn.congr fun x hx => hΦ x hx
  · intro x hx y hy hxy
    refine h.injOn hx hy ?_
    rw [← hΦ x (ball_subset_closedBall hx), ← hΦ y (ball_subset_closedBall hy), hxy]
  · rw [hball, ← disjoint_image_iff hφ.injective, ← he]
    exact h.disjoint
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h.mapsTo hx
    rw [← hΦ x (sphere_subset_closedBall hx)] at hxy
    exact hφ.injective hxy ▸ hy

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem FreeFace.image_iff (hφ : Function.Injective φ) {U : Set X} {m : ℕ} {Ψ : (Fin (m + 1) → ℝ) → X}
    {Ψ' : (Fin (m + 1) → ℝ) → X'} (hΨ : ∀ x ∈ closedBall 0 1, φ (Ψ x) = Ψ' x) :
    FreeFace (φ '' U) Ψ' ↔ FreeFace U Ψ := by
  have h1 : ∀ (h : Cube (m + 1) ≃ₜ Cube (m + 1)) x, Ψ' (h x) = φ (Ψ (h x)) := fun h x => (hΨ _ (h x).2).symm
  unfold FreeFace
  refine exists_congr fun h => and_congr ?_ ?_
  · refine forall₂_congr fun x _ => ?_
    rw [h1, hφ.mem_set_image]
  · rw [forall_mem_image]
    refine forall₂_congr fun p _ => existsUnique_congr fun x => ?_
    rw [h1, hφ.eq_iff]

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem image_un (φ : X → X') (K₁ : Set X) (A : Set (Set X)) : φ '' un K₁ A = un (φ '' K₁) (image φ '' A) := by
  rw [un, un, image_union, sUnion_image, sUnion_eq_biUnion, image_iUnion₂]

theorem Matched.push (hφ : IsClosedEmbedding φ) {K₁ : Set X} {A B N : Set (Set X)} (h : Matched K₁ A B N) :
    Matched (φ '' K₁) (image φ '' A) (image φ '' B) (image φ '' N) := by
  have hinj := hφ.injective.image_injective
  induction h with
  | base A => rw [image_empty]; exact .base _
  | @step A B N f E Ψ h hf hE hΨ hE' hF ih =>
    rw [image_insert_eq, image_insert_eq]
    refine ih.step (Ψ := φ ∘ Ψ) (by rwa [hinj.mem_set_image]) (by rwa [hinj.mem_set_image]) ?_ ?_ ?_
    · have := hΨ.push hφ
      rwa [image_union, image_un, image_insert_eq] at this
    · rw [image_comp, hE']
    · exact (FreeFace.image_iff hφ.injective fun _ _ => rfl).2 hF

theorem Matched.pull [T2Space X] [T2Space X'] (hφ : IsClosedEmbedding φ) {K₁ : Set X} {C₂ C₃ : Set (Set X)}
    (hS : Sys K₁ C₂ C₃) {A' B' N' : Set (Set X')} (h : Matched (φ '' K₁) A' B' N') :
    ∀ A B, A' = image φ '' A → B' = image φ '' B → A ⊆ C₂ → ∃ N, N' = image φ '' N ∧ Matched K₁ A B N := by
  have hinj := hφ.injective.image_injective
  induction h with
  | base A' =>
    rintro A B rfl hB -
    obtain rfl : B = ∅ := by simpa using hB.symm
    exact ⟨A, rfl, .base A⟩
  | @step A' B' N' f' E' Ψ' h hf hE hΨ hE' hF ih =>
    intro A B hA hB hAC
    have key : ∀ (S : Set (Set X)) (S' : Set (Set X')) s', s' ∉ S' → insert s' S' = image φ '' S →
        ∃ s ∈ S, s' = φ '' s ∧ S' = image φ '' (S \ {s}) := by
      intro S S' s' hs' e
      obtain ⟨s, hs, rfl⟩ : s' ∈ image φ '' S := e ▸ mem_insert _ _
      refine ⟨s, hs, rfl, ?_⟩
      rw [image_sdiff hinj, ← e, image_singleton]
      simp [hs']
    obtain ⟨f, hfA, rfl, rfl⟩ := key A A' f' hf hA
    obtain ⟨E, hEB, rfl, rfl⟩ := key B B' E' hE hB
    obtain ⟨N, rfl, hN⟩ := ih _ _ rfl rfl (sdiff_subset.trans hAC)
    have eA : insert f (A \ {f}) = A := by simp [hfA]
    have eB : insert E (B \ {E}) = B := by simp [hEB]
    rw [← image_insert_eq, eA, ← image_un] at hΨ
    obtain ⟨Ψ, h1, h2, h3⟩ := hΨ.pull hφ hE' (hS.isClosed_un hAC)
    refine ⟨N, rfl, ?_⟩
    have := hN.step (f := f) (E := E) (Ψ := Ψ) (fun h => h.2 rfl) (fun h => h.2 rfl) (by rwa [eA]) h2
      ((FreeFace.image_iff hφ.injective h1).1 hF)
    rwa [eA, eB] at this

/-- `K₁ ≃ φ(K₁)`. -/
noncomputable def imageHomeo (hφ : IsClosedEmbedding φ) (K₁ : Set X) : K₁ ≃ₜ (φ '' K₁ : Set X') :=
  hφ.isEmbedding.homeomorphImage K₁

theorem cls_image (hφ : IsClosedEmbedding φ) {K₁ e : Set X} (z : K₁) {g : FundamentalGroup K₁ z}
    (hg : g ∈ cls K₁ e z) : FundamentalGroup.map (imageHomeo hφ K₁).toContinuousMap z g ∈
      cls (φ '' K₁) (φ '' e) (imageHomeo hφ K₁ z) := by
  obtain ⟨Φ, he, h, h1⟩ := hg
  have h' := h.push hφ
  rw [image_union] at h'
  exact ⟨φ ∘ Φ, by rw [image_comp, he], h', bdryClass_map h h' (imageHomeo hφ K₁).toContinuousMap (ContinuousMap.ext fun _ => rfl) z h1⟩

/-- See the head of the file. -/
theorem goodIn_image [T2Space X] [T2Space X'] (I1 : CellClassStatement) (hφ : IsClosedEmbedding φ)
    {G κ : Type} [Group G] [DecidableEq κ] {P : κ → G} {L : Type}
    [TopologicalSpace L] {l₀ : L} (ε : G ≃* FundamentalGroup L l₀) (i : C(L, X)) (i' : C(L, X'))
    (hii : ∀ l, i' l = φ (i l)) {K₁ : Set X} {C₂ C₃ : Set (Set X)} (hS : Sys K₁ C₂ C₃) :
    GoodIn P ε i K₁ C₂ C₃ ↔ GoodIn P ε i' (φ '' K₁) (image φ '' C₂) (image φ '' C₃) := by
  classical
  obtain rfl : i' = (⟨φ, hφ.continuous⟩ : C(X, X')).comp i := ContinuousMap.ext hii
  have hinj := hφ.injective.image_injective
  have hii : (∀ l, i l ∈ K₁) ↔ ∀ l, ((⟨φ, hφ.continuous⟩ : C(X, X')).comp i) l ∈ φ '' K₁ :=
    forall_congr' fun l => (hφ.injective.mem_set_image).symm
  let ψ := imageHomeo hφ K₁
  have key : ∀ (hi : ∀ l, i l ∈ K₁) (hi' : ∀ l, ((⟨φ, hφ.continuous⟩ : C(X, X')).comp i) l ∈ φ '' K₁)
      [PathConnectedSpace K₁] [PathConnectedSpace (φ '' K₁ : Set X')] (N : Set (Set X)) (_ : N ⊆ C₂)
      (T : N → FundamentalGroup K₁ (toSub i hi l₀)) (_ : ∀ e : N, T e ∈ cls K₁ (e : Set X) (toSub i hi l₀))
      (T' : ↥(image φ '' N) → FundamentalGroup (φ '' K₁ : Set X') (toSub _ hi' l₀))
      (_ : ∀ e : ↥(image φ '' N), T' e ∈ cls (φ '' K₁) (e : Set X') (toSub _ hi' l₀)),
      AlgGood P (jj ε i hi) T ↔ AlgGood P (jj ε _ hi') T' := by
    intro hi hi' _ _ N hN T hT T' hT'
    have : Finite ↥(image φ '' N) := ((hS.finite.subset hN).image _).to_subtype
    let E : FundamentalGroup K₁ (toSub i hi l₀) ≃* FundamentalGroup (φ '' K₁ : Set X') (toSub _ hi' l₀) :=
      FundamentalGroup.homeomorphMulEquiv ψ (toSub i hi l₀)
    have hE : ∀ g, E g = FundamentalGroup.map ψ.toContinuousMap (toSub i hi l₀) g :=
      fun g => (FundamentalGroup.homeomorphMulEquiv_apply _ _ _).trans
        (DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl _) g)
    let τ : N ≃ ↥(image φ '' N) := Equiv.Set.image (image φ) N hinj
    let T'' : ↥(image φ '' N) → FundamentalGroup (φ '' K₁ : Set X') (toSub _ hi' l₀) := fun e => E (T (τ.symm e))
    have hT'' : ∀ e : ↥(image φ '' N), T'' e ∈ cls (φ '' K₁) (e : Set X') (toSub _ hi' l₀) := by
      intro e
      obtain ⟨a, rfl⟩ := τ.surjective e
      simp only [T'', Equiv.symm_apply_apply]
      rw [hE]
      exact cls_image hφ _ (hT a)
    have hj : ∀ x, jj ε _ hi' x = E (jj ε i hi x) := fun x =>
      (DFunLike.congr_fun (FundamentalGroup.map_comp ψ.toContinuousMap (toSub i hi) l₀) (ε x)).trans (hE _).symm
    have h2 : AlgGood P (jj ε _ hi') T'' ↔ AlgGood P (jj ε _ hi') T' :=
      ⟨fun h => h.congr (ac_of_cls I1 hT'' hT'), fun h => h.congr (ac_of_cls I1 hT' hT'')⟩
    rw [← h2]
    constructor
    · exact fun h => h.iso E τ hj fun a => by simp [T'']
    · exact fun h => h.iso E.symm τ.symm (fun x => E.eq_symm_apply.2 (hj x).symm) fun a =>
        (E.symm_apply_apply _).symm
  constructor
  · rintro ⟨hi, h1, N, hM, T, hT, hG⟩
    have h1' : PathConnectedSpace (φ '' K₁ : Set X') := ψ.surjective.pathConnectedSpace ψ.continuous
    have hM' := hM.push hφ
    choose T' hT' using fun n : ↥(image φ '' N) => show (cls (φ '' K₁) (n : Set X') (toSub _ (hii.1 hi) l₀)).Nonempty by
      obtain ⟨_, a, ha, rfl⟩ := n
      obtain ⟨g, hg⟩ := cls_nonempty I1 (toSub i hi l₀) (hS.cell₂ a (hM.subset ha))
      exact ⟨_, cls_image hφ _ hg⟩
    exact ⟨hii.1 hi, h1', _, hM', T', hT', (key hi _ N hM.subset T hT T' hT').1 hG⟩
  · rintro ⟨hi', h1', N', hM', T', hT', hG⟩
    have hi := hii.2 hi'
    have h1 : PathConnectedSpace K₁ := ψ.symm.surjective.pathConnectedSpace ψ.symm.continuous
    obtain ⟨N, rfl, hM⟩ := hM'.pull hφ hS _ _ rfl rfl subset_rfl
    choose T hT using fun n : N => cls_nonempty I1 (toSub i hi l₀) (hS.cell₂ n (hM.subset n.2))
    exact ⟨hi, h1, N, hM, T, hT, (key hi hi' N hM.subset T hT T' hT').2 hG⟩

end RelativeAC.Top
