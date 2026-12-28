/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimFour.Attach
import RelativeAC.Top.DimFour.Drum

/-!
# The deformation from two homotopic drums

`X₁` and `X₂` are subcomplexes of the 2-dimensional complex `Y` over `L`,
each of them has all cells of `Y` but one: `X₁` does not contain the cell `f₂`, and `X₂` does not contain `f₁`. If the boundary
maps of `f₂` and `f₁` are homotopic by a homotopy in `X₁` and by a homotopy in `X₂`, and the two are homotopic in `Y`
relative to the ends, then `X₁` and `X₂` are related by a 4-deformation (`deforms_of_homotopies`).
-/

open Set Metric Topology Topology.RelCWComplex

local notation "I" => unitInterval

namespace RelativeAC.Top

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)] [CompactSpace L]

theorem lowerFace_eq_sidePt {n : ℕ} (t : Fin n → ℝ) : lowerFace t = sidePt t 0 := by
  simp [lowerFace, sidePt]

theorem upperFace_eq_sidePt {n : ℕ} (t : Fin n → ℝ) : upperFace t = sidePt t 1 := by
  rw [upperFace, sidePt]; congr 1; norm_num

section

variable {X Y Z : CWOver L} {m : ℕ} {ε : CellEmb X Y} {f : Y.Cell m} {β : CellEmb Y Z} {E : Z.Cell (m + 1)}
  {φ : C(sphere (0 : Fin (m + 1) → ℝ) 1, Y.carrier)}

/-- A new cell with a drum as boundary map: the new face is the lower one. -/
theorem expansion_lower (hf : CellEmb.OneMore ε f) (hE : IsAttach β E φ)
    (h₁ : ∀ x (t : Cube m), x.1 = lowerFace t → φ x = Y.char f t)
    (h₂ : ∀ x (t : Cube m), x.1 = upperFace t → φ x ∈ range ε.f)
    (h₃ : ∀ x s (t : sphere (0 : Fin m → ℝ) 1), x.1 = sidePt t s → φ x ∈ range ε.f) :
    ElementaryExpansion m X Z := by
  classical
  let φ' : (Fin (m + 1) → ℝ) → Y.carrier := fun x =>
    if hx : x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 then φ ⟨x, hx⟩ else Y.char f 0
  have hφ' (x) (hx : x ∈ sphere (0 : Fin (m + 1) → ℝ) 1) : φ' x = φ ⟨x, hx⟩ := dite_eq_left hx
  refine elementaryExpansion_of_pair ε hf β hE.one φ' (fun x hx => ?_) (Homeomorph.refl _) (fun x t ht hxt => ?_)
    fun x hx => ?_
  · rw [hφ' x hx]
    exact hE.bd ⟨x, hx⟩
  · have hx : x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 :=
      hxt ▸ face_mem_sphere ⟨t, ball_subset_closedBall ht⟩ (by simp)
    exact (hφ' x.1 hx).trans (h₁ ⟨x.1, hx⟩ ⟨t, ball_subset_closedBall ht⟩ hxt)
  · have e : φ' (Homeomorph.refl _ x).1 = φ ⟨x.1, hx⟩ := hφ' x.1 hx
    rw [e]
    rcases sphere_cases ⟨x.1, hx⟩ with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨s, t, ht⟩
    · rcases (mem_closedBall.1 t.2).lt_or_eq with h | h
      · exact Or.inl ⟨t, h, ht⟩
      · exact Or.inr (h₃ _ 0 ⟨t.1, h⟩ (ht.trans (lowerFace_eq_sidePt _)))
    · exact Or.inr (h₂ _ t ht)
    · exact Or.inr (h₃ _ s t ht)

/-- The same with the upper face. -/
theorem expansion_upper (hf : CellEmb.OneMore ε f) (hE : IsAttach β E φ)
    (h₁ : ∀ x (t : Cube m), x.1 = upperFace t → φ x = Y.char f t)
    (h₂ : ∀ x (t : Cube m), x.1 = lowerFace t → φ x ∈ range ε.f)
    (h₃ : ∀ x s (t : sphere (0 : Fin m → ℝ) 1), x.1 = sidePt t s → φ x ∈ range ε.f) :
    ElementaryExpansion m X Z := by
  classical
  let φ' : (Fin (m + 1) → ℝ) → Y.carrier := fun x =>
    if hx : x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 then φ ⟨x, hx⟩ else Y.char f 0
  have hφ' (x) (hx : x ∈ sphere (0 : Fin (m + 1) → ℝ) 1) : φ' x = φ ⟨x, hx⟩ := dite_eq_left hx
  refine elementaryExpansion_of_pair ε hf β hE.one φ' (fun x hx => ?_) reflect (fun x t ht hxt => ?_)
    fun x hx => ?_
  · rw [hφ' x hx]
    exact hE.bd ⟨x, hx⟩
  · have hx' := reflect_lowerFace hxt
    have hx : (reflect x).1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 :=
      hx' ▸ face_mem_sphere ⟨t, ball_subset_closedBall ht⟩ (by simp)
    exact (hφ' _ hx).trans (h₁ ⟨_, hx⟩ ⟨t, ball_subset_closedBall ht⟩ hx')
  · have hx' : (reflect x).1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 := (homeo_mem_sphere reflect x).2 hx
    rw [hφ' _ hx']
    rcases sphere_cases ⟨(reflect x).1, hx'⟩ with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨s, t, ht⟩
    · exact Or.inr (h₂ _ t ht)
    · rcases (mem_closedBall.1 t.2).lt_or_eq with h | h
      · exact Or.inl ⟨t, h, reflect_upperFace ht⟩
      · exact Or.inr (h₃ _ 1 ⟨t.1, h⟩ (ht.trans (upperFace_eq_sidePt _)))
    · exact Or.inr (h₃ _ s t ht)

end

omit [CompactSpace L] in
/-- One more cell of dimension `m` does not change the bound `m < n` for the dimensions. -/
theorem CellEmb.OneMore.isEmpty_cell {K K' : CWOver L} {β : CellEmb K K'} {m n : ℕ} {E : K'.Cell m}
    (h : CellEmb.OneMore β E) (hm : m < n) (hK : ∀ k, n ≤ k → IsEmpty (K.Cell k)) (k : ℕ) (hk : n ≤ k) :
    IsEmpty (K'.Cell k) := by
  refine ⟨fun e => ?_⟩
  rcases h.2 k e with ⟨e₀, -⟩ | he
  · exact (hK k hk).false e₀
  · have : k = m := congrArg Sigma.fst he
    omega

/-- **The deformation.** -/
theorem deforms_of_homotopies (hL₃ : ∀ y : L, y ∈ (skeletonLT (univ : Set L) (3 : ℕ) : Set L))
    (hL₄ : ∀ y : L, y ∈ (skeletonLT (univ : Set L) (4 : ℕ) : Set L)) {X₁ X₂ Y : CWOver L}
    (ε₁ : CellEmb X₁ Y) (ε₂ : CellEmb X₂ Y) {f₁ f₂ : Y.Cell 2} (hf : f₁ ≠ f₂) (h₁ : CellEmb.OneMore ε₁ f₂)
    (h₂ : CellEmb.OneMore ε₂ f₁) (hY : ∀ k, 3 ≤ k → IsEmpty (Y.Cell k))
    (H : C((I × I) × sphere (0 : Fin 2 → ℝ) 1, Y.carrier))
    (H₀ : ∀ s t, H ((0, s), t) ∈ range ε₁.f) (H₁ : ∀ s t, H ((1, s), t) ∈ range ε₂.f)
    (Hlo : ∀ r t, H ((r, 0), t) = Y.char f₂ t) (Hhi : ∀ r t, H ((r, 1), t) = Y.char f₁ t) :
    Deforms 4 X₁ X₂ := by
  have hf₁ : f₁ ∈ range (ε₁.α 2) := (h₁.2 2 f₁).resolve_right fun h => hf (eq_of_heq (Sigma.mk.inj h).2)
  have hf₂ : f₂ ∈ range (ε₂.α 2) := (h₂.2 2 f₂).resolve_right fun h => hf (eq_of_heq (Sigma.mk.inj h).2).symm
  have hr₁ (t : Cube 2) : Y.char f₁ t ∈ range ε₁.f := by
    obtain ⟨e, rfl⟩ := hf₁
    exact ε₁.char_mem_range e t.2
  have hr₂ (t : Cube 2) : Y.char f₂ t ∈ range ε₂.f := by
    obtain ⟨e, rfl⟩ := hf₂
    exact ε₂.char_mem_range e t.2
  -- the drums, and the two complexes with one 3-cell
  obtain ⟨D, D₁, D₂, D₃⟩ := exists_drum (cubeMap Y f₂) (cubeMap Y f₁) H Hlo Hhi
  let φ (r : I) : C(sphere (0 : Fin 3 → ℝ) 1, Y.carrier) := D.comp ⟨fun x => (r, x), by fun_prop⟩
  have hφ (r x) : φ r x ∈ (skeletonLT (univ : Set Y.carrier) (3 : ℕ) : Set Y.carrier) :=
    CWOver.mem_skeletonLT_of_dim Y hY _
  obtain ⟨Z₁, β₁, E₁, hE₁⟩ := exists_attach Y 3 (φ 0) (hφ 0) hL₃
  obtain ⟨Z₂, β₂, E₂, hE₂⟩ := exists_attach Y 3 (φ 1) (hφ 1) hL₃
  have s₁ : ElementaryExpansion 2 X₁ Z₁ := expansion_lower h₁ hE₁ (fun x t hx => D₁ 0 x t hx)
    (fun x t hx => (D₂ 0 x t hx).symm ▸ hr₁ t) fun x s t hx => (D₃ 0 x s t hx).symm ▸ H₀ s t
  have s₂ : ElementaryExpansion 2 X₂ Z₂ := expansion_upper h₂ hE₂ (fun x t hx => D₂ 1 x t hx)
    (fun x t hx => (D₁ 1 x t hx).symm ▸ hr₂ t) fun x s t hx => (D₃ 1 x s t hx).symm ▸ H₁ s t
  -- the complex with both 3-cells
  obtain ⟨W, ω₁, G₂, hG₂⟩ := exists_attach Z₁ 3 (β₁.f.comp (φ 1)) (fun x => β₁.mem_skeletonLT (hφ 1 x)) hL₃
  obtain ⟨ω₂, hω, hωα, hωE⟩ := exists_lift hE₂ (ω₁.comp β₁) (E' := G₂)
    (fun ⟨e, he⟩ => hG₂.one.1 ⟨_, he⟩) hG₂.bd
  have hω' (p : Y.carrier) : ω₂.f (β₂.f p) = ω₁.f (β₁.f p) := hω p
  -- the cells of `W`, from the side of `Z₂`
  have o₂ : CellEmb.OneMore ω₂ (ω₁.α 3 E₁) := by
    constructor
    · rintro ⟨e, he⟩
      rcases hE₂.one.2 3 e with ⟨e₀, rfl⟩ | h
      · rw [hωα] at he
        exact hE₁.one.1 ⟨e₀, ω₁.inj 3 he⟩
      · obtain rfl : e = E₂ := eq_of_heq (Sigma.mk.inj h).2
        rw [hωE] at he
        exact hG₂.one.1 ⟨_, he.symm⟩
    · intro k e
      rcases hG₂.one.2 k e with ⟨e, rfl⟩ | h
      · rcases hE₁.one.2 k e with ⟨e, rfl⟩ | h
        · exact Or.inl ⟨_, hωα k e⟩
        · cases h
          exact Or.inr rfl
      · cases h
        exact Or.inl ⟨_, hωE⟩
  -- the 4-cell
  have hW : ∀ k, 4 ≤ k → IsEmpty (W.Cell k) :=
    hG₂.one.isEmpty_cell (by norm_num) (hE₁.one.isEmpty_cell (by norm_num) fun k hk => hY k (by omega))
  let S : C((Unit × I) × sphere (0 : Fin 3 → ℝ) 1, W.carrier) :=
    (ω₁.f.comp (β₁.f.comp D)).comp ⟨fun q => (q.1.2, q.2), by fun_prop⟩
  have hlo (x : sphere (0 : Fin 3 → ℝ) 1) : W.char (ω₁.α 3 E₁) x = ω₁.f (β₁.f (D (0, x))) := by
    rw [← ω₁.char 3 E₁ x (sphere_subset_closedBall x.2), hE₁.bd x]
    rfl
  obtain ⟨Ψ, Ψ₁, Ψ₂, Ψ₃⟩ := exists_drum (P := Unit) (cubeMap W (ω₁.α 3 E₁)) (cubeMap W G₂) S
    (fun _ x => (hlo x).symm) fun _ x => (hG₂.bd x).symm
  let ψ : C(sphere (0 : Fin 4 → ℝ) 1, W.carrier) := Ψ.comp ⟨fun x => ((), x), by fun_prop⟩
  obtain ⟨T, τ, F, hF⟩ := exists_attach W 4 ψ (fun x => CWOver.mem_skeletonLT_of_dim W hW _) hL₄
  have t₁ : ElementaryExpansion 3 Z₁ T := expansion_upper hG₂.one hF (fun x t hx => Ψ₂ () x t hx)
    (fun x t hx => (Ψ₁ () x t hx).symm ▸ ω₁.char_mem_range E₁ t.2)
    fun x s t hx => (Ψ₃ () x s t hx).symm ▸ ⟨_, rfl⟩
  have t₂ : ElementaryExpansion 3 Z₂ T := expansion_lower o₂ hF (fun x t hx => Ψ₁ () x t hx)
    (fun x t hx => (Ψ₂ () x t hx).symm ▸ hωE ▸ ω₂.char_mem_range E₂ t.2)
    fun x s t hx => (Ψ₃ () x s t hx).symm ▸ ⟨β₂.f (D (s, t)), hω' _⟩
  have r {k : ℕ} (hk : k + 1 ≤ 4) {A B : CWOver L} (h : ElementaryExpansion k A B) : Deforms 4 A B :=
    .rel _ _ (Or.inr ⟨k, hk, h⟩)
  exact ((r (by norm_num) s₁).trans _ _ _ (r le_rfl t₁)).trans _ _ _
    (((r (by norm_num) s₂).trans _ _ _ (r le_rfl t₂)).symm _ _)

end RelativeAC.Top
