/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.TopStatement
import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
import TauCeti.Topology.CWComplex.Abstract.Classical
import RelativeAC.Top.Edge.CubeRetract
import TauCeti.Topology.CWComplex.Classical.Finite

/-!
# Inclusions of subcomplexes, and the expansion lemma

`CellEmb K K'` is a map `K → K'` over `L` which carries
characteristic maps to characteristic maps, injectively on cells. It is a closed embedding if `K` is compact
(`CellEmb.isClosedEmbedding`), `CellularOver`, and the complement of its image is the union of the other open cells.

`elementaryExpansion_of_pair`: if `Y` has one cell `f` more than `X`, and `Z` arises from `Y` by a cell `E` whose attaching
map is `f` on the lower face of the cube (up to a homeomorphism of the cube) and maps all other points into `X`, then `Z`
is an elementary expansion of `X`.
-/

open Set Metric Topology Topology.RelCWComplex

namespace RelativeAC.Top

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]

namespace CWOver

variable (K : CWOver L)

/-- Every point is in `L` or in an open cell. -/
theorem cover (p : K.carrier) : p ∈ range K.incl ∨ ∃ m, ∃ e : K.Cell m, p ∈ K.openCell e := by
  have h := RelCWComplex.union_iUnion_openCell_eq_complex (C := (univ : Set K.carrier)) (D := range K.incl)
  have hp : p ∈ range K.incl ∪ ⋃ (n : ℕ) (j : K.Cell n), K.openCell j := h ▸ mem_univ p
  simpa only [mem_union, mem_iUnion] using hp

theorem notMem_base {m : ℕ} (e : K.Cell m) {p : K.carrier} (h : p ∈ K.openCell e) : p ∉ range K.incl :=
  disjoint_left.1 (RelCWComplex.disjointBase m e) h

theorem cell_eq {m n : ℕ} {e : K.Cell m} {e' : K.Cell n} {p : K.carrier} (h : p ∈ K.openCell e)
    (h' : p ∈ K.openCell e') : (⟨m, e⟩ : Σ n, K.Cell n) = ⟨n, e'⟩ :=
  RelCWComplex.eq_of_not_disjoint_openCell fun hd => disjoint_left.1 hd h h'

theorem compactSpace [CompactSpace L] : CompactSpace K.carrier := by
  have hf := K.finite
  have := RelCWComplex.finite_cells_of_finite (C := (univ : Set K.carrier)) (D := range K.incl)
  have h := RelCWComplex.union (C := (univ : Set K.carrier)) (D := range K.incl)
  have h' : (range K.incl ∪ ⋃ c : (Σ n, K.Cell n), RelCWComplex.closedCell c.1 c.2) = univ := by
    refine Eq.trans ?_ h
    rw [iUnion_sigma]
  refine ⟨h' ▸ (isCompact_range K.incl.continuous).union (isCompact_iUnion fun c => ?_)⟩
  exact RelCWComplex.isCompact_closedCell

theorem char_mem_openCell {m : ℕ} (e : K.Cell m) {x : Fin m → ℝ} (hx : x ∈ ball (0 : Fin m → ℝ) 1) :
    K.char e x ∈ K.openCell e := ⟨x, hx, rfl⟩

theorem char_injOn {m : ℕ} (e : K.Cell m) : InjOn (K.char e) (ball 0 1) := by
  have := (RelCWComplex.map (C := (univ : Set K.carrier)) m e).injOn
  rwa [RelCWComplex.source_eq] at this

theorem continuousOn_char {m : ℕ} (e : K.Cell m) : ContinuousOn (K.char e) (closedBall 0 1) :=
  RelCWComplex.continuousOn m e

/-- If all cells have dimension less than `n`, the lower skeleton is everything. -/
theorem mem_skeletonLT_of_dim {n : ℕ} (h : ∀ m, n ≤ m → IsEmpty (K.Cell m)) (p : K.carrier) :
    p ∈ (skeletonLT (univ : Set K.carrier) n : Set K.carrier) := by
  refine RelCWComplex.mem_skeletonLT_iff.2 ((CWOver.cover K p).imp id ?_)
  rintro ⟨m, e, he⟩
  exact ⟨m, by exact_mod_cast not_le.1 fun hm => (h m hm).false e, e, he⟩

end CWOver

/-- A map over `L` which carries characteristic maps to characteristic maps, injectively on cells. -/
structure CellEmb (K K' : CWOver L) where
  f : C(K.carrier, K'.carrier)
  α : ∀ m, K.Cell m → K'.Cell m
  inj : ∀ m, Function.Injective (α m)
  base : ∀ y, f (K.incl y) = K'.incl y
  char : ∀ m (e : K.Cell m), ∀ x ∈ closedBall (0 : Fin m → ℝ) 1, f (K.char e x) = K'.char (α m e) x

namespace CellEmb

variable {K K' K'' : CWOver L}

/-- The composition. -/
def comp (δ : CellEmb K' K'') (ε : CellEmb K K') : CellEmb K K'' where
  f := δ.f.comp ε.f
  α m e := δ.α m (ε.α m e)
  inj m := (δ.inj m).comp (ε.inj m)
  base y := by rw [ContinuousMap.comp_apply, ε.base, δ.base]
  char m e x hx := by rw [ContinuousMap.comp_apply, ε.char m e x hx, δ.char m _ x hx]

variable (ε : CellEmb K K')

theorem image_openCell {m : ℕ} (e : K.Cell m) : ε.f '' K.openCell e = K'.openCell (ε.α m e) := by
  ext p
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (ε.char m e x (ball_subset_closedBall hx)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, ε.char m e x (ball_subset_closedBall hx)⟩

theorem mem_openCell {m : ℕ} {e : K.Cell m} {p : K.carrier} (h : p ∈ K.openCell e) :
    ε.f p ∈ K'.openCell (ε.α m e) := ε.image_openCell e ▸ mem_image_of_mem _ h

theorem cellularOver : CellularOver K K' ε.f := ⟨ε.base, fun m e => ⟨ε.α m e, ε.image_openCell e⟩⟩

theorem injective : Function.Injective ε.f := by
  intro p q h
  rcases CWOver.cover K p with ⟨y, rfl⟩ | ⟨m, e, x, hx, rfl⟩ <;>
    rcases CWOver.cover K q with ⟨y', rfl⟩ | ⟨m', e', x', hx', rfl⟩
  · rw [ε.base, ε.base] at h
    rw [K'.isClosedEmbedding_incl.injective h]
  · exact (CWOver.notMem_base K' _ (ε.mem_openCell ⟨x', hx', rfl⟩) ⟨y, by rw [← h, ε.base]⟩).elim
  · exact (CWOver.notMem_base K' _ (ε.mem_openCell ⟨x, hx, rfl⟩) ⟨y', by rw [h, ε.base]⟩).elim
  · have h₁ := ε.mem_openCell (e := e) ⟨x, hx, rfl⟩
    have h₂ := ε.mem_openCell (e := e') ⟨x', hx', rfl⟩
    rw [← h] at h₂
    have h₃ := CWOver.cell_eq K' h₁ h₂
    obtain rfl : m = m' := congrArg Sigma.fst h₃
    obtain rfl : e = e' := ε.inj m (eq_of_heq (Sigma.mk.inj h₃).2)
    change ε.f (K.char e x) = ε.f (K.char e x') at h
    rw [ε.char m e x (ball_subset_closedBall hx), ε.char m e x' (ball_subset_closedBall hx')] at h
    rw [CWOver.char_injOn K' _ hx hx' h]

theorem isClosedEmbedding [CompactSpace L] : IsClosedEmbedding ε.f :=
  have := CWOver.compactSpace K
  ε.f.continuous.isClosedEmbedding ε.injective

/-- The image contains the cells `α e` and no point of another cell. -/
theorem mem_range_iff {m : ℕ} {e' : K'.Cell m} {p : K'.carrier} (h : p ∈ K'.openCell e') :
    p ∈ range ε.f ↔ e' ∈ range (ε.α m) := by
  constructor
  · rintro ⟨q, rfl⟩
    rcases CWOver.cover K q with ⟨y, rfl⟩ | ⟨n, e, he⟩
    · exact (CWOver.notMem_base K' _ h ⟨y, (ε.base y).symm⟩).elim
    · have h₃ := CWOver.cell_eq K' (ε.mem_openCell he) h
      obtain rfl : n = m := congrArg Sigma.fst h₃
      exact ⟨e, eq_of_heq (Sigma.mk.inj h₃).2⟩
  · rintro ⟨e, rfl⟩
    rw [← ε.image_openCell] at h
    exact image_subset_range _ _ h

theorem base_mem_range (y : L) : K'.incl y ∈ range ε.f := ⟨_, ε.base y⟩

theorem char_mem_range {m : ℕ} (e : K.Cell m) {x : Fin m → ℝ} (hx : x ∈ closedBall (0 : Fin m → ℝ) 1) :
    K'.char (ε.α m e) x ∈ range ε.f := ⟨_, ε.char m e x hx⟩

theorem mem_skeletonLT {n : ℕ} {p : K.carrier} (hp : p ∈ (skeletonLT (univ : Set K.carrier) n : Set K.carrier)) :
    ε.f p ∈ (skeletonLT (univ : Set K'.carrier) n : Set K'.carrier) := by
  rcases RelCWComplex.mem_skeletonLT_iff.1 hp with ⟨y, rfl⟩ | ⟨m, hm, e, he⟩
  · exact RelCWComplex.mem_skeletonLT_iff.2 (Or.inl ⟨y, (ε.base y).symm⟩)
  · exact RelCWComplex.mem_skeletonLT_iff.2 (Or.inr ⟨m, hm, _, ε.mem_openCell he⟩)

/-- The cells of `K'` are the cells of `K` and one further cell `f`. -/
def OneMore (ε : CellEmb K K') {m : ℕ} (f : K'.Cell m) : Prop :=
  f ∉ range (ε.α m) ∧ ∀ n (e : K'.Cell n), e ∈ range (ε.α n) ∨ (⟨n, e⟩ : Σ n, K'.Cell n) = ⟨m, f⟩

theorem OneMore.compl_range {m : ℕ} {f : K'.Cell m} (h : OneMore ε f) : (range ε.f)ᶜ = K'.openCell f := by
  ext p
  constructor
  · intro hp
    rcases CWOver.cover K' p with ⟨y, rfl⟩ | ⟨n, e, he⟩
    · exact (hp (ε.base_mem_range y)).elim
    · rcases h.2 n e with h' | h'
      · exact (hp ((ε.mem_range_iff he).2 h')).elim
      · cases h'
        exact he
  · exact fun hp hp' => h.1 ((ε.mem_range_iff hp).1 hp')

end CellEmb

theorem CellEmb.OneMore.mem_openCell_iff {K K' : CWOver L} {ε : CellEmb K K'} {m : ℕ} {f : K'.Cell m}
    (h : CellEmb.OneMore ε f) (p : K'.carrier) : p ∈ K'.openCell f ↔ p ∉ range ε.f := by
  rw [← CellEmb.OneMore.compl_range ε h, mem_compl_iff]

/-- **The expansion lemma.** -/
theorem elementaryExpansion_of_pair [CompactSpace L] {X Y Z : CWOver L} {m : ℕ} (ε : CellEmb X Y) {f : Y.Cell m}
    (hf : CellEmb.OneMore ε f) (β : CellEmb Y Z) {E : Z.Cell (m + 1)} (hE : CellEmb.OneMore β E)
    (φ : (Fin (m + 1) → ℝ) → Y.carrier)
    (hφ : ∀ x ∈ sphere (0 : Fin (m + 1) → ℝ) 1, Z.char E x = β.f (φ x))
    (h : Cube (m + 1) ≃ₜ Cube (m + 1))
    (h₁ : ∀ x : Cube (m + 1), ∀ t ∈ ball (0 : Fin m → ℝ) 1, x.1 = lowerFace t → φ (h x) = Y.char f t)
    (h₂ : ∀ x : Cube (m + 1), x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1 →
      (∃ t ∈ ball (0 : Fin m → ℝ) 1, x.1 = lowerFace t) ∨ φ (h x) ∈ range ε.f) :
    ElementaryExpansion m X Z := by
  have key (x : Cube (m + 1)) (hx : x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1) :
      Z.char E (h x) = β.f (φ (h x)) := hφ _ ((homeo_mem_sphere h x).2 hx)
  have hmem (p : Y.carrier) : β.f p ∈ Z.openCell (β.α m f) ↔ p ∈ Y.openCell f := by
    rw [← β.image_openCell, β.injective.mem_set_image]
  have hiff (x : Cube (m + 1)) (hx : x.1 ∈ sphere (0 : Fin (m + 1) → ℝ) 1) :
      φ (h x) ∈ Y.openCell f ↔ ∃ t ∈ ball (0 : Fin m → ℝ) 1, x.1 = lowerFace t := by
    constructor
    · intro hp
      refine (h₂ x hx).resolve_right fun hr => ?_
      exact (hf.mem_openCell_iff _).1 hp hr
    · rintro ⟨t, ht, hxt⟩
      rw [h₁ x t ht hxt]
      exact ⟨t, ht, rfl⟩
  refine ⟨(β.comp ε).f, (β.comp ε).isClosedEmbedding, (β.comp ε).cellularOver, β.α m f, E, ?_, h, ?_, ?_⟩
  · ext p
    by_cases hp : p ∈ range β.f
    · obtain ⟨q, rfl⟩ := hp
      have hq : β.f q ∉ Z.openCell E := by
        rw [hE.mem_openCell_iff]
        exact fun h => h ⟨q, rfl⟩
      have h₃ : β.f q ∈ range (β.comp ε).f ↔ q ∈ range ε.f := by
        change β.f q ∈ range (β.f ∘ ε.f) ↔ _
        rw [range_comp, β.injective.mem_set_image]
      rw [mem_compl_iff, h₃, mem_union, hmem, hf.mem_openCell_iff]
      exact ⟨Or.inl, fun h => h.resolve_right hq⟩
    · have hp' : p ∈ Z.openCell E := (hE.mem_openCell_iff _).2 hp
      refine ⟨fun _ => Or.inr hp', fun _ => ?_⟩
      rintro ⟨q, rfl⟩
      exact hp ⟨_, rfl⟩
  · intro x hx
    rw [key x hx, hmem, hiff x hx]
  · intro p hp
    rw [← β.image_openCell] at hp
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
    have hs : lowerFace t ∈ sphere (0 : Fin (m + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_eq_max, ini_lowerFace, last_lowerFace, abs_neg, abs_one]
      exact max_eq_right (mem_ball_zero_iff.1 ht).le
    let x₀ : Cube (m + 1) := ⟨lowerFace t, sphere_subset_closedBall hs⟩
    have e₀ : φ (h x₀) = Y.char f t := h₁ x₀ t ht rfl
    have e₁ : Z.char E (h x₀) = β.f (Y.char f t) := (key x₀ hs).trans (congrArg β.f e₀)
    refine ⟨x₀, ⟨hs, e₁⟩, ?_⟩
    rintro x ⟨hx, hxp⟩
    have h₄ : φ (h x) = Y.char f t := β.injective ((key x hx).symm.trans hxp)
    have h₅ : φ (h x) ∈ Y.openCell f := h₄ ▸ CWOver.char_mem_openCell Y f ht
    obtain ⟨t', ht', hxt⟩ := (hiff x hx).1 h₅
    have h₆ : Y.char f t' = Y.char f t := (h₁ x t' ht' hxt).symm.trans h₄
    exact Subtype.ext (hxt.trans (congrArg lowerFace (CWOver.char_injOn Y f ht' ht h₆)))

end RelativeAC.Top
