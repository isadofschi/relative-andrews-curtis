/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimFour.CellEmb
import RelativeAC.Top.Edge.Glue
import TauCeti.Topology.CWComplex.Classical.AdjunctionModel

/-!
# Attaching one cell to a complex over `L`

The space is the adjunction space of TauCeti
(`sigmaDiskAdjunctionRelCWComplex`), here with one cell. `exists_attach` states all that is used about it;
`exists_lift` is its universal property for inclusions of subcomplexes.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti CategoryTheory Limits

namespace RelativeAC.Top

variable {L : Type} [TopologicalSpace L] [T2Space L] [CWComplex (univ : Set L)]

/-- `K'` arises from `K` by the cell `E`, attached along `φ`. -/
structure IsAttach {K K' : CWOver L} (β : CellEmb K K') {n : ℕ} (E : K'.Cell n)
    (φ : C(sphere (0 : Fin n → ℝ) 1, K.carrier)) : Prop where
  one : CellEmb.OneMore β E
  bd : ∀ x : sphere (0 : Fin n → ℝ) 1, K'.char E x = β.f (φ x)

attribute [local instance] sigmaDiskRelCWComplex

/-- The complex, from the space with its cells. -/
theorem exists_attach_aux (K : CWOver L) (n : ℕ) (φ : C(sphere (0 : Fin n → ℝ) 1, K.carrier))
    (hL : ∀ y : L, y ∈ (skeletonLT (univ : Set L) n : Set L))
    {Z : Type} [TopologicalSpace Z] [T2Space Z] {D : Set Z} [cwZ : RelCWComplex (univ : Set Z) D]
    (j : C(K.carrier, Z)) (hj : IsClosedEmbedding j) (hD : D = range (j.comp K.incl))
    (e : ∀ m, cell (univ : Set Z) m ≃ K.Cell m ⊕ {_i : Unit // n = m})
    (hl : ∀ m c x, RelCWComplex.map (C := (univ : Set Z)) m ((e m).symm (.inl c)) x = j (K.char c x))
    (hr : ∀ x : sphere (0 : Fin n → ℝ) 1,
      RelCWComplex.map (C := (univ : Set Z)) n ((e n).symm (.inr ⟨(), rfl⟩)) x = j (φ x)) :
    ∃ (K' : CWOver L) (β : CellEmb K K') (E : K'.Cell n), IsAttach β E φ := by
  subst hD
  have hK := K.finite
  let K' : CWOver L :=
    { carrier := Z
      incl := j.comp K.incl
      isClosedEmbedding_incl := hj.comp K.isClosedEmbedding_incl
      finite := by
        have := RelCWComplex.finite_cells_of_finite (C := (univ : Set K.carrier))
        refine RelCWComplex.finite_of_finite_cells (.of_equiv ((Σ m, K.Cell m) ⊕ Unit) ?_)
        exact (Equiv.sumCongr (.refl _) (Equiv.sigmaFiberEquiv fun _ : Unit => n).symm).trans
          ((Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight fun m => (e m).symm))
      cellular := by
        intro m c y hy
        obtain ⟨c, rfl⟩ := (e m).symm.surjective c
        rcases c with c | ⟨⟨⟩, rfl⟩
        · obtain ⟨x, hx, hxy⟩ := hy
          rw [hl] at hxy
          exact K.cellular m c y ⟨x, hx, hj.injective hxy⟩
        · exact hL y }
  let β : CellEmb K K' :=
    { f := j
      α := fun m c => (e m).symm (.inl c)
      inj := fun m => (e m).symm.injective.comp Sum.inl_injective
      base := fun _ => rfl
      char := fun m c x _ => (hl m c x).symm }
  refine ⟨K', β, (e n).symm (.inr ⟨(), rfl⟩), ⟨⟨?_, ?_⟩, hr⟩⟩
  · rintro ⟨c, hc⟩
    exact Sum.inl_ne_inr ((e n).symm.injective hc)
  · intro m c
    obtain ⟨c, rfl⟩ := (e m).symm.surjective c
    rcases c with c | ⟨⟨⟩, rfl⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr rfl

/-- **Attaching a cell.** An `n`-cell can be attached to `K` along a map of the boundary of the cube into the lower
skeleton, if `L` has dimension less than `n`. -/
theorem exists_attach (K : CWOver L) (n : ℕ) (φ : C(sphere (0 : Fin n → ℝ) 1, K.carrier))
    (hφ : ∀ x, φ x ∈ (skeletonLT (univ : Set K.carrier) n : Set K.carrier))
    (hL : ∀ y : L, y ∈ (skeletonLT (univ : Set L) n : Set L)) :
    ∃ (K' : CWOver L) (β : CellEmb K K') (E : K'.Cell n), IsAttach β E φ := by
  have hs (s : TopCat.diskBoundary.{0} n) :
      (diskHomeomorphClosedBall n (TopCat.diskBoundaryInclusion n s)).1 ∈ sphere (0 : Fin n → ℝ) 1 :=
    mem_sphere_zero_iff_norm.2 ((norm_diskHomeomorphClosedBall_eq_one_iff _).2 ⟨s, rfl⟩)
  let σ : C(TopCat.diskBoundary.{0} n, sphere (0 : Fin n → ℝ) 1) :=
    ⟨fun s => ⟨_, hs s⟩, by fun_prop⟩
  let b : Unit → C(TopCat.diskBoundary.{0} n, K.carrier) := fun _ => φ.comp σ
  have hb : ∀ i x, b i x ∈ (skeletonLT (univ : Set K.carrier) n : Set K.carrier) := fun _ _ => hφ _
  let cwZ := sigmaDiskAdjunctionRelCWComplex (fun _ : Unit => n) b hb
  refine exists_attach_aux K n φ hL (cwZ := cwZ)
    (pushout.inr (relCWBaseInclusion (univ.sigma fun _ : Unit => (univ : Set (TopCat.disk.{0} n))))
      (TopCat.ofHom (sigmaDiskAttachingMap b))).hom ?_ ?_
    (sigmaDiskAdjunctionRelCWComplexCellEquiv (fun _ : Unit => n) b hb)
    (sigmaDiskAdjunctionRelCWComplex_map_inl (fun _ : Unit => n) b hb) ?_
  · exact isClosedEmbedding_pushout_inr_relCWBaseInclusion _
  · exact (range_comp _ _).symm
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := (diskHomeomorphClosedBall.{0} n).surjective ⟨x, sphere_subset_closedBall hx⟩
    have hz' : (diskHomeomorphClosedBall.{0} n z).1 = x := congrArg Subtype.val hz
    obtain ⟨s, rfl⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff z).1 (by rw [hz']; exact mem_sphere_zero_iff_norm.1 hx)
    subst hz'
    exact sigmaDiskAdjunctionRelCWComplex_map_inr_diskBoundaryInclusion (n := fun _ : Unit => n) b hb () s

/-- The characteristic map on the cube. -/
def cubeMap (K : CWOver L) {n : ℕ} (E : K.Cell n) : C(Cube n, K.carrier) :=
  ⟨fun x => K.char E x, (CWOver.continuousOn_char K E).domRestrict⟩

theorem IsAttach.attach [CompactSpace L] {K K' : CWOver L} {β : CellEmb K K'} {n : ℕ} {E : K'.Cell n}
    {φ : C(sphere (0 : Fin n → ℝ) 1, K.carrier)} (h : IsAttach β E φ) :
    Attach β.f (cubeMap K' E) {x | x.1 ∈ sphere (0 : Fin n → ℝ) 1} where
  emb := β.isClosedEmbedding
  bd x hx := ⟨_, (h.bd ⟨x.1, hx⟩).symm⟩
  off x hx := (h.one.mem_openCell_iff _).1 (CWOver.char_mem_openCell K' E
    ((mem_closedBall.1 x.2).lt_of_ne hx))
  inj x hx y hy hxy := Subtype.ext (CWOver.char_injOn K' E ((mem_closedBall.1 x.2).lt_of_ne hx)
    ((mem_closedBall.1 y.2).lt_of_ne hy) hxy)
  cover p := by
    by_cases hp : p ∈ range β.f
    · exact Or.inl hp
    · obtain ⟨x, hx, rfl⟩ := (h.one.mem_openCell_iff p).2 hp
      exact Or.inr ⟨⟨x, ball_subset_closedBall hx⟩, rfl⟩

/-- **The universal property.** If `K'` arises from `K` by the cell `E`, and `K ⊂ W`, where `W` has a further cell `E'` with
the same boundary map, then `K' ⊂ W`. -/
theorem exists_lift [CompactSpace L] {K K' W : CWOver L} {β : CellEmb K K'} {n : ℕ} {E : K'.Cell n}
    {φ : C(sphere (0 : Fin n → ℝ) 1, K.carrier)} (h : IsAttach β E φ) (γ : CellEmb K W) {E' : W.Cell n}
    (hE' : E' ∉ range (γ.α n)) (hb : ∀ x : sphere (0 : Fin n → ℝ) 1, W.char E' x = γ.f (φ x)) :
    ∃ δ : CellEmb K' W, (∀ p, δ.f (β.f p) = γ.f p) ∧ (∀ m e, δ.α m (β.α m e) = γ.α m e) ∧ δ.α n E = E' := by
  classical
  have : CompactSpace (Cube n) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨G, hG₁, hG₂⟩ := h.attach.exists_glue (P := Unit) (γ.f.comp ContinuousMap.snd)
    ((cubeMap W E').comp ContinuousMap.snd) (by
      intro _ x z hx hz
      have h₁ : β.f z = β.f (φ ⟨x.1, hx⟩) := hz.trans (h.bd ⟨x.1, hx⟩)
      have h₂ := β.injective h₁
      subst h₂
      exact hb ⟨x.1, hx⟩)
  let G' : C(K'.carrier, W.carrier) := G.comp ⟨fun p => ((), p), by fun_prop⟩
  have hG₁' (p : K.carrier) : G' (β.f p) = γ.f p := hG₁ () p
  have hG₂' (x : Cube n) : G' (K'.char E x) = W.char E' x := hG₂ () x
  -- the cells
  have hc (m : ℕ) (e : K'.Cell m) : ∃ e' : W.Cell m,
      (∀ x ∈ closedBall (0 : Fin m → ℝ) 1, G' (K'.char e x) = W.char e' x) ∧
      (∀ e₀, e = β.α m e₀ → e' = γ.α m e₀) ∧ (∀ hm : n = m, e = hm ▸ E → e' = hm ▸ E') ∧
      (e' ∈ range (γ.α m) → e ∈ range (β.α m)) := by
    rcases h.one.2 m e with ⟨e₀, rfl⟩ | he
    · refine ⟨γ.α m e₀, fun x hx => ?_, fun e₁ he₁ => ?_, ?_, fun _ => ⟨e₀, rfl⟩⟩
      · rw [← β.char m e₀ x hx, hG₁', γ.char m e₀ x hx]
      · rw [β.inj m he₁]
      · rintro rfl he
        exact (h.one.1 ⟨e₀, he⟩).elim
    · obtain rfl : m = n := congrArg Sigma.fst he
      obtain rfl : e = E := eq_of_heq (Sigma.mk.inj he).2
      exact ⟨E', fun x hx => hG₂' ⟨x, hx⟩, fun e₀ he₀ => (h.one.1 ⟨e₀, he₀.symm⟩).elim, fun _ _ => rfl,
        fun h => (hE' h).elim⟩
  choose a ha₁ ha₂ ha₃ ha₄ using hc
  refine ⟨⟨G', a, ?_, fun y => ?_, ha₁⟩, hG₁', fun m e => ha₂ m _ e rfl, ha₃ n E rfl rfl⟩
  · intro m e₁ e₂ he
    rcases h.one.2 m e₁ with ⟨e₁, rfl⟩ | h₁
    · obtain ⟨e₂, rfl⟩ := ha₄ m e₂ (by rw [← he, ha₂ m _ e₁ rfl]; exact ⟨e₁, rfl⟩)
      rw [ha₂ m _ e₁ rfl, ha₂ m _ e₂ rfl] at he
      rw [γ.inj m he]
    · rcases h.one.2 m e₂ with ⟨e₂, rfl⟩ | h₂
      · obtain ⟨e₁, rfl⟩ := ha₄ m e₁ (by rw [he, ha₂ m _ e₂ rfl]; exact ⟨e₂, rfl⟩)
        rw [ha₂ m _ e₁ rfl, ha₂ m _ e₂ rfl] at he
        rw [γ.inj m he]
      · exact eq_of_heq (Sigma.mk.inj (h₁.trans h₂.symm)).2
  · rw [← β.base, hG₁', γ.base]

end RelativeAC.Top
