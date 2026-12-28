/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Bookkeeping.Boundary
import RelativeAC.Top.Bookkeeping.Deform
import RelativeAC.Top.Realizes

/-!
# Complexes which realize a tuple, and Theorem A, part (i), from the five topological statements

* `good_iff_of_realizes`: let `K` be obtained from `L` by attaching `2`-cells which realize the tuple `Q`. Then `K` has the
  property `Good` for `P` if and only if `Q` is good for `P` in the algebraic sense (`AlgGood`).
* `realizes_XEx`: the complex `XEx w` realizes the pair of the classes of the words `w`.
* `not_deforms_three_of_interface`: from these two, `algGood_self`, `not_algGood_P₂` (Theorem B) and `good_of_deforms`.
-/

open Set Metric Topology TauCeti

namespace RelativeAC

open _root_.RelativeAC.Top CWOver

/-! ### Complexes with `2`-cells only -/

section TwoCells

variable {L : Type} [TopologicalSpace L] [T2Space L] [Topology.CWComplex (univ : Set L)] {K : CWOver L}
  (hK : ∀ n, n ≠ 2 → IsEmpty (K.Cell n))

include hK

theorem cells_eq_empty {n : ℕ} (hn : n ≠ 2) : K.cells n = ∅ := by
  have := hK n hn
  exact range_eq_empty _

theorem skel_two_eq : K.skel 2 = range K.incl := by
  refine Subset.antisymm ?_ (subset_un _ _)
  rintro x (hx | ⟨s, ⟨m, hm, hs⟩, -⟩)
  · exact hx
  · rw [cells_eq_empty hK (by omega)] at hs
    exact hs.elim

/-- The attaching map of a `2`-cell, as a map into `L`. -/
theorem exists_attachingMap (e : K.Cell 2) :
    ∃ b : C(sphere (0 : Fin 2 → ℝ) 1, L), ∀ x, K.incl (b x) = K.char e x := by
  have a := attached e (K.isClosed_skel 2) subset_rfl (disjoint_skel_cell ⟨e, rfl⟩ le_rfl)
  let ψ := K.isClosedEmbedding_incl.isEmbedding.toHomeomorph
  let c : C(sphere (0 : Fin 2 → ℝ) 1, range K.incl) := (inclusionMap (skel_two_eq hK).subset).comp a.bdry
  exact ⟨ψ.symm.toContinuousMap.comp c, fun x => congrArg Subtype.val (ψ.apply_symm_apply (c x))⟩

omit hK in
theorem openCell_injective (K : CWOver L) (n : ℕ) : Function.Injective fun e : K.Cell n => K.openCell e := by
  intro e e' h
  by_contra hne
  have hd : Disjoint (K.openCell e) (K.openCell e') :=
    Topology.RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set K.carrier)) fun h' =>
      hne (eq_of_heq (Sigma.mk.inj h').2)
  have h : K.openCell e = K.openCell e' := h
  exact (cell_nonempty (K := K) (n := n) ⟨_, rfl⟩).ne_empty (disjoint_self.1 (h ▸ hd))

/-- See the head of the file. -/
theorem good_iff_of_realizes (I1 : CellClassStatement) [PathConnectedSpace L] {l₀ : L} {r : ℕ}
    {Q : Fin r → FundamentalGroup L l₀} (hQ : Realizes K l₀ Q) {G κ : Type} [Group G] [DecidableEq κ] {P : κ → G}
    (ε : G ≃* FundamentalGroup L l₀) :
    Good P ε K ↔ AlgGood P (MonoidHom.id G) (fun i => ε.symm (Q i)) := by
  classical
  obtain ⟨σ, hσ⟩ := hQ
  have hi : ∀ l, K.incl l ∈ K.skel 2 := K.incl_mem_skel 2
  let Z := K.skel 2
  let ψ : L ≃ₜ Z := K.isClosedEmbedding_incl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (skel_two_eq hK).symm)
  have hψ : ψ.toContinuousMap = toSub K.incl hi := ContinuousMap.ext fun _ => rfl
  have hpc : PathConnectedSpace Z := ψ.surjective.pathConnectedSpace ψ.continuous
  have hbij : Function.Bijective (FundamentalGroup.map (toSub K.incl hi) l₀) := by
    rw [← hψ, ← FundamentalGroup.mapOfEq_rfl]
    exact (FundamentalGroup.homeomorphMulEquiv ψ l₀).bijective
  let E := MulEquiv.ofBijective _ hbij
  let e : G ≃* FundamentalGroup Z (toSub K.incl hi l₀) := ε.trans E
  have he : ∀ x, jj ε K.incl hi x = e x := fun _ => rfl
  have heQ : ∀ i, e (ε.symm (Q i)) = E (Q i) := fun i => congrArg E (ε.apply_symm_apply _)
  let τ : Fin r ≃ K.cells 2 := σ.trans (Equiv.ofInjective _ (openCell_injective K 2))
  let T : K.cells 2 → FundamentalGroup Z (toSub K.incl hi l₀) := fun n => E (Q (τ.symm n))
  have hT : ∀ n : K.cells 2, T n ∈ cls Z (n : Set K.carrier) (toSub K.incl hi l₀) := by
    intro n
    obtain ⟨i, rfl⟩ := τ.surjective n
    simp only [T, Equiv.symm_apply_apply]
    obtain ⟨b, hb, s, u, p, hu, hg⟩ := hσ i
    have a := attached (σ i) (K.isClosed_skel 2) subset_rfl (disjoint_skel_cell ⟨σ i, rfl⟩ le_rfl)
    obtain ⟨p', hp'⟩ := gen_map b a.bdry (toSub K.incl hi) (ContinuousMap.ext fun x => Subtype.ext (hb x)) l₀ s u p
    exact ⟨K.char (σ i), rfl, a, s, u, p', hu, (congrArg E hg).trans hp'⟩
  have hfin : Finite (K.cells 2) := Finite.of_equiv _ τ
  have key : AlgGood P (jj ε K.incl hi) T ↔ AlgGood P (MonoidHom.id G) (fun i => ε.symm (Q i)) := by
    constructor
    · refine fun h => h.iso e.symm τ.symm (fun x => ?_) fun n => ?_
      · exact e.eq_symm_apply.2 (he x).symm
      · exact e.eq_symm_apply.2 (heQ _)
    · refine fun h => h.iso e τ he fun i => ?_
      simp only [T, Equiv.symm_apply_apply]
      exact (heQ i).symm
  have h3 : K.cells 3 = ∅ := cells_eq_empty hK (by omega)
  rw [← key]
  constructor
  · rintro ⟨-, _, _, N, hM, T', hT', hG⟩
    rw [h3] at hM
    obtain rfl := hM.eq_of_empty
    exact hG.congr (ac_of_cls I1 hT' hT)
  · exact fun h => ⟨fun n hn => cells_eq_empty hK (by omega), hi, hpc, _, h3 ▸ .base _, T, hT, h⟩

end TwoCells

/-! ### The complexes of the example -/

/-- The isomorphism `π₁(L) ≃ 𝒢`. -/
noncomputable def pi₁L : 𝒢 ≃* FundamentalGroup LEx (PresentationComplex.basepoint relators) :=
  (PresentationComplex.fundamentalGroupMulEquiv relators).symm

theorem pi₁L_mk (v : FreeGroup Gen) :
    pi₁L (PresentedGroup.mk relators v) = FundamentalGroup.fromPath (.mk (wordLoop v)) := by
  refine (PresentationComplex.fundamentalGroupHom_mk (R := relators) v).trans ?_
  have h : (WedgeSum.circleFundamentalGroupMulEquiv Gen).symm v =
      FundamentalGroup.fromPath (.mk (PresentationComplex.attachingLoop v)) := by
    rw [MulEquiv.symm_apply_eq, PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]
  rw [h]
  rfl

/-- `XEx w` realizes the pair of the classes of the words `w`. -/
theorem realizes_XEx (w : Fin 2 → FreeGroup Gen) : Realizes (XEx w) (PresentationComplex.basepoint relators)
    (fun i => pi₁L (PresentedGroup.mk relators (w i))) := by
  refine ⟨(cellTwoXSpace w).symm, fun i => ?_⟩
  obtain ⟨b, hb⟩ := exists_attachingMap (K := XEx w) (fun _ hn => isEmpty_cell_XSpace w hn) ((cellTwoXSpace w).symm i)
  have hinj := (XEx w).isClosedEmbedding_incl.injective
  have hchar : ∀ s : sphere (0 : Fin 2 → ℝ) 1, (XEx w).incl (b s) =
      TwoCellAttachment.cell (fun i => wordLoop (w i)) i (sq ⟨s.1, sphere_subset_closedBall s.2⟩) := fun s =>
    (hb s).trans ((map_cellTwoXSpace_symm w i ⟨s.1, sphere_subset_closedBall s.2⟩).trans
      (TwoCellAttachment.diskCell_apply _ _ _))
  obtain ⟨p, hp⟩ := map_boundaryLoop b (wordLoop (w i))
    (fun t => hinj (by
      rw [hchar, coe_leftB]
      exact TwoCellAttachment.cell_apply_zero (γ := fun i => wordLoop (w i)) i t))
    (fun t => hinj (by
      rw [hchar]
      exact cell_sides (fun i => wordLoop (w i)) i (coe_restB t)))
  exact ⟨b, hb, corner, _, p, isGen_boundaryLoop, (pi₁L_mk (w i)).trans hp.symm⟩

theorem good_XEx (I1 : CellClassStatement) (w : Fin 2 → FreeGroup Gen) :
    Good P₁ pi₁L (XEx w) ↔ AlgGood P₁ (MonoidHom.id 𝒢) (fun i => PresentedGroup.mk relators (w i)) := by
  have h := good_iff_of_realizes (fun _ hn => isEmpty_cell_XSpace w hn) I1 (realizes_XEx w) (P := P₁) pi₁L
  simpa only [MulEquiv.symm_apply_apply] using h

/-- **Theorem A, part (i), from the five statements of `Interface.lean`.** -/
theorem not_deforms_three_of_interface (I1 : CellClassStatement) (I2 : KernelStatement) (I3 : ExpansionStatement)
    (I4 : EdgeStatement) (I5 : TwoFacesStatement) : NotDeformsThree := by
  intro h
  have h₁ : Good P₁ pi₁L (XEx words₁) := (good_XEx I1 words₁).2 (by
    rw [show (fun i => PresentedGroup.mk relators (words₁ i)) = P₁ from funext mk_words.1]
    exact algGood_self P₁)
  have h₂ := (good_XEx I1 words₂).1 ((good_of_deforms pi₁L I1 I2 I3 I4 I5 h).1 h₁)
  rw [show (fun i => PresentedGroup.mk relators (words₂ i)) = P₂ from funext mk_words.2] at h₂
  exact not_algGood_P₂ h₂

end RelativeAC
