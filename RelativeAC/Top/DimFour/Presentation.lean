/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.OneCell
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The theorem for presentation complexes

`L = PresentationComplex R` for a finite presentation `⟨S | R⟩`, and
`XWords R w` is `L` with one 2-cell for each word `w i`.

* `simplyConnectedSpace_twoCells`: it is simply connected if the words normally generate the group.
* `deforms_of_words`, `deforms_swap`: pairs of words which normally generate give complexes related by a 4-deformation
  relative to `L`, if they differ in one word, with images in the abelianization which differ by a power of the image of
  the common word, or in the order.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti

namespace RelativeAC.Top

/-- Attaching 2-cells along loops which normally generate the fundamental group gives a simply connected space. -/
theorem simplyConnectedSpace_twoCells {L : Type} [TopologicalSpace L] [PathConnectedSpace L] {x : L} {ι : Type}
    (γ : ι → Path x x) (h : Subgroup.normalClosure
      (range fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = ⊤) :
    SimplyConnectedSpace (TwoCellAttachment γ) := by
  have hs : Subsingleton (FundamentalGroup (TwoCellAttachment γ) (TwoCellAttachment.incl γ x)) := by
    have hk : (FundamentalGroup.map (TwoCellAttachment.incl γ) x).ker = ⊤ := by
      rw [eq_top_iff, ← h]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, rfl⟩
      exact TwoCellAttachment.map_incl_fromPath i
    refine subsingleton_of_forall_eq 1 fun g => ?_
    obtain ⟨g, rfl⟩ := TwoCellAttachment.surjective_map_incl (γ := γ) g
    exact MonoidHom.mem_ker.1 (hk ▸ Subgroup.mem_top g)
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (TwoCellAttachment.incl γ x)

variable {S : Type} (R : Set (FreeGroup S))

/-- The loop in the 1-skeleton which spells the word `w`. -/
noncomputable def spell (w : FreeGroup S) :
    Path (PresentationComplex.basepoint R) (PresentationComplex.basepoint R) :=
  (PresentationComplex.attachingLoop w).map (PresentationComplex.incl R).continuous

/-- The wedge of circles is mapped to the 1-skeleton. -/
theorem incl_mem_skeletonLT' (y : WedgeSum fun _ : S => (1 : Circle)) :
    PresentationComplex.incl R y ∈ skeletonLT (univ : Set (PresentationComplex R)) 2 := by
  have hy : y ∈ (univ : Set (WedgeSum fun _ : S => (1 : Circle))) := mem_univ y
  rw [← CWComplex.iUnion_openCell_eq_complex
    (C := (univ : Set (WedgeSum fun _ : S => (1 : Circle)))), mem_iUnion₂] at hy
  obtain ⟨m, j, x, hx, hxy⟩ := hy
  have hm : m < 2 := by
    by_contra h
    exact (WedgeSum.isEmpty_cell_circleCWComplex (S := S) (not_lt.1 h)).false j
  refine mem_skeletonLT_iff.2 (Or.inr ⟨m, by exact_mod_cast hm,
    (TwoCellAttachment.cwComplexCellEquiv
      (fun r : R => PresentationComplex.attachingLoop r.val)
      (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) hm.ne).symm j, x, hx, ?_⟩)
  rw [← hxy]
  exact congrFun (TwoCellAttachment.coe_map_cwComplexCellEquiv_symm
    (fun r : R => PresentationComplex.attachingLoop r.val)
      (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) hm.ne j) x

theorem spell_mem_skeletonLT (w : FreeGroup S) (s : unitInterval) :
    spell R w s ∈ skeletonLT (univ : Set (PresentationComplex R)) 2 := incl_mem_skeletonLT' R _

theorem compactSpace_presentation [Finite S] [Finite R] : CompactSpace (PresentationComplex R) := by
  have : RelCWComplex.Finite (univ : Set (PresentationComplex R)) :=
    { eventually_isEmpty_cell :=
        Filter.eventually_atTop.2 ⟨3, fun _ hn => PresentationComplex.isEmpty_cell _ hn⟩
      finite_cell := fun n => match n with
        | 0 => Finite.of_equiv Unit (Equiv.ofUnique _ _)
        | 1 => Finite.of_equiv _ (PresentationComplex.cellOneEquiv R).symm
        | 2 => Finite.of_equiv _ (PresentationComplex.cellTwoEquiv R).symm
        | n + 3 =>
          have := PresentationComplex.isEmpty_cell R (n := n + 3) (by omega)
          inferInstance }
  exact isCompact_univ_iff.1 CWComplex.isCompact_of_finite

/-- The class of the loop is the element of the group. -/
theorem fundamentalGroupMulEquiv_spell (w : FreeGroup S) :
    PresentationComplex.fundamentalGroupMulEquiv R
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (spell R w))) = PresentedGroup.mk R w := by
  rw [spell, ← TauCeti.FundamentalGroup.map_fromPath, PresentationComplex.fundamentalGroupMulEquiv_map_incl,
    PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]

variable {ι : Type}

theorem simplyConnectedSpace_words (w : ι → FreeGroup S)
    (h : Subgroup.normalClosure (range fun i => PresentedGroup.mk R (w i)) = ⊤) :
    SimplyConnectedSpace (TwoCellAttachment fun i => spell R (w i)) := by
  refine simplyConnectedSpace_twoCells _ ?_
  let e := (PresentationComplex.fundamentalGroupMulEquiv R).symm
  have he : (fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (spell R (w i)))) =
      e ∘ fun i => PresentedGroup.mk R (w i) := by
    funext i
    exact (MulEquiv.eq_symm_apply _).2 (fundamentalGroupMulEquiv_spell R (w i))
  rw [he, range_comp]
  have := Subgroup.map_normalClosure (range fun i => PresentedGroup.mk R (w i)) e.toMonoidHom e.surjective
  have h' : Subgroup.map e.toMonoidHom ⊤ = ⊤ := Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  rw [h, h'] at this
  exact this.symm

/-- `L = PresentationComplex R` with one 2-cell for each word `w i`. -/
noncomputable def XWords [Finite ι] (w : ι → FreeGroup S) : CWOver (PresentationComplex R) :=
  XOver (fun i => spell R (w i)) fun i => spell_mem_skeletonLT R (w i)

/-- The class of the loop which spells `w`. -/
theorem fromPath_spell (w : FreeGroup S) : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (spell R w)) =
    (PresentationComplex.fundamentalGroupMulEquiv R).symm.toMonoidHom (PresentedGroup.mk R w) :=
  (MulEquiv.eq_symm_apply _).2 (fundamentalGroupMulEquiv_spell R w)

/-- **Changing one of two words.** If `u, v₁` and `u, v₂` normally generate the group of `R`, and the images of `v₁`, `v₂`
in the abelianization differ by a power of the image of `u`, then the two complexes are related by a 4-deformation. (It
is even relative to `L ∪ e_u`.) -/
theorem deforms_of_words [Finite S] [Finite R] (u v₁ v₂ : FreeGroup S)
    (h₁ : Subgroup.normalClosure (range fun i => PresentedGroup.mk R (![u, v₁] i)) = ⊤)
    (h₂ : Subgroup.normalClosure (range fun i => PresentedGroup.mk R (![u, v₂] i)) = ⊤) (k : ℤ)
    (hab : Group.Abelianization.of (PresentedGroup.mk R v₁) =
      Group.Abelianization.of (PresentedGroup.mk R v₂) * Group.Abelianization.of (PresentedGroup.mk R u) ^ k) :
    Deforms 4 (XWords R ![u, v₁]) (XWords R ![u, v₂]) := by
  have := compactSpace_presentation R
  have s₁ := simplyConnectedSpace_XAbove (fun i => spell R (![u, v₁] i)) (fun _ => spell_mem_skeletonLT _ _)
    (simplyConnectedSpace_words R _ h₁)
  have s₂ := simplyConnectedSpace_XAbove (fun i => spell R (![u, v₂] i)) (fun _ => spell_mem_skeletonLT _ _)
    (simplyConnectedSpace_words R _ h₂)
  refine deforms_of_deforms_XAbove (spell R u) (spell R v₁) (spell R v₂) (spell_mem_skeletonLT _ _)
    (spell_mem_skeletonLT _ _) (spell_mem_skeletonLT _ _) (fun _ => spell_mem_skeletonLT _ _)
    (fun _ => spell_mem_skeletonLT _ _) rfl rfl rfl rfl
    (deforms_XAbove _ _ _ _ _ _ (fun n hn => PresentationComplex.isEmpty_cell _ hn) s₁ s₂ k ?_)
  have h := congrArg (Group.Abelianization.map (PresentationComplex.fundamentalGroupMulEquiv R).symm.toMonoidHom) hab
  rw [map_mul, map_zpow, Group.Abelianization.map_of, Group.Abelianization.map_of, Group.Abelianization.map_of] at h
  rw [fromPath_spell, fromPath_spell, fromPath_spell]
  exact h

/-- **Changing the order of the words.** -/
theorem deforms_swap [Finite S] [Finite R] (n : ℕ) (u v : FreeGroup S) :
    Deforms n (XWords R ![u, v]) (XWords R ![v, u]) := by
  have := compactSpace_presentation R
  have h := isoRel_reindex (fun i => spell R (![v, u] i)) (fun _ => spell_mem_skeletonLT _ _) (Equiv.swap 0 1)
  have e : (fun i => spell R (![v, u] (Equiv.swap 0 1 i))) = fun i => spell R (![u, v] i) := by
    funext i
    fin_cases i <;> rfl
  rw [XOver_congr e _ fun _ => spell_mem_skeletonLT _ _] at h
  exact .rel _ _ (.inl h)

end RelativeAC.Top
