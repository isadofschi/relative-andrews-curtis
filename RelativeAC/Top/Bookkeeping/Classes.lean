/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Interface
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

/-!
# Theorem A, part (i): cells as subsets, and their boundary classes

* `IsCell n Z e`: the set `e` is an open `n`-cell attached to `Z`, for some characteristic map.
* `cls Z e z`: the set of the boundary classes of the `2`-cell `e` in `π₁(Z, z)`; by I1 (`Interface.lean`) it does not depend on the
  characteristic map.
* naturality of boundary classes (`bdryClass_map`), change of the base (`AttachedCell.rebase`);
* `ker_step`: the kernel after one more cell, as a statement about groups.
-/

open Set Metric Topology

namespace RelativeAC.Top

/-! ### Attached cells -/

section Cells

variable {X : Type} [TopologicalSpace X] {Z Z' Y : Set X} {n : ℕ} {Φ : (Fin n → ℝ) → X}

theorem AttachedCell.isClosed_union [T2Space X] (h : AttachedCell Z Y Φ) : IsClosed Y := by
  have e : Y = Z ∪ Φ '' closedBall 0 1 := by
    rw [h.eq_union]
    refine Subset.antisymm (union_subset_union_right _ (image_mono ball_subset_closedBall)) ?_
    rintro x (hx | ⟨v, hv, rfl⟩)
    · exact Or.inl hx
    · rcases (mem_closedBall.1 hv).lt_or_eq with h1 | h1
      · exact Or.inr ⟨v, h1, rfl⟩
      · exact Or.inl (h.mapsTo h1)
  rw [e]
  exact h.isClosed.union ((isCompact_closedBall _ _).image_of_continuousOn h.continuousOn).isClosed

theorem AttachedCell.image_subset_closure (h : AttachedCell Z Y Φ) :
    Φ '' closedBall 0 1 ⊆ closure (Φ '' ball 0 1) := by
  have := h.continuousOn
  rw [← closure_ball (0 : Fin n → ℝ) one_ne_zero] at this ⊢
  exact this.image_closure

theorem AttachedCell.closure_subset [T2Space X] (h : AttachedCell Z Y Φ) :
    closure (Φ '' ball 0 1) ⊆ Y :=
  closure_minimal (h.eq_union ▸ subset_union_right) h.isClosed_union

/-- Change of the base: only the part which meets the closure of the cell matters. -/
theorem AttachedCell.rebase {e : Set X} (h : AttachedCell Z Y Φ) (he : Φ '' ball 0 1 = e) (hZ' : IsClosed Z')
    (hd : Disjoint Z' e) (hs : closure e ∩ Z ⊆ Z') : AttachedCell Z' (Z' ∪ e) Φ where
  isClosed := hZ'
  continuousOn := h.continuousOn
  injOn := h.injOn
  disjoint := he ▸ hd
  mapsTo x hx := hs ⟨he ▸ h.image_subset_closure ⟨x, sphere_subset_closedBall hx, rfl⟩, h.mapsTo hx⟩
  eq_union := by rw [he]

/-- `e` is an open `n`-cell attached to `Z`. -/
def IsCell (n : ℕ) (Z e : Set X) : Prop := ∃ Φ : (Fin n → ℝ) → X, Φ '' ball 0 1 = e ∧ AttachedCell Z (Z ∪ e) Φ

theorem IsCell.nonempty {e : Set X} (h : IsCell n Z e) : e.Nonempty := by
  obtain ⟨Φ, rfl, -⟩ := h
  exact ⟨Φ 0, 0, mem_ball_self one_pos, rfl⟩

theorem IsCell.disjoint {e : Set X} (h : IsCell n Z e) : Disjoint Z e := by
  obtain ⟨Φ, rfl, h⟩ := h
  exact h.disjoint

theorem IsCell.mono {e : Set X} (h : IsCell n Z e) (hZ : Z ⊆ Z') (hZ' : IsClosed Z') (hd : Disjoint Z' e) :
    IsCell n Z' e := by
  obtain ⟨Φ, he, h⟩ := h
  exact ⟨Φ, he, h.rebase he hZ' hd fun x hx => hZ hx.2⟩

theorem freeFace_subset {U E : Set X} {m : ℕ} {Ψ : (Fin (m + 1) → ℝ) → X} (hf : FreeFace U Ψ)
    (h : AttachedCell Z Y Ψ) (hE : Ψ '' ball 0 1 = E) : U ⊆ closure E := by
  obtain ⟨g, -, hg⟩ := hf
  intro p hp
  obtain ⟨x, ⟨-, rfl⟩, -⟩ := hg p hp
  exact hE ▸ h.image_subset_closure ⟨_, (g x).2, rfl⟩

end Cells

/-! ### Fundamental groups of subsets -/

section PiMap

variable {X : Type} [TopologicalSpace X]

theorem piMap_trans {A B C : Set X} (h : A ⊆ B) (h' : B ⊆ C) (z : A) :
    piMap (h.trans h') z = (piMap h' (Set.inclusion h z)).comp (piMap h z) :=
  FundamentalGroup.map_comp (inclusionMap h') (inclusionMap h) z

theorem piMap_bijective_of_eq {A B : Set X} (h : A ⊆ B) (e : A = B) (z : A) :
    Function.Bijective (piMap h z) := by
  subst e
  have : piMap h z = MonoidHom.id _ := FundamentalGroup.map_id z
  rw [this]
  exact Function.bijective_id

end PiMap

/-! ### Boundary classes -/

section Classes

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

theorem gen_map {S Z Z' : Type} [TopologicalSpace S] [TopologicalSpace Z] [TopologicalSpace Z'] (β : C(S, Z))
    (β' : C(S, Z')) (ψ : C(Z, Z')) (hψ : ψ.comp β = β') (z : Z) (s : S) (u : FundamentalGroup S s)
    (p : Path (β s) z) : ∃ p' : Path (β' s) (ψ z),
      FundamentalGroup.map ψ z (FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map β s u)) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath p' (FundamentalGroup.map β' s u) := by
  subst hψ
  refine ⟨p.map ψ.continuous, ?_⟩
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, FundamentalGroup.map_comp]
  rfl

/-- **Naturality of boundary classes.** -/
theorem bdryClass_map {Z Y : Set X} {Z' Y' : Set X'} {Φ : (Fin 2 → ℝ) → X} {Φ' : (Fin 2 → ℝ) → X'}
    (h : AttachedCell Z Y Φ) (h' : AttachedCell Z' Y' Φ') (ψ : C(Z, Z')) (hψ : ψ.comp h.bdry = h'.bdry) (z : Z)
    {g : FundamentalGroup Z z} (hg : g ∈ h.bdryClass z) : FundamentalGroup.map ψ z g ∈ h'.bdryClass (ψ z) := by
  obtain ⟨s, u, p, hu, rfl⟩ := hg
  obtain ⟨p', hp'⟩ := gen_map h.bdry h'.bdry ψ hψ z s u p
  exact ⟨s, u, p', hu, hp'⟩

/-- The boundary classes in `π₁(Z, z)` of the open `2`-cell `e` attached to `Z`. -/
def cls (Z e : Set X) (z : Z) : Set (FundamentalGroup Z z) :=
  { g | ∃ Φ : (Fin 2 → ℝ) → X, Φ '' ball 0 1 = e ∧ ∃ h : AttachedCell Z (Z ∪ e) Φ, g ∈ h.bdryClass z }

/-- `h` is conjugate to `g` or to `g⁻¹`. -/
def ConjInv {G : Type*} [Group G] (g h : G) : Prop := IsConj g h ∨ IsConj g⁻¹ h

variable [T2Space X] (I1 : CellClassStatement)
include I1

theorem cls_eq {Z e : Set X} (z : Z) [hZ : PathConnectedSpace Z] {Φ : (Fin 2 → ℝ) → X} (he : Φ '' ball 0 1 = e)
    (h : AttachedCell Z (Z ∪ e) Φ) : cls Z e z = h.bdryClass z := by
  ext g
  constructor
  · rintro ⟨Ψ, -, h', hg⟩
    rwa [(I1 X Z _ Φ Ψ h h' z hZ).2.1]
  · exact fun hg => ⟨Φ, he, h, hg⟩

theorem cls_nonempty {Z e : Set X} (z : Z) [hZ : PathConnectedSpace Z] (h : IsCell 2 Z e) : (cls Z e z).Nonempty := by
  obtain ⟨Φ, he, h⟩ := h
  rw [cls_eq I1 z he h]
  exact (I1 X Z _ Φ Φ h h z hZ).1

theorem conjInv_of_cls {Z e : Set X} (z : Z) [hZ : PathConnectedSpace Z] {g g' : FundamentalGroup Z z}
    (hg : g ∈ cls Z e z) (hg' : g' ∈ cls Z e z) : ConjInv g g' := by
  obtain ⟨Φ, he, h, h1⟩ := id hg
  rw [cls_eq I1 z he h] at hg'
  exact ((I1 X Z _ Φ Φ h h z hZ).2.2 g h1 g').1 hg'

omit [T2Space X] I1 in
/-- Naturality of `cls` for the inclusion of a smaller base. -/
theorem cls_piMap {Z Z' e : Set X} (z : Z) (hZ : Z ⊆ Z') (h' : IsClosed Z') (hd : Disjoint Z' e)
    {g : FundamentalGroup Z z} (hg : g ∈ cls Z e z) : piMap hZ z g ∈ cls Z' e (Set.inclusion hZ z) := by
  obtain ⟨Φ, he, h, h1⟩ := hg
  exact ⟨Φ, he, h.rebase he h' hd fun x hx => hZ hx.2, bdryClass_map h _ (inclusionMap hZ) rfl z h1⟩

end Classes

/-! ### Groups -/

section Groups

variable {G H K : Type*} [Group G] [Group H] [Group K]

theorem ConjInv.mem {N : Subgroup G} [N.Normal] {a b : G} (h : ConjInv a b) (ha : a ∈ N) : b ∈ N := by
  rcases h with h | h <;> obtain ⟨g, rfl⟩ := isConj_iff.1 h
  · exact ‹N.Normal›.conj_mem _ ha g
  · exact ‹N.Normal›.conj_mem _ (N.inv_mem ha) g

/-- The kernel of a composition, if the second kernel is generated by one conjugacy class (up to inversion) which
comes from the source. -/
theorem ker_step (f : G →* H) (g : H →* K) (hf : Function.Surjective f) {S T : Set G} {B : Set H}
    (hS : f.ker = Subgroup.normalClosure S) (hB : g.ker = Subgroup.normalClosure B) (hT : T.Nonempty)
    (hTB : ∀ t ∈ T, f t ∈ B) (hc : ∀ b ∈ B, ∀ b' ∈ B, ConjInv b b') :
    (g.comp f).ker = Subgroup.normalClosure (S ∪ T) := by
  obtain ⟨t, ht⟩ := hT
  apply le_antisymm
  · intro x hx
    have h1 : f x ∈ Subgroup.normalClosure B := hB ▸ (MonoidHom.mem_ker.2 hx)
    have h2 : Subgroup.normalClosure B ≤ (Subgroup.normalClosure {t}).map f := by
      have : ((Subgroup.normalClosure {t}).map f).Normal := Subgroup.Normal.map inferInstance f hf
      refine Subgroup.normalClosure_le_normal fun b hb => ?_
      exact (hc _ (hTB t ht) b hb).mem ⟨t, Subgroup.subset_normalClosure rfl, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h2 h1
    have h3 : x * y⁻¹ ∈ f.ker := by simp [MonoidHom.mem_ker, hxy]
    have h4 : x = x * y⁻¹ * y := by simp
    rw [h4]
    refine Subgroup.mul_mem _ ?_ (Subgroup.normalClosure_mono (by simpa using Or.inr ht) hy)
    rw [hS] at h3
    exact Subgroup.normalClosure_mono subset_union_left h3
  · refine Subgroup.normalClosure_le_normal ?_
    rintro x (hx | hx)
    · have : x ∈ f.ker := hS ▸ Subgroup.subset_normalClosure hx
      simp [MonoidHom.mem_ker, MonoidHom.mem_ker.1 this]
    · have : f x ∈ g.ker := hB ▸ Subgroup.subset_normalClosure (hTB x hx)
      simpa [MonoidHom.mem_ker] using this

end Groups

end RelativeAC.Top
