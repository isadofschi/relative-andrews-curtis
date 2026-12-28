/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Interface
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# The classes of a map from a space with infinite cyclic fundamental group

`genClass b z`, for `b : T → A`: transport the image of a generator of `π₁(T)` along a path to `z`. For `T` the boundary of
the square and `b` an attaching map this is `AttachedCell.bdryClass`, by definition.

* `genClass_eq_of_homotopic`: free homotopy invariance.
* `mem_genClass_iff`: if `π₁(T) ≅ ℤ`, then `genClass b z` is one conjugacy class together with the inverses.
* `genClass_comp`: precomposition with a map which is surjective on `π₁` does not change the class.
* `genClass_map`: `genClass (ι ∘ b) (ι z) = ι_* (genClass b z)`, if `ι_*` is surjective.
-/

open Set Topology

namespace RelativeAC.Top

/-! ### Infinite cyclic fundamental group -/

/-- `T` is path connected with infinite cyclic fundamental group. -/
structure InfCyc (T : Type*) [TopologicalSpace T] : Prop where
  conn : PathConnectedSpace T
  cyc : ∀ t : T, Nonempty (FundamentalGroup T t ≃* Multiplicative ℤ)

theorem InfCyc.of_homotopyEquiv {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (hT : InfCyc T)
    (e : ContinuousMap.HomotopyEquiv S T) : InfCyc S := by
  have := hT.conn
  refine ⟨e.symm.pathConnectedSpace, fun s => ?_⟩
  obtain ⟨φ⟩ := hT.cyc (e.toFun s)
  exact ⟨(e.fundamentalGroupMulEquiv s).trans φ⟩

/-- `u` generates the group. -/
abbrev IsGen {G : Type*} [Group G] (u : G) : Prop := ∀ x, x ∈ Subgroup.zpowers u

theorem IsGen.map {G H : Type*} [Group G] [Group H] {u : G} (hu : IsGen u) (f : G →* H)
    (hf : Function.Surjective f) : IsGen (f u) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨n, rfl⟩ := hu x
  exact ⟨n, (map_zpow f u n).symm⟩

theorem IsGen.inv {G : Type*} [Group G] {u : G} (hu : IsGen u) : IsGen u⁻¹ := by
  intro x
  rw [Subgroup.zpowers_inv]
  exact hu x

theorem exists_isGen {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ) : ∃ u : G, IsGen u := by
  refine ⟨e.symm (Multiplicative.ofAdd 1), fun x => ⟨(e x).toAdd, e.injective ?_⟩⟩
  show e (e.symm (Multiplicative.ofAdd 1) ^ (e x).toAdd) = e x
  rw [map_zpow, e.apply_symm_apply, ← ofAdd_zsmul]
  simp

theorem toAdd_of_isGen {a : Multiplicative ℤ} (ha : IsGen a) : a.toAdd = 1 ∨ a.toAdd = -1 := by
  obtain ⟨n, hn⟩ := ha (Multiplicative.ofAdd 1)
  have h : n * a.toAdd = 1 := by
    have := congrArg Multiplicative.toAdd hn
    simpa using this
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one n (by rw [mul_comm]; exact h))

theorem IsGen.eq_or_eq_inv {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ) {u v : G} (hu : IsGen u)
    (hv : IsGen v) : v = u ∨ v = u⁻¹ := by
  have h1 := toAdd_of_isGen (hu.map e.toMonoidHom e.surjective)
  have h2 := toAdd_of_isGen (hv.map e.toMonoidHom e.surjective)
  change (e u).toAdd = 1 ∨ (e u).toAdd = -1 at h1
  change (e v).toAdd = 1 ∨ (e v).toAdd = -1 at h2
  have h3 : (e v).toAdd = (e u).toAdd ∨ (e v).toAdd = -(e u).toAdd := by omega
  rcases h3 with h3 | h3
  · left
    exact e.injective (Multiplicative.toAdd.injective h3)
  · right
    refine e.injective (Multiplicative.toAdd.injective ?_)
    rw [map_inv, toAdd_inv]
    exact h3

/-! ### The classes -/

variable {T T' A B : Type*} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace A] [TopologicalSpace B]

/-- Transport along a path. -/
noncomputable abbrev tr {x y : A} (p : Path x y) : FundamentalGroup A x ≃* FundamentalGroup A y :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p

/-- The classes in `π₁(A, z)` of the images of the generators of `π₁(T)` under `b`. -/
def genClass (b : C(T, A)) (z : A) : Set (FundamentalGroup A z) :=
  { g | ∃ (s : T) (u : FundamentalGroup T s) (p : Path (b s) z), IsGen u ∧
      g = tr p (FundamentalGroup.map b s u) }

theorem bdryClass_eq {X : Type} [TopologicalSpace X] {Z Y : Set X} {Φ : (Fin 2 → ℝ) → X}
    (h : AttachedCell Z Y Φ) (z : Z) : h.bdryClass z = genClass h.bdry z := rfl

theorem genClass_nonempty (hT : InfCyc T) [PathConnectedSpace A] (b : C(T, A)) (z : A) :
    (genClass b z).Nonempty := by
  obtain ⟨s⟩ := hT.conn.nonempty
  obtain ⟨e⟩ := hT.cyc s
  obtain ⟨u, hu⟩ := exists_isGen e
  exact ⟨_, s, u, PathConnectedSpace.somePath _ _, hu, rfl⟩

theorem genClass_subset_of_homotopy {b b' : C(T, A)} (H : b.Homotopy b') (z : A) :
    genClass b' z ⊆ genClass b z := by
  rintro _ ⟨s, u, p, hu, rfl⟩
  refine ⟨s, u, (H.evalAt s).trans p, hu, ?_⟩
  rw [tr, tr, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, MulEquiv.trans_apply]
  exact congrArg _ (H.fundamentalGroupMulEquivOfPath_evalAt_map s u).symm

theorem genClass_eq_of_homotopic {b b' : C(T, A)} (h : b.Homotopic b') (z : A) :
    genClass b z = genClass b' z := by
  obtain ⟨H⟩ := h
  exact Subset.antisymm (genClass_subset_of_homotopy H.symm z) (genClass_subset_of_homotopy H z)

theorem genClass_inv {b : C(T, A)} {z : A} {g : FundamentalGroup A z} (hg : g ∈ genClass b z) :
    g⁻¹ ∈ genClass b z := by
  obtain ⟨s, u, p, hu, rfl⟩ := hg
  exact ⟨s, u⁻¹, p, hu.inv, by rw [map_inv, map_inv]⟩

/-- Transport along `p.trans γ` for a loop `γ` is transport along `p`, followed by conjugation. -/
theorem tr_trans_loop {x z : A} (p : Path x z) (γ : Path z z) (g : FundamentalGroup A x) :
    tr (p.trans γ) g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) * tr p g *
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := by
  rw [tr, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, MulEquiv.trans_apply,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop_apply]

/-- Two transports to the same point differ by conjugation. -/
theorem isConj_tr {x z : A} (p q : Path x z) (g : FundamentalGroup A x) : IsConj (tr p g) (tr q g) := by
  have h : tr q g = tr (p.trans (p.symm.trans q)) g := by
    simp only [tr, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, MulEquiv.trans_apply,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_apply_apply]
  rw [h, tr_trans_loop, isConj_iff]
  exact ⟨_, rfl⟩

theorem genClass_conj {b : C(T, A)} {z : A} {g g' : FundamentalGroup A z} (hg : g ∈ genClass b z)
    (hc : IsConj g g') : g' ∈ genClass b z := by
  obtain ⟨s, u, p, hu, rfl⟩ := hg
  obtain ⟨c, rfl⟩ := isConj_iff.1 hc
  refine ⟨s, u, p.trans (Quotient.out (FundamentalGroup.toPath c)), hu, ?_⟩
  rw [tr_trans_loop, FundamentalGroup.fromPath_mk_out]

theorem isConj_of_mem_genClass (hT : InfCyc T) {b : C(T, A)} {z : A} {g g' : FundamentalGroup A z}
    (hg : g ∈ genClass b z) (hg' : g' ∈ genClass b z) : IsConj g g' ∨ IsConj g⁻¹ g' := by
  obtain ⟨s, u, p, hu, rfl⟩ := hg
  obtain ⟨s', u', p', hu', rfl⟩ := hg'
  have := hT.conn
  obtain ⟨e⟩ := hT.cyc s'
  let q : Path s s' := PathConnectedSpace.somePath s s'
  have h1 : IsGen (tr q u) := hu.map (tr q).toMonoidHom (tr q).surjective
  have h2 : tr p' (FundamentalGroup.map b s' (tr q u)) =
      tr ((q.map b.continuous).trans p') (FundamentalGroup.map b s u) := by
    rw [tr, tr, tr, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, MulEquiv.trans_apply]
  have h3 := isConj_tr p ((q.map b.continuous).trans p') (FundamentalGroup.map b s u)
  rcases h1.eq_or_eq_inv e hu' with h | h
  · left
    rw [h, h2]
    exact h3
  · right
    rw [h, map_inv, map_inv, h2]
    obtain ⟨c, hc⟩ := isConj_iff.1 h3
    rw [isConj_iff]
    exact ⟨c, by rw [← hc]; group⟩

/-- `genClass b z` is one conjugacy class together with the inverses. -/
theorem mem_genClass_iff (hT : InfCyc T) {b : C(T, A)} {z : A} {g : FundamentalGroup A z}
    (hg : g ∈ genClass b z) (g' : FundamentalGroup A z) :
    g' ∈ genClass b z ↔ IsConj g g' ∨ IsConj g⁻¹ g' :=
  ⟨isConj_of_mem_genClass hT hg, fun h =>
    h.elim (genClass_conj hg) (genClass_conj (genClass_inv hg))⟩

/-- Precomposition with a map which is surjective on fundamental groups. -/
theorem genClass_comp (hT : InfCyc T) (hT' : InfCyc T') [PathConnectedSpace A] (b : C(T, A)) (k : C(T', T))
    (hk : ∀ s, Function.Surjective (FundamentalGroup.map k s)) (z : A) :
    genClass (b.comp k) z = genClass b z := by
  have h1 : genClass (b.comp k) z ⊆ genClass b z := by
    rintro _ ⟨s, u, p, hu, rfl⟩
    refine ⟨k s, FundamentalGroup.map k s u, p, hu.map _ (hk s), ?_⟩
    rw [FundamentalGroup.map_comp]
    rfl
  refine Subset.antisymm h1 fun g' hg' => ?_
  obtain ⟨g, hg⟩ := genClass_nonempty hT' (b.comp k) z
  exact (mem_genClass_iff hT' hg g').2 (isConj_of_mem_genClass hT (h1 hg) hg')

/-- The image of `genClass` under a map which is surjective on fundamental groups. -/
theorem genClass_map (hT : InfCyc T) [PathConnectedSpace A] (b : C(T, A)) (ι : C(A, B)) (z : A)
    (hι : Function.Surjective (FundamentalGroup.map ι z)) :
    genClass (ι.comp b) (ι z) = FundamentalGroup.map ι z '' genClass b z := by
  have h1 : FundamentalGroup.map ι z '' genClass b z ⊆ genClass (ι.comp b) (ι z) := by
    rintro _ ⟨_, ⟨s, u, p, hu, rfl⟩, rfl⟩
    refine ⟨s, u, p.map ι.continuous, hu, ?_⟩
    rw [tr, FundamentalGroup.map_fundamentalGroupMulEquivOfPath, FundamentalGroup.map_comp]
    rfl
  refine Subset.antisymm (fun g' hg' => ?_) h1
  obtain ⟨g, hg⟩ := genClass_nonempty hT b z
  rcases isConj_of_mem_genClass hT (h1 ⟨g, hg, rfl⟩) hg' with h | h
  · obtain ⟨c, rfl⟩ := isConj_iff.1 h
    obtain ⟨c, rfl⟩ := hι c
    exact ⟨c * g * c⁻¹, genClass_conj hg (isConj_iff.2 ⟨c, rfl⟩), by rw [map_mul, map_mul, map_inv]⟩
  · obtain ⟨c, rfl⟩ := isConj_iff.1 h
    obtain ⟨c, rfl⟩ := hι c
    exact ⟨c * g⁻¹ * c⁻¹, genClass_conj (genClass_inv hg) (isConj_iff.2 ⟨c, rfl⟩), by
      rw [map_mul, map_mul, map_inv, map_inv]⟩

end RelativeAC.Top
