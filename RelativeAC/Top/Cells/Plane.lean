/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Cells.PunctCell
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# Small loops in simply connected open subsets of the 2-sphere

* `complPointHomeo`: the sphere without a point is homeomorphic to `ℂ`.
* `nonempty_homeomorph_complex`: a simply connected open subset of the sphere, not the whole sphere, is homeomorphic to `ℂ`
  (Riemann mapping theorem).
* `small_loop`: if `U ≅ ℂ` and `G ∖ p` is a path connected punctured neighbourhood of `p ∈ U`, then `U ∖ p` has infinite
  cyclic fundamental group, and `G ∖ p → U ∖ p` is surjective on fundamental groups.
-/

open Set Metric Topology TauCeti

namespace RelativeAC.Top

/-- The sphere in `ℝ³` (any norm) without a point is homeomorphic to `ℂ`. -/
theorem complPointHomeo (q : sphere (0 : Fin 3 → ℝ) 1) :
    Nonempty (({q}ᶜ : Set (sphere (0 : Fin 3 → ℝ) 1)) ≃ₜ ℂ) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e₀ : sphere (0 : Fin 3 → ℝ) 1 ≃ₜ sphere (0 : E) 1 := sphereHomeomorphOfFinrankEq (by simp [E])
  have : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  let st := stereographic' 2 (e₀ q)
  have hs : st.source = {e₀ q}ᶜ := stereographic'_source _
  have ht : st.target = univ := stereographic'_target _
  let e₁ : ({q}ᶜ : Set (sphere (0 : Fin 3 → ℝ) 1)) ≃ₜ st.source := e₀.subtype fun p => by
    rw [hs, mem_compl_singleton_iff, mem_compl_singleton_iff, e₀.injective.ne_iff]
  let e₂ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  exact ⟨e₁.trans (st.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr ht).trans
    ((Homeomorph.Set.univ _).trans e₂.toHomeomorph)))⟩

theorem nonempty_homeomorph_complex {U : Set (sphere (0 : Fin 3 → ℝ) 1)} (hU : IsOpen U)
    (h1 : SimplyConnectedSpace U) (hne : U ≠ univ) : Nonempty (U ≃ₜ ℂ) := by
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem U).1 hne
  obtain ⟨e⟩ := complPointHomeo q
  have hUq : U ⊆ {q}ᶜ := fun x hx hxq => hq ((hxq : x = q) ▸ hx)
  let g : U → ℂ := e ∘ Set.inclusion hUq
  have hg : IsOpenEmbedding g := by
    refine e.isOpenEmbedding.comp ⟨IsEmbedding.inclusion hUq, ?_⟩
    rw [range_inclusion]
    exact hU.preimage continuous_subtypeVal
  let eΩ : U ≃ₜ range g := hg.toIsEmbedding.toHomeomorph
  have hΩ : IsSimplyConnected (range g) := eΩ.symm.toHomotopyEquiv.simplyConnectedSpace
  by_cases h : range g = univ
  · exact ⟨eΩ.trans ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ ℂ))⟩
  · obtain ⟨f, hb, hd, -⟩ := riemannMapping hg.isOpen_range hΩ h
    exact ⟨eΩ.trans ((hd.toHomeomorphOfBijOn hg.isOpen_range hb).trans Homeomorph.unitBall.symm)⟩

/-- **Small loops generate.** -/
theorem small_loop {U B C : Type*} [TopologicalSpace U] [TopologicalSpace B] [TopologicalSpace C]
    (φ : U ≃ₜ ℂ) {p : U} (α : C(B, U)) (hα : IsEmbedding α) (hαr : range α = {p}ᶜ) (j : C(C, B))
    (hj : IsEmbedding j) {G : Set U} (hG : IsOpen G) (hpG : p ∈ G) (hr : range (α.comp j) = G \ {p})
    (hC : PathConnectedSpace C) :
    InfCyc B ∧ ∀ c, Function.Surjective (FundamentalGroup.map j c) := by
  -- a circle round `φ p` in `φ G`
  have hG' : φ '' G ∈ 𝓝 (φ p) := (φ.isOpenMap G hG).mem_nhds ⟨p, hpG, rfl⟩
  obtain ⟨r, hr0, hrG⟩ := nhds_basis_closedBall.mem_iff.1 hG'
  let E : ContinuousMap.HomotopyEquiv (sphere (φ p) r) (univ \ {φ p} : Set ℂ) :=
    (starConvex_univ (𝕜 := ℝ) (φ p)).sphereHomotopyEquiv hr0 (subset_univ _)
  have hβ : IsEmbedding (φ ∘ α) := φ.isEmbedding.comp hα
  have hβr : range (φ ∘ α) = univ \ {φ p} := by
    rw [range_comp, hαr]
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mem_univ _, fun e => hu (φ.injective e)⟩
    · rintro ⟨-, hw⟩
      exact ⟨φ.symm w, fun e => hw (by rw [← (e : φ.symm w = p), φ.apply_symm_apply]; rfl),
        φ.apply_symm_apply w⟩
  let eB : B ≃ₜ (univ \ {φ p} : Set ℂ) := hβ.toHomeomorph.trans (Homeomorph.setCongr hβr)
  have hB : InfCyc B := infCyc_circle.of_homotopyEquiv
    (eB.toHomotopyEquiv.trans (E.symm.trans (sphereCircleHomeomorph (φ p) hr0).toHomotopyEquiv))
  refine ⟨hB, ?_⟩
  -- the circle, lifted to `C`
  have hγ : IsEmbedding (φ ∘ α ∘ j) := φ.isEmbedding.comp (hα.comp hj)
  have hγr : sphere (φ p) r ⊆ range (φ ∘ α ∘ j) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hrG (sphere_subset_closedBall hw)
    have hup : u ≠ p := by
      rintro rfl
      rw [mem_sphere, dist_self] at hw
      exact hr0.ne hw
    have h2 : u ∈ range (α.comp j) := by
      rw [hr]
      exact ⟨hu, hup⟩
    obtain ⟨c, hc⟩ := h2
    exact ⟨c, congrArg φ hc⟩
  let l : C(sphere (φ p) r, C) := ⟨fun w => hγ.toHomeomorph.symm ⟨w, hγr w.2⟩,
    hγ.toHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩
  have hl : ∀ w, φ (α (j (l w))) = w := fun w =>
    congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ⟨w, hγr w.2⟩)
  let eB' : C(B, (univ \ {φ p} : Set ℂ)) := ⟨eB, eB.continuous⟩
  have hE : (eB'.comp j).comp l = E.toFun := ContinuousMap.ext fun w => Subtype.ext (hl w)
  obtain ⟨w⟩ : Nonempty (sphere (φ p) r) := ⟨(sphereCircleHomeomorph (φ p) hr0).symm 1⟩
  have hs : Function.Surjective (FundamentalGroup.map j (l w)) := by
    intro g
    have h1 : Function.Surjective (FundamentalGroup.map ((eB'.comp j).comp l) w) := by
      rw [hE]
      exact (E.fundamentalGroup_map_bijective w).2
    obtain ⟨u, hu⟩ := h1 (FundamentalGroup.map eB' (j (l w)) g)
    refine ⟨FundamentalGroup.map l w u, ?_⟩
    apply (eB.toHomotopyEquiv.fundamentalGroup_map_bijective (j (l w))).1
    refine Eq.trans ?_ hu
    rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp]
    rfl
  exact fun c => FundamentalGroup.map_surjective_of_path j (PathConnectedSpace.somePath _ _) hs

end RelativeAC.Top
