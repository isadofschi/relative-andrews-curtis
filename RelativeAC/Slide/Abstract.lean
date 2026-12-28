/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The slide lemma for abstract spaces

Let `M` be an `n`-manifold near `x`, and `Z` a path connected space. For `z₀ ∈ Z` the map
`r(m, z) = (m, z₀)` induces the identity on `H_n(M × Z, (M ∖ x) × Z)`: every class is a cross product `o × y`
with `y ∈ H₀(Z)`, and `H₀(Z)` is fixed by every self-map of `Z`. So a map `Φ : M × Z → M` with
`Φ(m, z₀) = m` induces the same map as the projection `p`, since `Φ ∘ r = p`.
-/

open CategoryTheory CategoryTheory.Limits TauCeti Function MonoidalCategory Module AlgebraicTopology

namespace RelativeAC.Slide

section
variable {M Z E : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For path connected `Z` and any `c : Z → Z`, the map `id × c` induces the identity on
`H_n((M, M ∖ x) × Z; ℤ ⊗ L)`. -/
theorem crossRel_map_id_const [PathConnectedSpace Z] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n) (c : TopCat.of Z ⟶ TopCat.of Z)
    (L : ModuleCat.{0} ℤ) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M) ⊗ₘ c)
          (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (TopCat.of M)) c
            (A := ({x}ᶜ : Set M)) (A' := ({x}ᶜ : Set M)) (fun _ h => h)))
        (𝟙_ (ModuleCat.{0} ℤ) ⊗ L) n = 𝟙 _ := by
  obtain ⟨o, ho⟩ := exists_span_singularHomology_complSingleton_eq_top (k := ℤ) φ hx hn
  have hb := bijective_singularHomologyCrossRel_tmul_complSingleton φ hx (TopCat.of Z) L hn ho 0 n
    (add_zero n)
  have hnat := TopCat.singularHomologyCrossRel_naturality (TopCat.of M) (TopCat.of Z)
    ({x}ᶜ : Set M) (𝟙_ (ModuleCat.{0} ℤ)) L n 0 n (add_zero n) (𝟙 (TopCat.of M))
    (B' := ({x}ᶜ : Set M)) (fun _ h => h) c
  have hid : TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (B := ({x}ᶜ : Set M)) (B' := ({x}ᶜ : Set M))
      (fun _ h => h) = 𝟙 _ := TopPair.hom_ext_of_fst _ rfl
  rw [singularHomology₀_map_eq_id_of_pathConnectedSpace, hid, TopPair.singularHomologyMap_id,
    id_tensorHom_id, Category.id_comp] at hnat
  ext v
  obtain ⟨y, hy⟩ := hb.2 v
  have h2 := ConcreteCategory.congr_hom hnat (o ⊗ₜ y)
  rw [← hy]
  exact h2.symm

/-- An equality of maps on local homology passes to isomorphic coefficients. -/
theorem localHomologyMap_coeff {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f g : C(A, B)) {S : Set A} {T : Set B} (hf : f ⁻¹' T ⊆ S) (hg : g ⁻¹' T ⊆ S) (n : ℕ)
    {R R' : ModuleCat.{0} ℤ} (e : R ≅ R')
    (h : localHomologyMap R f hf n = localHomologyMap R g hg n) :
    localHomologyMap R' f hf n = localHomologyMap R' g hg n := by
  have hf' := TopPair.singularHomologyMap_singularHomologyCoefficientMap e.inv
    (TopPair.ofSubsetMap (X := TopCat.of A) (Y := TopCat.of B) (B := Sᶜ) (B' := Tᶜ)
          (TopCat.ofHom f) ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hf))) n
  have hg' := TopPair.singularHomologyMap_singularHomologyCoefficientMap e.inv
    (TopPair.ofSubsetMap (X := TopCat.of A) (Y := TopCat.of B) (B := Sᶜ) (B' := Tᶜ)
          (TopCat.ofHom g) ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hg))) n
  rw [localHomologyMap_def, localHomologyMap_def] at h ⊢
  rw [h, ← hg'] at hf'
  have hm : Mono ((TopPair.ofSubset (Tᶜ : Set (TopCat.of B))).singularHomologyCoefficientMap
      e.inv n) := by
    have w := (TopPair.singularHomologyCoefficientMap_comp e.inv e.hom
      (TopPair.ofSubset (Tᶜ : Set (TopCat.of B))) n).symm
    rw [e.inv_hom_id, TopPair.singularHomologyCoefficientMap_id] at w
    exact mono_of_mono_fac w
  exact (cancel_mono _).1 hf'

/-- **The slide lemma.** If `Φ(m, z₀) = m`, then `Φ` and the projection induce the same map
`H_n(M × Z, (M ∖ x) × Z; L) → H_n(M, M ∖ x; L)`. -/
theorem slide [PathConnectedSpace Z] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n) (z₀ : Z) (Φ p : C(M × Z, M))
    (hΦz : ∀ m, Φ (m, z₀) = m) (hp1 : ∀ m z, p (m, z) = m)
    (hΦ : Φ ⁻¹' {x} ⊆ {q | q.1 = x}) (hp : p ⁻¹' {x} ⊆ {q | q.1 = x}) (L : ModuleCat.{0} ℤ) :
    localHomologyMap L Φ hΦ n = localHomologyMap L p hp n := by
  refine localHomologyMap_coeff Φ p hΦ hp n (λ_ L) ?_
  let r : C(M × Z, M × Z) := ⟨fun q => (q.1, z₀), by fun_prop⟩
  have hr : r ⁻¹' {q : M × Z | q.1 = x} ⊆ {q | q.1 = x} := fun q hq => hq
  have h1 : localHomologyMap (𝟙_ (ModuleCat.{0} ℤ) ⊗ L) r hr n = 𝟙 _ := by
    rw [localHomologyMap_def]
    exact crossRel_map_id_const φ hx hn (TopCat.ofHom ⟨fun _ => z₀, continuous_const⟩) L
  have h2 := localHomologyMap_comp (𝟙_ (ModuleCat.{0} ℤ) ⊗ L) r Φ hr hΦ n
  rw [h1, Category.id_comp] at h2
  have h3 : Φ.comp r = p := ContinuousMap.ext fun q => (hΦz q.1).trans (hp1 q.1 q.2).symm
  rw [h2, localHomologyMap_congr _ h3]
end
end RelativeAC.Slide
