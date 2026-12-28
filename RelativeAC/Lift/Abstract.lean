/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Gluing two maps along the outside of a compact set

Let `i, j : A → P` agree outside `K ⊆ A`, and let `F : P → X` have `F⁻¹(T) ⊆ S`. For `c ∈ H_n(A, A ∖ K)` the class
`i_* c - j_* c ∈ H_n(P, P ∖ S)` has boundary zero, so it comes from `H_n(P)`. If `F` factors up to homotopy
through a space `Z` with `H_n(Z) = 0`, then `F_*` is zero on such classes, and `(F ∘ i)_* = (F ∘ j)_*`.
-/

open CategoryTheory CategoryTheory.Limits TauCeti Function AlgebraicTopology

namespace RelativeAC.Lift

variable {A P X Z : Type} [TopologicalSpace A] [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Z] (R : ModuleCat.{0} ℤ)

/-- **Two sheets which agree outside `K`.** Let `i₊, i₋ : A → P` agree outside `K`, and let `g` be a map on
`H_n(P, P ∖ S)` which vanishes on classes from `H_n(P)`. Then `i₊` and `i₋` agree after `g`. -/
theorem sheets {S : Set P} {K : Set A} (i j : C(A, P)) (hi : i ⁻¹' S ⊆ K) (hj : j ⁻¹' S ⊆ K)
    (hij : ∀ a, a ∉ K → i a = j a) (m : ℕ) {H : ModuleCat.{0} ℤ}
    (g : localHomology R S (m + 1) ⟶ H)
    (hg : (TopPair.ofSubset (Sᶜ : Set (TopCat.of P))).singularHomologyπ R (m + 1) ≫ g = 0) :
    localHomologyMap R i hi (m + 1) ≫ g = localHomologyMap R j hj (m + 1) ≫ g := by
  have hsnd : TopPair.Hom.snd (TopPair.ofSubsetMap (X := TopCat.of A) (Y := TopCat.of P) (B := Kᶜ)
        (B' := Sᶜ) (TopCat.ofHom i)
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hi))) =
      TopPair.Hom.snd (TopPair.ofSubsetMap (X := TopCat.of A) (Y := TopCat.of P) (B := Kᶜ)
        (B' := Sᶜ) (TopCat.ofHom j)
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hj))) := by
    ext a
    exact Subtype.ext (hij a.1 a.2)
  have h1 := TopPair.singularHomologyδ_naturality R (TopPair.ofSubsetMap (X := TopCat.of A)
    (Y := TopCat.of P) (B := Kᶜ) (B' := Sᶜ) (TopCat.ofHom i)
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hi))) (m + 1) m rfl
  have h2 := TopPair.singularHomologyδ_naturality R (TopPair.ofSubsetMap (X := TopCat.of A)
    (Y := TopCat.of P) (B := Kᶜ) (B' := Sᶜ) (TopCat.ofHom j)
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hj))) (m + 1) m rfl
  rw [hsnd, h2, ← localHomologyMap_def R i hi, ← localHomologyMap_def R j hj] at h1
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (Sᶜ : Set (TopCat.of P))).singularHomology_exact_relative R (m + 1) m rfl)
  ext c
  have h3 := ConcreteCategory.congr_hom h1 c
  obtain ⟨b, hb⟩ := hex (localHomologyMap R i hi (m + 1) c - localHomologyMap R j hj (m + 1) c)
    ((map_sub _ _ _).trans (sub_eq_zero.2 h3.symm))
  have h4 := ConcreteCategory.congr_hom hg b
  have h5 : g (localHomologyMap R i hi (m + 1) c - localHomologyMap R j hj (m + 1) c) = 0 := by
    rw [← hb]
    exact h4
  rw [map_sub] at h5
  exact sub_eq_zero.1 h5

/-- A map which factors up to homotopy through a space with `H_n = 0` induces zero from `H_n(P)` to relative
homology. -/
theorem absolute_eq_zero {S : Set P} {T : Set X} (F : C(P, X)) (hF : F ⁻¹' T ⊆ S) (G : C(P, Z))
    (J : C(Z, X)) (hh : F.Homotopic (J.comp G)) (n : ℕ)
    (hZ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R).obj (TopCat.of Z))) :
    (TopPair.ofSubset (Sᶜ : Set (TopCat.of P))).singularHomologyπ R n ≫ localHomologyMap R F hF n =
      0 := by
  rw [← homologyMap_comp_singularHomologyπ_ofSubset R F hF n, hh.homologyMap_eq R n]
  have h1 : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (J.comp G))) R n = 0 := by
    have h2 : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (J.comp G))) R n =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R).map (TopCat.ofHom G) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R).map (TopCat.ofHom J) :=
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R).map_comp (TopCat.ofHom G)
        (TopCat.ofHom J)
    rw [h2, hZ.eq_zero_of_tgt (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R).map
      (TopCat.ofHom G)), zero_comp]
    rfl
  rw [h1]
  exact zero_comp

/-- **The two halves of a glued map.** Let `F : P → X` satisfy `F⁻¹(T) ⊆ S`, and let `i, j : A → P` agree
outside `K`. If `F` factors up to homotopy through a space `Z` with `H_n(Z) = 0`, then `F ∘ i` and `F ∘ j`
induce the same map `H_n(A, A ∖ K) → H_n(X, X ∖ T)`. -/
theorem localHomologyMap_eq_of_glued {S : Set P} {K : Set A} {T : Set X} (i j : C(A, P))
    (hi : i ⁻¹' S ⊆ K) (hj : j ⁻¹' S ⊆ K) (hij : ∀ a, a ∉ K → i a = j a) (F : C(P, X))
    (hF : F ⁻¹' T ⊆ S) (G : C(P, Z)) (J : C(Z, X)) (hh : F.Homotopic (J.comp G)) (m : ℕ)
    (hZ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj R).obj (TopCat.of Z)))
    (f f' : C(A, X)) (hf : f = F.comp i) (hf' : f' = F.comp j) (h : f ⁻¹' T ⊆ K) (h' : f' ⁻¹' T ⊆ K) :
    localHomologyMap R f h (m + 1) = localHomologyMap R f' h' (m + 1) := by
  subst hf
  subst hf'
  have e := sheets R i j hi hj hij m _ (absolute_eq_zero R F hF G J hh (m + 1) hZ)
  exact (localHomologyMap_comp R i F hi hF (m + 1)).symm.trans
    (e.trans (localHomologyMap_comp R j F hj hF (m + 1)))

end RelativeAC.Lift
