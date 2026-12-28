/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Pushout
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.CategoryTheory.Groupoid.SingleObj

/-!
# Free products with `ℤ`, and functors to a group

* `extend f y : P ∗ ⟨t⟩ → G`, the homomorphism given by `f : P → G` and `t ↦ y`; `extend_bijective_mul`: if it is bijective,
  then so is the one for `f a · y · f b`.
* Functors from a groupoid to a group `K` (as the one-object category `SingleObj K`): `coboundary`, extensionality, and
  `singleObj_map_const` (such a functor is trivial on paths which are mapped to constant paths).
-/

open CategoryTheory Set Topology

noncomputable section

namespace RelativeAC.Top

/-! ### Algebra -/

section Algebra

open Monoid

variable {P G : Type*} [Group P] [Group G]

/-- The homomorphism `P ∗ ⟨t⟩ → G` given by `f` and `t ↦ y`. -/
abbrev extend (f : P →* G) (y : G) : Coprod P (FreeGroup Unit) →* G :=
  Coprod.lift f (FreeGroup.lift fun _ : Unit => y)

theorem extend_inl (f : P →* G) (y : G) (p : P) : extend f y (Coprod.inl p) = f p := by simp

theorem extend_t (f : P →* G) (y : G) : extend f y (Coprod.inr (FreeGroup.of ())) = y := by simp

theorem extend_hom_ext {M : Type*} [Monoid M] {f g : Coprod P (FreeGroup Unit) →* M}
    (h₁ : ∀ p, f (Coprod.inl p) = g (Coprod.inl p))
    (h₂ : f (Coprod.inr (FreeGroup.of ())) = g (Coprod.inr (FreeGroup.of ()))) : f = g :=
  Coprod.hom_ext (MonoidHom.ext h₁) (FreeGroup.ext_hom _ _ fun _ => h₂)

/-- Change of the free generator by elements of `P`. -/
theorem extend_bijective_mul {f : P →* G} {y : G} (h : Function.Bijective (extend f y)) (a b : P) :
    Function.Bijective (extend f (f a * y * f b)) := by
  let t : Coprod P (FreeGroup Unit) := Coprod.inr (FreeGroup.of ())
  let s (a b : P) : Coprod P (FreeGroup Unit) →* Coprod P (FreeGroup Unit) :=
    extend Coprod.inl (Coprod.inl a * t * Coprod.inl b)
  have hs (a b : P) : (s a b).comp (s a⁻¹ b⁻¹) = MonoidHom.id _ := by
    refine extend_hom_ext (fun p => ?_) ?_
    · simp only [s, MonoidHom.comp_apply, extend_inl, MonoidHom.id_apply]
    · simp only [s, MonoidHom.comp_apply, extend_t, map_mul, extend_inl, t, MonoidHom.id_apply]
      simp [mul_assoc]
  have hb : Function.Bijective (s a b) := by
    refine Function.bijective_iff_has_inverse.2 ⟨s a⁻¹ b⁻¹, fun x => ?_, fun x => ?_⟩
    · have := DFunLike.congr_fun (hs a⁻¹ b⁻¹) x
      simpa using this
    · exact DFunLike.congr_fun (hs a b) x
  have he : extend f (f a * y * f b) = (extend f y).comp (s a b) := by
    refine extend_hom_ext (fun p => ?_) ?_
    · simp only [s, MonoidHom.comp_apply, extend_inl]
    · simp only [s, MonoidHom.comp_apply, extend_t, map_mul, extend_inl, t]
  rw [he, MonoidHom.coe_comp]
  exact h.comp hb

end Algebra

/-! ### Functors to a group -/

section Functors

/-- Equality of functors to a one-object category can be tested on arrows. -/
theorem singleObj_functor_ext {C K : Type*} [Category C] [Monoid K] {F G : C ⥤ SingleObj K}
    (h : ∀ (a b : C) (p : a ⟶ b), F.map p = G.map p) : F = G :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun a b p => heq_of_eq (h a b p)

theorem map_eq_of_functor_eq {C K : Type*} [Category C] [Monoid K] {F G : C ⥤ SingleObj K} (h : F = G)
    {a b : C} (p : a ⟶ b) : F.map p = G.map p := by subst h; rfl

/-- The functor `p ↦ g(b) g(a)⁻¹`, for an arrow `p : a → b`. -/
def coboundary {C K : Type*} [Category C] [Group K] (g : C → K) : C ⥤ SingleObj K where
  obj _ := SingleObj.star K
  map {a b} _ := (g b * (g a)⁻¹ : K)
  map_id a := mul_inv_cancel (g a)
  map_comp {a b c} _ _ := show g c * (g a)⁻¹ = (g c * (g b)⁻¹) * (g b * (g a)⁻¹) by simp [mul_assoc]

theorem singleObj_map_eqToHom {C K : Type*} [Category C] [Monoid K] (F : C ⥤ SingleObj K) {a b : C} (h : a = b) :
    F.map (eqToHom h) = (1 : K) := by
  subst h; simp [SingleObj.id_as_one]

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]

/-- A functor to a group is trivial on a path which is mapped to a constant path. -/
theorem singleObj_map_const {K : Type*} [Monoid K] (F : FundamentalGroupoid W ⥤ SingleObj K) (r : C(X, W))
    {a b : X} (γ : Path a b) (h : ∀ t, r (γ t) = r a) :
    F.map ((FundamentalGroupoid.map r).map
      (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)) = (1 : K) := by
  have h₁ : (FundamentalGroupoid.map r).map
      (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
      (Path.Homotopic.Quotient.mk (γ.map r.continuous) :
        FundamentalGroupoid.mk (r a) ⟶ FundamentalGroupoid.mk (r b)) := rfl
  rw [h₁, Path.Homotopic.Quotient.mk_eq_eqToHom_of_forall_apply_eq _ h]
  exact singleObj_map_eqToHom F _

end Functors

theorem singleObj_map_comp {C K : Type*} [Category C] [Group K] (G : C ⥤ SingleObj K) {a b c : C} (p : a ⟶ b)
    (q : b ⟶ c) : G.map (p ≫ q) = ((G.map q : K) * (G.map p : K) : K) := G.map_comp p q

theorem singleObj_map_inv {C K : Type*} [Groupoid C] [Group K] (G : C ⥤ SingleObj K) {a b : C} (p : a ⟶ b) :
    G.map (inv p) = ((G.map p : K)⁻¹ : K) := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← singleObj_map_comp, IsIso.hom_inv_id]
  exact G.map_id a

end RelativeAC.Top
