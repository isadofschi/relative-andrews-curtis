/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimFour.Presentation
import RelativeAC.Top.Example
import RelativeAC.Abelian
import RelativeAC.NormalGen

/-!
# Theorem A, part (ii): the deformation of dimension 4

`deforms_four`: a deformation of dimension 4 which leaves `L` fixed transforms `X₁` into `X₂`. The pairs of words are

  `(abc⁻¹, bd⁻¹)`, `(d, bd⁻¹)`, `(d, b)`, `(b, d)`.

Each of them normally generates `𝒢`. In the abelianization `a = b` and `c = d`; so `abc⁻¹` is `d` up to the square of
`bd⁻¹`, and `bd⁻¹` is `b` up to a power of `d`. Hence `deforms_of_words` applies twice. No hypothesis is used
(Whitehead's theorem is not needed). This is the only file of `DimFour/` which uses the relators and the words of the
example.
-/

open TauCeti Set

namespace RelativeAC

open _root_.RelativeAC.Top

theorem finite_gen : Finite Gen := Finite.of_injective
  (fun s : Gen => (Gen.rec 0 1 2 3 s : Fin 4)) (by intro x y; cases x <;> cases y <;> simp)

theorem finite_relators : Finite relators := Set.Finite.to_subtype (by simp [relators])

/-- Two words normally generate if the letters `b`, `d` are in the normal closure. -/
theorem normalClosure_words (u v : FreeGroup Gen)
    (hb : Gen.b.g ∈ Subgroup.normalClosure {PresentedGroup.mk relators u, PresentedGroup.mk relators v})
    (hd : Gen.d.g ∈ Subgroup.normalClosure {PresentedGroup.mk relators u, PresentedGroup.mk relators v}) :
    Subgroup.normalClosure (range fun i => PresentedGroup.mk relators (![u, v] i)) = ⊤ := by
  have e : (range fun i => PresentedGroup.mk relators (![u, v] i)) =
      {PresentedGroup.mk relators u, PresentedGroup.mk relators v} := by
    ext g
    simp [Fin.exists_fin_two, eq_comm]
  rw [e, eq_top_iff, ← normallyGenerates_P₂]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hb, hd]

open Gen in
/-- **Theorem A, part (ii)**: a deformation of dimension 4. -/
theorem deforms_four : Deforms 4 (XEx words₁) (XEx words₂) := by
  have := finite_gen
  have := finite_relators
  have mem₁ (g h : 𝒢) : g ∈ Subgroup.normalClosure {g, h} := Subgroup.subset_normalClosure (by simp)
  have mem₂ (g h : 𝒢) : h ∈ Subgroup.normalClosure {g, h} := Subgroup.subset_normalClosure (by simp)
  have e₁ : (fun i => PresentedGroup.mk relators (words₁ i)) = P₁ := funext mk_words.1
  have h₁ : Subgroup.normalClosure (range fun i => PresentedGroup.mk relators (![b.w * d.w⁻¹, a.w * b.w * c.w⁻¹] i)) = ⊤ := by
    refine Eq.trans ?_ (e₁ ▸ normallyGenerates_P₁ :
      Subgroup.normalClosure (range fun i => PresentedGroup.mk relators (words₁ i)) = ⊤)
    congr 1
    ext g
    simp [Fin.exists_fin_two, words₁, or_comm]
  have hbd : b.g * d.g⁻¹ * d.g = b.g := inv_mul_cancel_right _ _
  have h₂ : Subgroup.normalClosure (range fun i => PresentedGroup.mk relators (![b.w * d.w⁻¹, d.w] i)) = ⊤ :=
    normalClosure_words _ _ (hbd ▸ mul_mem (mem₁ (b.g * d.g⁻¹) d.g) (mem₂ (b.g * d.g⁻¹) d.g)) (mem₂ (b.g * d.g⁻¹) d.g)
  have h₂' : Subgroup.normalClosure (range fun i => PresentedGroup.mk relators (![d.w, b.w * d.w⁻¹] i)) = ⊤ :=
    normalClosure_words _ _ (hbd ▸ mul_mem (mem₂ d.g (b.g * d.g⁻¹)) (mem₁ d.g (b.g * d.g⁻¹))) (mem₁ d.g (b.g * d.g⁻¹))
  have h₃ : Subgroup.normalClosure (range fun i => PresentedGroup.mk relators (![d.w, b.w] i)) = ⊤ :=
    normalClosure_words _ _ (mem₂ d.g b.g) (mem₁ d.g b.g)
  have hab : Group.Abelianization.of a.g = Group.Abelianization.of b.g ∧
      Group.Abelianization.of c.g = Group.Abelianization.of d.g := by
    have h := relations_gen.map (Group.Abelianization.of (G := 𝒢))
    exact ⟨(wordU_comm _ _).symm.trans h.ab, (wordU_comm _ _).symm.trans h.cd⟩
  refine .trans _ _ _ (deforms_swap relators 4 (a.w * b.w * c.w⁻¹) (b.w * d.w⁻¹)) (.trans _ _ _
    (deforms_of_words relators (b.w * d.w⁻¹) (a.w * b.w * c.w⁻¹) d.w h₁ h₂ 2 ?_) (.trans _ _ _
    (deforms_swap relators 4 (b.w * d.w⁻¹) d.w) (.trans _ _ _
    (deforms_of_words relators d.w (b.w * d.w⁻¹) b.w h₂' h₃ (-1) ?_) (deforms_swap relators 4 d.w b.w))))
  · change Group.Abelianization.of (a.g * b.g * c.g⁻¹) =
      Group.Abelianization.of d.g * Group.Abelianization.of (b.g * d.g⁻¹) ^ (2 : ℤ)
    simp only [map_mul, map_inv, hab.1, hab.2]
    rw [zpow_ofNat, pow_two]
    generalize Group.Abelianization.of b.g = β
    generalize Group.Abelianization.of d.g = ε
    rw [mul_mul_mul_comm, mul_left_comm, mul_inv_cancel_left]
  · change Group.Abelianization.of (b.g * d.g⁻¹) = Group.Abelianization.of b.g * Group.Abelianization.of d.g ^ (-1 : ℤ)
    rw [map_mul, map_inv, zpow_neg_one]

end RelativeAC
