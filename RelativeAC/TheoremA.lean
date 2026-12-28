/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.DimFour.Main
import RelativeAC.Top.DimThree
import RelativeAC.Top.Contract.Main

/-!
# Theorem A

`theoremA`: there are finite contractible 2-complexes `X₁`, `X₂` with a common subcomplex `L`, each with two 2-cells
outside `L`, such that a deformation of dimension 4 which leaves `L` fixed transforms `X₁` into `X₂`, but no such
deformation of dimension 3 does. The definitions are in `TopStatement.lean`. No hypothesis is used.

`L` is the complex of the presentation of `𝒢`; the 2-cells of `X₁` are attached along the words `abc⁻¹`, `bd⁻¹`, those of
`X₂` along `b`, `d` (`Top/Example.lean`). The parts of the proof:

* `contractible_XEx₁`, `contractible_XEx₂` (`Top/Contract/`);
* `not_deforms_three`, part (i): no deformation of dimension 3, from Theorem B (`Top/DimThree.lean`);
* `deforms_four`, part (ii): the deformation of dimension 4 (`Top/DimFour/`).
-/

open Set Topology TauCeti

namespace RelativeAC

/-- **Theorem A for the example.** -/
theorem theoremA_example :
    RelCWComplex.Finite (univ : Set LEx) ∧ PathConnectedSpace LEx ∧
    (∀ n, 3 ≤ n → IsEmpty (RelCWComplex.cell (univ : Set LEx) n)) ∧
    IsTwoCellExtension 2 (XEx words₁) ∧ IsTwoCellExtension 2 (XEx words₂) ∧
    ContractibleSpace (XEx words₁).carrier ∧ ContractibleSpace (XEx words₂).carrier ∧
    Deforms 4 (XEx words₁) (XEx words₂) ∧ ¬ Deforms 3 (XEx words₁) (XEx words₂) :=
  ⟨finite_LEx, inferInstance, fun _ hn => PresentationComplex.isEmpty_cell _ hn,
    isTwoCellExtension_XEx _, isTwoCellExtension_XEx _, contractible_XEx₁, contractible_XEx₂, deforms_four, not_deforms_three⟩

/-- **Theorem A.** -/
theorem theoremA : TheoremA :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := theoremA_example
  ⟨LEx, inferInstance, inferInstance, inferInstance, h₁, h₂, h₃, XEx words₁, XEx words₂, h₄, h₅, h₆, h₇, h₈, h₉⟩

end RelativeAC
