# Counterexamples to the relative Andrews–Curtis conjecture

Lean 4 formalization of the main results of [[SC26]](https://arxiv.org/abs/2612.45227). Let

> 𝒢 = ⟨a, b | U(a,b) = b⟩ ∗ ⟨c, d | U(c,d) = d⟩, where U(x,y) = xyx⁻¹y⁻¹xy⁻¹x⁻¹yx,

let P₁ = (abc⁻¹, bd⁻¹) and P₂ = (b, d), and let F_k be the free group on t₁, …, t_k.

> **Theorem A.** There are finite contractible 2-complexes X₁ and X₂ with a common connected subcomplex L, each obtained from L
> by attaching two 2-cells, such that
> (i) no 3-deformation which leaves L fixed transforms X₁ into X₂;
> (ii) a 4-deformation which leaves L fixed transforms X₁ into X₂.

> **Theorem B.** The pairs P₁ and P₂ normally generate 𝒢 and have Andrews–Curtis equivalent images in the abelianization of 𝒢. For
> every k ≥ 0 and every automorphism φ of 𝒢 ∗ F_k which is the identity on 𝒢, the tuples (P₁, t₁, …, t_k) and
> φ(P₂, t₁, …, t_k) are not Andrews–Curtis equivalent in 𝒢 ∗ F_k.

> **Corollary.** The group 𝒢 does not satisfy the generalized Andrews–Curtis conjecture of Borovik, Lubotzky and Myasnikov [BLM].

There are no hypotheses. These results do not disprove the Andrews–Curtis conjecture itself.

The proofs build on [Mathlib](https://github.com/leanprover-community/mathlib4) and
[TauCeti](https://github.com/TauCetiProject/TauCeti).

## Contents

| Result | Statement | Proof |
|---|---|---|
| Theorem A | `RelativeAC/TopStatement.lean` | `RelativeAC.theoremA` in `RelativeAC/TheoremA.lean` |
| Theorem A for the example | | `RelativeAC.theoremA_example`, same file |
| Theorem A, part (i) | | `RelativeAC/Top/DimThree.lean` |
| Theorem A, part (ii) | | `RelativeAC/Top/DimFour/` |
| X₁ and X₂ are contractible | | `RelativeAC/Top/Contract/` |
| Theorem B | `RelativeAC/Statement.lean` | `RelativeAC.theoremB` in `RelativeAC/TheoremB.lean` |
| Corollary | `RelativeAC/GeneralizedAC.lean` | `RelativeAC.not_generalizedAC`, same file |
| Lemma 2.1 of [SC26] | `RelativeAC/Top/Realizes.lean` (definitions) | `RelativeAC.acEquivalent_of_deforms` in `RelativeAC/Top/RelativeWright.lean` |

`RelativeAC/Comparison.lean` shows that on n-tuples in the free group of rank n our Andrews–Curtis equivalence is the one of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) and of the
[SAIR challenge](https://github.com/SAIRcompetition/Andrews-Curtis). The definitions compared are copied from these two projects
(both under Apache 2.0).

## Checking the result

What has to be trusted is Lean's kernel, Mathlib and the statements in `comparator/ChallengeA.lean` and
`comparator/ChallengeB.lean`. These two files import only Mathlib. They contain all definitions needed to read Theorem A, Theorem B
and the corollary, and state these with `sorry`.

- The cheap check compares the statements with the ones proved in the project: same statements, same definitions (followed
  recursively), and only the axioms `propext`, `Classical.choice` and `Quot.sound`. It trusts the `.olean` files of the build:
  ```sh
  lake build ChallengeA SolutionA ChallengeB SolutionB
  lake env lean --run comparator/CheckStatements.lean
  ```
- [Comparator](https://github.com/leanprover/comparator) also replays the proofs in the kernel. Run it on a fresh clone, after
  fetching the two caches (see Building) and before `lake build`. It builds in a sandbox: macOS provides one, on Linux install
  `bubblewrap`.
  ```sh
  lake comparator --config comparator/comparatorA.json
  lake comparator --config comparator/comparatorB.json
  ```
- `scripts/Axioms.lean` prints the axioms of the main results; `scripts/Axioms.expected.txt` is its expected output.

## Building

The project uses the Lean version in `lean-toolchain` and depends on TauCeti, which brings Mathlib. Fetch both caches before
building; never compile Mathlib or TauCeti from source.

```sh
lake exe cache get                     # Mathlib
lake cache get --package=TauCeti       # TauCeti
lake build
lake env lean scripts/Axioms.lean      # compare with scripts/Axioms.expected.txt
```

## Autoformalization

This is an autoformalization. It was directed by Iván Sadofschi Costa and written by Claude (Anthropic), model Claude Opus 5.6.

## License

Released under the Apache 2.0 license, see `LICENSE`.

## References

- [SC26] I. Sadofschi Costa, *Counterexamples to the relative Andrews–Curtis conjecture*, [arXiv:2612.45227](https://arxiv.org/abs/2612.45227), 2026.
- [BLM] A. V. Borovik, A. Lubotzky, A. G. Myasnikov, *The finitary Andrews–Curtis conjecture*, [arXiv:1103.1295](https://arxiv.org/abs/1103.1295).
