/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Lift.Main
import RelativeAC.Nonvanishing.Main
/-!
# Theorem B

The pairs `P₁ = (abc⁻¹, bd⁻¹)`, `P₂ = (b, d)` in `𝒢 = ⟨a,b | U(a,b) = b⟩ ∗ ⟨c,d | U(c,d) = d⟩` normally generate `𝒢`,
have equivalent images in the abelianization, and are not Andrews–Curtis equivalent, not even after stabilization and up to
automorphisms over `𝒢`. The statement is `RelativeAC.TheoremB` in `Statement.lean`.
-/

namespace RelativeAC

/-- **Theorem B.** -/
theorem theoremB : TheoremB :=
  theoremB_of_statements slideStatement liftIndependence p₁Nonvanishing

end RelativeAC
