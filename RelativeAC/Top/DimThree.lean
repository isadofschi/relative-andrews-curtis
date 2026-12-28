/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Bookkeeping.Main
import RelativeAC.Top.Cells.KernelProof
import RelativeAC.Top.Cells.TwoFaces
import RelativeAC.Top.Edge.Edge
import RelativeAC.Top.Edge.Expansion

/-!
# Theorem A, part (i)

`not_deforms_three`: no finite sequence of elementary expansions and collapses of dimension at most `3` which leaves `L` fixed
transforms `X₁` into `X₂`. The definitions are in `TopStatement.lean`. Characteristic maps are not fixed: they may
change during the deformation.
-/

namespace RelativeAC

open _root_.RelativeAC.Top

/-- **Theorem A, part (i).** -/
theorem not_deforms_three : NotDeformsThree :=
  not_deforms_three_of_interface cellClassStatement kernelStatement expansionStatement edgeStatement twoFacesStatement

end RelativeAC
