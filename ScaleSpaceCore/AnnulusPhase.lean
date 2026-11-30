/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The octave phase: the converse of its periodicity

Home: pyramids:thm:annulus-parametrization-phase

For every `Ξ` on `ℝ²`, `ℓ`-periodic in its second argument, `ψ(u, v) := Ξ(u + v; u)` has
`ψ(u + ℓ, v) = ψ(u, v + ℓ)` (`annulus_phase_1_converse`), `ℓ = log q`.

Moved by Q-0919, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`) at
`pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`), from
`Formalization/Pyramids/LineAppendix/AnnulusPhase.lean`. The rest of that file stayed: its
statements read Paper VI's `IsQFamily`, `lineExponent`, `octavePsi`, `octaveXi`,
`IsSymmetricFamily` or `IsCovariantAt`.

Second demand: Paper II (`causal-classification`) cites `thm:annulus-parametrization-phase` from
its blueprint chapters 3–5; its `records/TRANSFER-CHECK-paper-VI-line.md`, entry 3, reads the
converse as reusable.
-/

set_option autoImplicit false

namespace ScaleSpace

/-- **`thm:annulus-parametrization-phase`(1), the converse.** For every `Ξ` on `ℝ²`, `ℓ`-periodic
in its second argument, `ψ(u, v) := Ξ(u + v; u)` has `ψ(u + ℓ, v) = ψ(u, v + ℓ)`. The skeleton's
`1 < q` is not used and was dropped on 2026-11-14 (wave 3d), a strengthening. -/
theorem annulus_phase_1_converse {q : ℝ} (Ξ : ℝ → ℝ → ℝ)
    (hΞ : ∀ w ξ : ℝ, Ξ w (ξ + Real.log q) = Ξ w ξ) :
    ∀ u v : ℝ, Ξ (u + Real.log q + v) (u + Real.log q) = Ξ (u + (v + Real.log q)) u := by
  intro u v
  rw [hΞ]
  congr 1
  ring

end ScaleSpace
