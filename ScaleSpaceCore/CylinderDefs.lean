/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The cylinder, the Haar measure of the circle of phases, and the phase entropy: definitions

Home: pyramids:def:phase-entropy, def:q-covariant-line

The vocabulary of Paper VI's generic measure layer, in Mathlib's types: the dilations `q^ℤ`
(`qPowers`) and the closed subgroups of `((0,∞), ×)` (`IsClosedPosSubgroup`); the octave index
`⌊log_q t⌋` (`dgLevel`) and the class `[y] ∈ [1,q)` of `y > 0` modulo `q^ℤ` (`qClass`); the open
quadrant (`quadrant`), the diagonal dilation (`scaleDiag`), the slab measures `Λ((s,t] × ·)`
(`slab`) with their integrability (`IsLevyIntegrableSurface`) and the condition on a Gaussian part
(`IsSurfaceGaussian`); the cylinder `[1,q) × (0,∞)` (`cylinder`, `cylinderChart`), the cylinder
measure of `Λ` (`cylMeasure`), the orbits of the dilation and their mixtures (`knotAtomOrbit`,
`orbitMixture`), the weight of (A.e3) and its integrability (`cylWeight`, `IsCylIntegrable`), the
Gaussian spread (`gaussSpread`); the Haar probability measure `dθ/(ℓθ)` of the circle `(0,∞)/q^ℤ`
and `dy/(ℓy)` on `(0,∞)` (`haarPhase`, `logHaar`); the step `Ψ_1(q ·) - Ψ_1` of a knot exponent
(`knotStep`); the `r`-marginal, the disintegration and the
phase entropy (`rMarginal`, `IsPhaseDisintegration`, `phaseEntropy`), and the fold, the rotation and
the rotated fibres (`foldMeasure`, `qRot`, `foldedStepNorm`, `rotatedFibre`). Definitions only.

Moved by Q-0915, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`, package
`Pyramids`) at `pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`; every file below is
identical at development main `630437f`): `qPowers`, `IsClosedPosSubgroup` and `dgLevel` from
`Formalization/Pyramids/Defs/Line.lean`, the rest from
`Formalization/Pyramids/Defs/LineAppendix.lean`. That file's symmetric and family vocabulary
(`IsQFamily`, `lineExponent`, `HasExpData`, `IsSurfacePair`, `IsFamilyPair`, `IsSurfaceDataOf`, the
`q`-Cin rays, the modulation orbit, the examples of § A.4–A.5) stayed there: its statements read
structures only Paper VI uses. `knotStep`, from the same `Defs/LineAppendix.lean`, was moved by
Q-0919, because Paper II cites `def:modulation-orbit` for it; the rest of that node's vocabulary
(`IsKnotExponent`, `IsKnotLadder`, `IsStepMeasure`, `HasNoGaussianStep`, `modulationOrbit`)
stayed.

Second demand: Paper II (`causal-classification`, its `adr/0003`) cites the measure layer stated in
these definitions from its blueprint chapters 3–5.
-/

set_option autoImplicit false

namespace ScaleSpace

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Families covariant under one ratio (`def:q-covariant-line`) -/

/-- **The dilations `q^ℤ`**, as a subset of `ℝ`. -/
def qPowers (q : ℝ) : Set ℝ := Set.range fun n : ℤ => q ^ n

/-! ## Closed subgroups of `(0,∞)` (`lem:closed-subgroups`) -/

/-- **`H` is a closed subgroup of `((0,∞), ×)`**: `H ⊆ (0,∞)`, `1 ∈ H`, closed under products
and inverses, and closed in the topology of `(0,∞)`. -/
def IsClosedPosSubgroup (H : Set ℝ) : Prop :=
  H ⊆ Ioi 0 ∧ (1 : ℝ) ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧ (∀ x ∈ H, x⁻¹ ∈ H) ∧
    IsClosed ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' H)

/-! ## The discrete-Gaussian pyramid (`prop:discrete-gaussian-pyramid`) -/

/-- **The octave index** `n` of `t = q^{n+η}`, `n ∈ ℤ`, `η ∈ [0,1)`. -/
noncomputable def dgLevel (q t : ℝ) : ℤ := ⌊Real.logb q t⌋

/-! ## § A.2: the surface measure -/

/-- **`J_c(y, v) := (cy, cv)`**; the diagonal dilation `J` of `thm:surface-measure` is `J_q`. -/
def scaleDiag (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c * p.1, c * p.2)

/-- **The open quadrant `(0,∞)²`**. -/
def quadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- **`Λ((s,t] × ·)`**, the measure `A ↦ Λ((s,t] × A)` on `ℝ`. -/
noncomputable def slab (Λ : Measure (ℝ × ℝ)) (s t : ℝ) : Measure ℝ :=
  (Λ.restrict (Ioc s t ×ˢ univ)).map Prod.snd

/-- **The integrability of `thm:surface-measure`(i)**, at every `t > 0`:
`∫ (1 ∧ v²) Λ((0,t] × dv) < ∞`. -/
def IsLevyIntegrableSurface (Λ : Measure (ℝ × ℝ)) : Prop :=
  ∀ t : ℝ, 0 < t → ∫⁻ v, ENNReal.ofReal (min 1 (v ^ 2)) ∂(slab Λ 0 t) ≠ ⊤

/-- **Condition (ii) of `thm:surface-measure`** on a measure `ℬ` on `(0,∞)`: `ℬ((0,t]) < ∞` for
`t > 0`, and `ℬ(qA) = q² ℬ(A)` for Borel `A ⊆ (0,∞)`. -/
def IsSurfaceGaussian (q : ℝ) (B : Measure ℝ) : Prop :=
  B (Iic 0) = 0 ∧ (∀ t : ℝ, 0 < t → B (Ioc 0 t) ≠ ⊤) ∧
    ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 →
      B ((fun y => q * y) '' A) = ENNReal.ofReal (q ^ 2) * B A

/-! ## § A.2: the cylinder and the knot-atom cascades -/

/-- **`[y] ∈ [1,q)`, the representative of `y > 0` modulo `q^ℤ`**: `q^{-n} y`, `n = ⌊log_q y⌋`. -/
noncomputable def qClass (q y : ℝ) : ℝ := q ^ (-dgLevel q y) * y

/-- **The cylinder `𝒞 = [1,q)_θ × (0,∞)_r`**. -/
def cylinder (q : ℝ) : Set (ℝ × ℝ) := Ico 1 q ×ˢ Ioi 0

/-- **The invariant map `(y, v) ↦ (log y mod ℓ, v/y)`** of `thm:knot-atom-cascades`(1), into
`(ℝ/ℓℤ) × ℝ`, read on `(0,∞)²`. -/
noncomputable def cylinderChart (q : ℝ) (p : ℝ × ℝ) : AddCircle (Real.log q) × ℝ :=
  ((Real.log p.1 : AddCircle (Real.log q)), p.2 / p.1)

/-- **`σ`, the cylinder measure of `Λ`**: the image of `Λ` restricted to `[1,q) × (0,∞)` under
`(y, v) ↦ (y, v/y)`. -/
noncomputable def cylMeasure (q : ℝ) (Λ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Λ.restrict (cylinder q)).map fun p => (p.1, p.2 / p.1)

/-- **`Λ^{(θ,r)} := ∑_{n ∈ ℤ} δ_{(θq^n, rθq^n)}`**, one orbit of `J`. -/
noncomputable def knotAtomOrbit (q θ r : ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun n : ℤ => Measure.dirac (θ * q ^ n, r * θ * q ^ n)

/-- **`Λ_σ := ∫_𝒞 Λ^{(θ,r)} σ(dθ, dr)`**. -/
noncomputable def orbitMixture (q : ℝ) (σ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  σ.bind fun p => knotAtomOrbit q p.1 p.2

/-- **The weight of (A.e3)**, `x² ∧ (1 + log₊ x)`. -/
noncomputable def cylWeight (x : ℝ) : ℝ := min (x ^ 2) (1 + Real.posLog x)

/-- **(A.e3)**: `∫_𝒞 [(rθ)² ∧ (1 + log₊(rθ))] σ(dθ, dr) < ∞`. -/
def IsCylIntegrable (σ : Measure (ℝ × ℝ)) : Prop :=
  ∫⁻ p, ENNReal.ofReal (cylWeight (p.2 * p.1)) ∂σ ≠ ⊤

/-- **`ℬ(A) = ∑_n q^{2n} β(q^{-n}A ∩ [1,q))`**, for `β` a measure on `[1,q)`: the sum of the
images of `β` under `y ↦ q^n y`, weighted by `q^{2n}`. -/
noncomputable def gaussSpread (q : ℝ) (β : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n : ℤ => ENNReal.ofReal (q ^ (2 * n)) • β.map fun y => q ^ n * y

/-- **`η(dθ) := dθ/(ℓθ)` on `[1,q)`**, the Haar probability measure of the circle
`(0,∞)/q^ℤ`. -/
noncomputable def haarPhase (q : ℝ) : Measure ℝ :=
  (volume.restrict (Ico 1 q)).withDensity fun θ => ENNReal.ofReal (1 / (Real.log q * θ))

/-- **`dy/(ℓy)` on `(0,∞)`**. -/
noncomputable def logHaar (q : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y => ENNReal.ofReal (1 / (Real.log q * y))

/-! ## `def:modulation-orbit` -/

/-- **The step `φ := Ψ_1(q ·) - Ψ_1`** of a knot exponent. -/
noncomputable def knotStep (q : ℝ) (Ψ1 : ℝ → ℝ) (ω : ℝ) : ℝ := Ψ1 (q * ω) - Ψ1 ω

/-! ## § A.3: the phase entropy (`def:phase-entropy`) -/

/-- **`ρ̃(A) := σ([1,q) × A)`**, the `r`-marginal of a cylinder measure. -/
noncomputable def rMarginal (q : ℝ) (σ : Measure (ℝ × ℝ)) : Measure ℝ :=
  (σ.restrict (Ico 1 q ×ˢ univ)).map Prod.snd

/-- **`σ(dθ, dr) = π_r(dθ) ρ̃(dr)`** (`def:phase-entropy`): `π` is a measurable family of
probability measures on `[1,q)` with `σ(E) = ∫ π_r({θ : (θ, r) ∈ E}) ρ̃(dr)` for Borel `E`. -/
structure IsPhaseDisintegration (q : ℝ) (σ : Measure (ℝ × ℝ)) (π : ℝ → Measure ℝ) : Prop where
  measurable : Measurable π
  isProbability : ∀ r : ℝ, IsProbabilityMeasure (π r)
  carried : ∀ r : ℝ, π r (Ico 1 q)ᶜ = 0
  disintegrates : ∀ E : Set (ℝ × ℝ), MeasurableSet E →
    σ E = ∫⁻ r, π r ((fun θ => (θ, r)) ⁻¹' E) ∂(rMarginal q σ)

/-- **The phase entropy** `𝔈 := -∫ KL(π_r ‖ η) ρ̃(dr) ∈ [-∞, 0]` (`def:phase-entropy`), of the
cylinder measure `σ` with the disintegration `π`. -/
noncomputable def phaseEntropy (q : ℝ) (σ : Measure (ℝ × ℝ)) (π : ℝ → Measure ℝ) : EReal :=
  -(((∫⁻ r, InformationTheory.klDiv (π r) (haarPhase q) ∂(rMarginal q σ)) : ℝ≥0∞) : EReal)

/-- **`ν°`, the fold of `ν` onto the circle of phases**: its image under `v ↦ [v]`. -/
noncomputable def foldMeasure (q : ℝ) (ν : Measure ℝ) : Measure ℝ := ν.map (qClass q)

/-- **`rot_r[θ] := [rθ]`**, the rotation of the circle by `r`. -/
noncomputable def qRot (q r θ : ℝ) : ℝ := qClass q (r * θ)

/-- **`μ̄° := μ°/|μ|`**, the folded step normalized to a probability measure, `|μ| = μ((0,∞))`. -/
noncomputable def foldedStepNorm (q : ℝ) (m : Measure ℝ) : Measure ℝ :=
  (m univ)⁻¹ • foldMeasure q m

/-- **`P_r := (rot_r)_* π_r`**, the rotated fibre (`prop:phase-entropy-ladder-bound`(1)). -/
noncomputable def rotatedFibre (q : ℝ) (π : ℝ → Measure ℝ) (r : ℝ) : Measure ℝ :=
  (π r).map (qRot q r)

end ScaleSpace
