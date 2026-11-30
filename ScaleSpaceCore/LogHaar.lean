/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import ScaleSpaceCore.CylinderDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dilations of `dy/(ℓy)` and the Haar measure of the circle of phases

Home: none (standard analysis in Mathlib's types: the change of variables `y ↦ cy` for Lebesgue
measure and for `dy/(ℓy)`, steps of Paper VI's proofs with no blueprint node of their own)

`∫⁻ f(cy) dy = c⁻¹ ∫⁻ f` for `c > 0` (`lintegral_comp_const_mul_of_pos`), the same for `dy/(ℓy)`
without the factor (`lintegral_logHaar_comp_mul`, `map_logHaar_mul`); the density of `logHaar` is
measurable; `haarPhase` is the restriction of `logHaar` to `[1,q)` (`haarPhase_eq_restrict`), a
probability measure (`isProbabilityMeasure_haarPhase`), null off `[1,q)` (`haarPhase_compl_Ico`);
both are s-finite; a measure null on `(-∞,0]` is carried by `(0,∞)` (`ae_pos_of_Iic_zero`).

Moved by Q-0915, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`) at
`pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`; every file below is identical at
development main `630437f`): `Formalization/Pyramids/LineAppendix/StrataCylinder.lean` and
`Formalization/Pyramids/LineAppendix/StrataCylinderJump.lean`, the declarations the moved proofs
read. **One rename:** Paper VI's `lintegral_comp_const_mul` is `lintegral_comp_const_mul_of_pos`
here, since `L1Operators` already has a `ScaleSpace.lintegral_comp_const_mul` (for `c ≠ 0`, with
`|c⁻¹|`); statement and proof unchanged. The strata-cylinder results themselves stayed: they are
stated in `IsSurfacePair` and the `q`-Cin vocabulary.
-/

set_option autoImplicit false

namespace ScaleSpace

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-! ## Dilations of Lebesgue measure and of `dy/(ℓy)` -/

/-- `∫⁻ f(cy) dy = c⁻¹ ∫⁻ f` for `c > 0`. -/
theorem lintegral_comp_const_mul_of_pos {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f (c * y) = ENNReal.ofReal c⁻¹ * ∫⁻ u, f u := by
  set e := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv with he
  have h1 : ∫⁻ y, f (c * y) = ∫⁻ y, f (e y) := rfl
  have hmap : Measure.map e (volume : Measure ℝ) = ENNReal.ofReal |c⁻¹| • volume :=
    Real.map_volume_mul_left hc.ne'
  rw [h1, ← lintegral_map_equiv f e, hmap, lintegral_smul_measure, abs_of_pos (inv_pos.2 hc),
    smul_eq_mul]

/-- `∫⁻ G d(dy/(ℓy)) = ∫⁻_{(0,∞)} G(y)/(ℓy) dy`. -/
theorem lintegral_logHaar (q : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂(logHaar q) = ∫⁻ y in Ioi 0, ENNReal.ofReal (1 / (Real.log q * y)) * G y := by
  rw [logHaar, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG]
  rfl

/-- **`dy/(ℓy)` is invariant under every dilation**: `∫ G(cy) dy/(ℓy) = ∫ G(y) dy/(ℓy)`. -/
theorem lintegral_logHaar_comp_mul (q : ℝ) {c : ℝ} (hc : 0 < c) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ y, G (c * y) ∂(logHaar q) = ∫⁻ y, G y ∂(logHaar q) := by
  rw [lintegral_logHaar q
      (show Measurable fun y => G (c * y) from hG.comp (measurable_const_mul c)),
    lintegral_logHaar q hG,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  set F : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator
    (fun u => ENNReal.ofReal (1 / (Real.log q * u)) * G u) with hF
  have e : ∀ y : ℝ, (Ioi (0 : ℝ)).indicator
      (fun y => ENNReal.ofReal (1 / (Real.log q * y)) * G (c * y)) y =
        ENNReal.ofReal c * F (c * y) := by
    intro y
    rw [hF]
    by_cases hy : 0 < y
    · have hcy : 0 < c * y := mul_pos hc hy
      rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy),
        indicator_of_mem (show c * y ∈ Ioi (0 : ℝ) from hcy), ← mul_assoc,
        ← ENNReal.ofReal_mul hc.le]
      congr 2
      field_simp
    · have hcy : ¬ 0 < c * y := fun h => hy (pos_of_mul_pos_right h hc.le)
      rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy),
        indicator_of_notMem (show c * y ∉ Ioi (0 : ℝ) from hcy), mul_zero]
  simp_rw [e]
  rw [lintegral_comp_const_mul_of_pos hc (fun u => ENNReal.ofReal c * F u),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

theorem measurable_logHaar_density (q : ℝ) :
    Measurable fun y : ℝ => ENNReal.ofReal (1 / (Real.log q * y)) := by fun_prop

/-- `η` is `dy/(ℓy)` restricted to `[1,q)`. -/
theorem haarPhase_eq_restrict {q : ℝ} : haarPhase q = (logHaar q).restrict (Ico 1 q) := by
  rw [logHaar, restrict_withDensity measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    (inter_eq_left (s := Ico 1 q) (t := Ioi (0 : ℝ))).2
      (fun y hy => show (0 : ℝ) < y from lt_of_lt_of_le one_pos hy.1), haarPhase]

/-- **`η` is a probability measure**: `∫₁^q dθ/(ℓθ) = 1`. -/
theorem isProbabilityMeasure_haarPhase {q : ℝ} (hq : 1 < q) :
    IsProbabilityMeasure (haarPhase q) := by
  have hl : 0 < Real.log q := Real.log_pos hq
  constructor
  have hint : IntegrableOn (fun θ : ℝ => 1 / (Real.log q * θ)) (Icc 1 q) := by
    refine ContinuousOn.integrableOn_Icc (fun θ hθ => ?_)
    have : (Real.log q * θ) ≠ 0 := (mul_pos hl (lt_of_lt_of_le one_pos hθ.1)).ne'
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id) this).continuousWithinAt
  rw [haarPhase, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    setLIntegral_congr Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      (hint.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun θ hθ =>
        (one_div_pos.2 (mul_pos hl (lt_trans one_pos hθ.1))).le)),
    ← intervalIntegral.integral_of_le hq.le]
  simp_rw [one_div, mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith), div_one,
    inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]

instance {q : ℝ} : SFinite (logHaar q) := by rw [logHaar]; infer_instance

instance {q : ℝ} : SFinite (haarPhase q) := by rw [haarPhase]; infer_instance

/-! ## (1), the integrability -/

/-- A measure null on `(-∞,0]` is carried by `(0,∞)`. -/
theorem ae_pos_of_Iic_zero {ρ : Measure ℝ} (h : ρ (Iic 0) = 0) : ∀ᵐ r ∂ρ, 0 < r := by
  rw [ae_iff]
  convert h using 2
  ext r
  simp

/-! ## Rotations of the cylinder -/

/-- `dy/(ℓy)` is invariant under `y ↦ cy`. -/
theorem map_logHaar_mul (q : ℝ) {c : ℝ} (hc : 0 < c) :
    (logHaar q).map (fun y => c * y) = logHaar q := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul c) hs,
    ← lintegral_indicator_one (measurable_const_mul c hs), ← lintegral_indicator_one hs]
  exact lintegral_logHaar_comp_mul q hc (measurable_one.indicator hs)

/-! ## The Haar measure `η` of the circle -/

theorem haarPhase_compl_Ico (q : ℝ) : haarPhase q (Ico 1 q)ᶜ = 0 := by
  rw [haarPhase_eq_restrict, Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self,
    measure_empty]

end ScaleSpace
