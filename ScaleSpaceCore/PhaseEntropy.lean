/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import ScaleSpaceCore.LogHaar
import ScaleSpaceCore.PhaseDisintegration
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# The phase entropy: measurability, sign, and when it vanishes

Home: pyramids:lem:kl-measurable, thm:phase-entropy-selection

`r ↦ KL(π_r ‖ η)` is measurable for a measurable family of probability measures
(`measurable_klDiv_kernel`, `lem:kl-measurable`); the phase entropy is at most `0`
(`phaseEntropy_nonpos`) and vanishes iff `π_r = η` for `ρ̃`-almost every `r`
(`phaseEntropy_eq_zero_iff`), iff the cylinder measure is the product `η ⊗ ρ̃`
(`phaseEntropy_eq_zero_iff_prod`, with `eq_prod_of_ae_haarPhase`,
`isPhaseDisintegration_haarPhase_prod`, `rMarginal_haarPhase_prod`); clause (2) of
`thm:phase-entropy-selection` (`phase_entropy_selection_2`); the slabs `Λ((0,t] × ·)` are covariant
under every dilation iff each is the dilate of the slab at `t = 1` (`slab_cov_iff`).

Moved by Q-0915, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`) at
`pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`; every file below is identical at
development main `630437f`): `Formalization/Pyramids/LineAppendix/PhaseEntropy.lean`, all but three
declarations, which stayed there: `lineExponent_cov_iff` and `phase_entropy_selection_1` (their
proofs read the affine export's `LevyTriplet` and `IsGauge`, and the second is stated for a family),
and `phaseEntropy_eq_zero_iff_slab` (stated in `IsSurfacePair`; its proof reads `SymLevyPair`).
-/

set_option autoImplicit false

namespace ScaleSpace

open MeasureTheory Set Filter ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ## Measurability of the integrand -/

open Classical in
/-- `r ↦ KL(π_r ‖ η)` is measurable for a measurable family of probability measures on `ℝ`. -/
theorem measurable_klDiv_kernel {π : ℝ → Measure ℝ} (hπm : Measurable π)
    (hπp : ∀ r : ℝ, IsProbabilityMeasure (π r)) (η : Measure ℝ) [IsFiniteMeasure η] :
    Measurable fun r => klDiv (π r) η := by
  let K : Kernel ℝ ℝ := ⟨π, hπm⟩
  haveI : IsMarkovKernel K := ⟨hπp⟩
  let E : Kernel ℝ ℝ := Kernel.const ℝ η
  have hset : MeasurableSet {r | K r ≪ E r} := Kernel.measurableSet_absolutelyContinuous K E
  have hint : Measurable fun r => ∫⁻ x, ENNReal.ofReal (klFun (K.rnDeriv E r x).toReal) ∂η := by
    have hf : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (klFun (K.rnDeriv E p.1 p.2).toReal) :=
      (measurable_klFun.comp (Kernel.measurable_rnDeriv K E).ennreal_toReal).ennreal_ofReal
    exact hf.lintegral_prod_right'
  have heq : (fun r => klDiv (π r) η) = fun r => if K r ≪ E r then
      ∫⁻ x, ENNReal.ofReal (klFun (K.rnDeriv E r x).toReal) ∂η else ∞ := by
    funext r
    haveI := hπp r
    rw [klDiv_eq_lintegral_klFun]
    by_cases h : π r ≪ η
    · have h' : K r ≪ E r := h
      rw [if_pos h, if_pos h']
      refine lintegral_congr_ae ?_
      have hae := Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := E) (a := r)
      filter_upwards [hae] with x hx
      rw [hx]
      rfl
    · have h' : ¬ K r ≪ E r := h
      rw [if_neg h, if_neg h']
  rw [heq]
  exact Measurable.ite hset hint measurable_const

/-! ## (2) -/

/-- `𝔈 ≤ 0`. -/
theorem phaseEntropy_nonpos (q : ℝ) (σ : Measure (ℝ × ℝ)) (π : ℝ → Measure ℝ) :
    phaseEntropy q σ π ≤ 0 :=
  EReal.neg_le_zero.2 (EReal.coe_ennreal_nonneg _)

/-- `𝔈 = 0` iff `π_r = η` for `ρ̃`-almost every `r`. -/
theorem phaseEntropy_eq_zero_iff {q : ℝ} (hq : 1 < q) {σ : Measure (ℝ × ℝ)}
    {π : ℝ → Measure ℝ} (hπ : IsPhaseDisintegration q σ π) :
    phaseEntropy q σ π = 0 ↔ ∀ᵐ r ∂(rMarginal q σ), π r = haarPhase q := by
  haveI := isProbabilityMeasure_haarPhase hq
  rw [phaseEntropy, EReal.neg_eq_zero_iff, EReal.coe_ennreal_eq_zero,
    lintegral_eq_zero_iff (measurable_klDiv_kernel hπ.measurable hπ.isProbability _)]
  constructor
  · intro h
    filter_upwards [h] with r hr
    haveI := hπ.isProbability r
    exact klDiv_eq_zero_iff.1 hr
  · intro h
    filter_upwards [h] with r hr
    rw [hr, Pi.zero_apply]
    exact klDiv_self _

/-- **`thm:phase-entropy-selection`(2)**, for every family (in particular every member):
`𝔈 ≤ 0`, with equality iff `π_r = η` for `ρ̃`-almost every `r`. The family `μ`, its hypothesis
`IsQFamily q μ`, the measure `ℬ` and the hypothesis `IsFamilyPair q μ Λ B` of the skeleton are not
used and were dropped on 2026-11-14, a strengthening: the statement holds for the cylinder measure
of every measure `Λ` and every disintegration of it. -/
theorem phase_entropy_selection_2 {q : ℝ} (hq : 1 < q) (Λ : Measure (ℝ × ℝ))
    (π : ℝ → Measure ℝ) (hπ : IsPhaseDisintegration q (cylMeasure q Λ) π) :
    phaseEntropy q (cylMeasure q Λ) π ≤ 0 ∧
      (phaseEntropy q (cylMeasure q Λ) π = 0 ↔
        ∀ᵐ r ∂(rMarginal q (cylMeasure q Λ)), π r = haarPhase q) :=
  ⟨phaseEntropy_nonpos q _ π, phaseEntropy_eq_zero_iff hq hπ⟩

/-! ## `𝔈 = 0` iff the cylinder measure is a product with `η` -/

instance sFinite_haarPhase (q : ℝ) : SFinite (haarPhase q) := by
  rw [haarPhase]
  infer_instance

/-- The `r`-marginal of `η ⊗ ρ` is `ρ`. -/
theorem rMarginal_haarPhase_prod {q : ℝ} (hq : 1 < q) (ρ : Measure ℝ) [SFinite ρ] :
    rMarginal q ((haarPhase q).prod ρ) = ρ := by
  haveI := isProbabilityMeasure_haarPhase hq
  have hη : (haarPhase q).restrict (Ico 1 q) = haarPhase q := by
    rw [haarPhase_eq_restrict, Measure.restrict_restrict measurableSet_Ico, inter_self]
  rw [rMarginal, ← Measure.restrict_univ (μ := ρ), ← Measure.prod_restrict, hη,
    Measure.restrict_univ, Measure.map_snd_prod, measure_univ, one_smul]

/-- The constant family `η` disintegrates `η ⊗ ρ`. -/
theorem isPhaseDisintegration_haarPhase_prod {q : ℝ} (hq : 1 < q) (ρ : Measure ℝ) [SFinite ρ] :
    IsPhaseDisintegration q ((haarPhase q).prod ρ) (fun _ => haarPhase q) where
  measurable := measurable_const
  isProbability := fun _ => isProbabilityMeasure_haarPhase hq
  carried := fun _ => haarPhase_compl_Ico q
  disintegrates := fun E hE => by
    rw [rMarginal_haarPhase_prod hq, Measure.prod_apply_symm hE]

/-- A disintegration with `π_r = η` almost everywhere makes `σ = η ⊗ ρ̃`. -/
theorem eq_prod_of_ae_haarPhase {q : ℝ} {σ : Measure (ℝ × ℝ)} {π : ℝ → Measure ℝ}
    (hπ : IsPhaseDisintegration q σ π) [SFinite (rMarginal q σ)]
    (h : ∀ᵐ r ∂(rMarginal q σ), π r = haarPhase q) :
    σ = (haarPhase q).prod (rMarginal q σ) := by
  ext E hE
  rw [hπ.disintegrates E hE, Measure.prod_apply_symm hE]
  exact lintegral_congr_ae (h.mono fun r hr => by simp only [hr])

/-- For a measure on the cylinder with (A.e3), `𝔈 = 0` iff `σ = η ⊗ ρ̃` for some `ρ̃`. -/
theorem phaseEntropy_eq_zero_iff_prod {q : ℝ} (hq : 1 < q) {σ : Measure (ℝ × ℝ)}
    (hσ : σ (cylinder q)ᶜ = 0) (hint : IsCylIntegrable σ) {π : ℝ → Measure ℝ}
    (hπ : IsPhaseDisintegration q σ π) :
    phaseEntropy q σ π = 0 ↔
      ∃ ρ : Measure ℝ, SFinite ρ ∧ ρ (Iic 0) = 0 ∧ σ = (haarPhase q).prod ρ := by
  haveI := sFinite_rMarginal hσ hint
  rw [phaseEntropy_eq_zero_iff hq hπ]
  constructor
  · intro h
    exact ⟨rMarginal q σ, inferInstance, rMarginal_Iic hσ, eq_prod_of_ae_haarPhase hπ h⟩
  · rintro ⟨ρ, hρs, -, hρ⟩
    have hd := isPhaseDisintegration_haarPhase_prod hq ρ
    rw [← hρ] at hd
    exact phaseDisintegration_ae_eq hσ hint hπ hd

/-- `ϖ_{λt} = T_λ ϖ_t` for all `λ, t > 0` iff `ϖ_t = T_t ϖ_1` for all `t > 0`. -/
theorem slab_cov_iff (Λ : Measure (ℝ × ℝ)) :
    (∀ lam t : ℝ, 0 < lam → 0 < t → slab Λ 0 (lam * t) = (slab Λ 0 t).map (fun v => lam * v)) ↔
      ∀ t : ℝ, 0 < t → slab Λ 0 t = (slab Λ 0 1).map (fun v => t * v) := by
  constructor
  · intro h t ht
    have e := h t 1 ht one_pos
    rwa [mul_one] at e
  · intro h lam t hlam ht
    rw [h _ (mul_pos hlam ht), h t ht, Measure.map_map (measurable_const_mul _)
      (measurable_const_mul _)]
    congr 1
    funext v
    simp only [Function.comp_apply]
    ring

end ScaleSpace
