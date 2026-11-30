/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import ScaleSpaceCore.OctaveLevel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The gauge group `𝒢_q`: its circle lifts and its restriction to one octave

Home: pyramids:lem:gauge-group

`g ∈ 𝒢_q` (`IsInGaugeGroup`) is an increasing homeomorphism of `(0,∞)` with `g(qt) = qg(t)`;
`g̃(u) := log g(e^u)` (`logConj`) and the lifts of circle homeomorphisms (`IsCircleLift`).
`lem:gauge-group`(2): `g ↦ g̃` is an isomorphism of `𝒢_q` onto the increasing homeomorphisms `G` of
`ℝ` with `G(u + log q) = G(u) + log q` (`gauge_group_2`). `lem:gauge-group`(3): restriction to
`[1,q]` is a bijection of `𝒢_q` onto the continuous, strictly increasing `φ : [1,q] → (0,∞)` with
`φ(q) = qφ(1)` (`gauge_group_3`), through `g(qⁿu) = qⁿg(u)` for `n ∈ ℤ` (`IsInGaugeGroup.zpow`) and
continuity and strict monotonicity read off the closed octaves (`continuousOn_Ioi_of_octaves`,
`strictMonoOn_Ioi_of_octaves`).

Moved by Q-0919, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`) at
`pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`): `IsInGaugeGroup` from
`Formalization/Pyramids/Defs/Pyramid.lean`, `logConj` and `IsCircleLift` from
`Formalization/Pyramids/Defs/LineAppendix.lean`, the rest from
`Formalization/Pyramids/LineAppendix/GaugeGroup.lean`. That file's gauges (`isGauge_pos`,
`isGauge_eq_zero`, `isGauge_inverse`) and `gauge_group_1`, `gauge_group_4` stayed there: their
statements read the affine export's `IsGauge`, and (1) and (4) Paper VI's `IsCovariantAt`.

Second demand: Paper II (`causal-classification`) cites `lem:gauge-group` from its blueprint
chapters 3–5; its `records/TRANSFER-CHECK-paper-VI-line.md`, entry 1, reads (2)–(4) as
reusable as is. Only (2) and (3) moved: (4) reads the affine export's `IsGauge`.
-/

set_option autoImplicit false

namespace ScaleSpace

open MeasureTheory Set Filter
open scoped Topology

/-! ## The gauge group `𝒢_q` -/

/-- **`g ∈ 𝒢_q`**: an increasing homeomorphism of `(0,∞)` with `g(qt) = q g(t)` for `t > 0`, read
on `(0,∞)`. -/
structure IsInGaugeGroup (q : ℝ) (g : ℝ → ℝ) : Prop where
  strictMonoOn : StrictMonoOn g (Ioi 0)
  mapsTo : MapsTo g (Ioi 0) (Ioi 0)
  surjOn : SurjOn g (Ioi 0) (Ioi 0)
  continuousOn : ContinuousOn g (Ioi 0)
  equivariant : ∀ t : ℝ, 0 < t → g (q * t) = q * g t

/-- **`g̃(u) := log g(e^u)`**, the map of `lem:gauge-group`(2). -/
noncomputable def logConj (g : ℝ → ℝ) (u : ℝ) : ℝ := Real.log (g (Real.exp u))

/-- **An increasing homeomorphism `G` of `ℝ` with `G(u + ℓ) = G(u) + ℓ`**, a lift of an
orientation-preserving homeomorphism of the circle `ℝ/ℓℤ`. -/
def IsCircleLift (ℓ : ℝ) (G : ℝ → ℝ) : Prop :=
  StrictMono G ∧ Continuous G ∧ Function.Surjective G ∧ ∀ u : ℝ, G (u + ℓ) = G u + ℓ

/-! ## Elements of `𝒢_q` -/

theorem IsInGaugeGroup.zpow {q : ℝ} (hq : 1 < q) {g : ℝ → ℝ} (hg : IsInGaugeGroup q g) :
    ∀ (n : ℤ) (u : ℝ), 0 < u → g (q ^ n * u) = q ^ n * g u := by
  have hq0 : 0 < q := by linarith
  have hnat : ∀ (k : ℕ) (u : ℝ), 0 < u → g (q ^ k * u) = q ^ k * g u := by
    intro k
    induction k with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      rw [pow_succ', mul_assoc, hg.equivariant _ (by positivity), ih u hu, mul_assoc]
  intro n u hu
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have := hnat k u hu
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using this
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hn.le
    subst hk
    have hqk : (0 : ℝ) < q ^ k := pow_pos hq0 k
    have h1 := hnat k (q ^ (-(k : ℤ)) * u) (by positivity)
    rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ hqk.ne', one_mul] at h1
    rw [zpow_neg, zpow_natCast, h1, ← mul_assoc, inv_mul_cancel₀ hqk.ne', one_mul]

/-! ## Functions built octave by octave -/

/-- **Continuity from the closed octaves**: a function continuous on every `[qⁿ, q^{n+1}]` is
continuous on `(0,∞)`. -/
theorem continuousOn_Ioi_of_octaves {q : ℝ} (hq : 1 < q) {f : ℝ → ℝ}
    (h : ∀ n : ℤ, ContinuousOn f (Icc (q ^ n) (q ^ (n + 1)))) : ContinuousOn f (Ioi 0) := by
  intro t ht
  obtain ⟨h1, h2⟩ := dgLevel_spec hq ht
  set n := dgLevel q t
  have hU : ContinuousOn f (Icc (q ^ (n - 1)) (q ^ (n + 1))) := by
    have e : Icc (q ^ (n - 1)) (q ^ (n + 1)) =
        Icc (q ^ (n - 1)) (q ^ (n - 1 + 1)) ∪ Icc (q ^ n) (q ^ (n + 1)) := by
      rw [sub_add_cancel, Icc_union_Icc_eq_Icc]
      · exact zpow_le_zpow_right₀ hq.le (by omega)
      · exact zpow_le_zpow_right₀ hq.le (by omega)
    rw [e]
    exact (h (n - 1)).union_of_isClosed (h n) isClosed_Icc isClosed_Icc
  have hlt : q ^ (n - 1) < t := lt_of_lt_of_le (zpow_lt_zpow_right₀ hq (by omega)) h1
  exact (hU.continuousAt (Icc_mem_nhds hlt h2)).continuousWithinAt

/-- **Strict monotonicity from the closed octaves**: a function strictly increasing on every
`[qⁿ, q^{n+1}]` is strictly increasing on `(0,∞)`. -/
theorem strictMonoOn_Ioi_of_octaves {q : ℝ} (hq : 1 < q) {f : ℝ → ℝ}
    (h : ∀ n : ℤ, StrictMonoOn f (Icc (q ^ n) (q ^ (n + 1)))) : StrictMonoOn f (Ioi 0) := by
  have hq0 : 0 < q := by linarith
  have knot : ∀ (n : ℤ), f (q ^ n) < f (q ^ (n + 1)) := fun n =>
    h n ⟨le_rfl, zpow_le_zpow_right₀ hq.le (by omega)⟩
      ⟨zpow_le_zpow_right₀ hq.le (by omega), le_rfl⟩ (zpow_lt_zpow_right₀ hq (by omega))
  have knots : ∀ (k : ℕ) (n : ℤ), f (q ^ n) ≤ f (q ^ (n + k)) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have e : n + ((k + 1 : ℕ) : ℤ) = n + k + 1 := by push_cast; ring
      rw [e]
      exact (ih n).trans (knot _).le
  intro s hs t ht hst
  obtain ⟨hs1, hs2⟩ := dgLevel_spec hq hs
  obtain ⟨ht1, ht2⟩ := dgLevel_spec hq ht
  set n := dgLevel q s
  set m := dgLevel q t
  have hnm : n ≤ m := by
    have : q ^ n < q ^ (m + 1) := lt_of_le_of_lt hs1 (hst.trans ht2)
    have := (zpow_lt_zpow_iff_right₀ hq).1 this
    omega
  rcases hnm.eq_or_lt with e | e
  · rw [← e] at ht1 ht2
    exact h n ⟨hs1, hs2.le⟩ ⟨ht1, ht2.le⟩ hst
  · -- `s < q^{n+1} ≤ q^m ≤ t`
    have h1 : f s < f (q ^ (n + 1)) :=
      h n ⟨hs1, hs2.le⟩ ⟨zpow_le_zpow_right₀ hq.le (by omega), le_rfl⟩ hs2
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (show n + 1 ≤ m by omega))
    have h2 : f (q ^ (n + 1)) ≤ f (q ^ m) := by
      have := knots k (n + 1)
      rwa [show n + 1 + (k : ℤ) = m by omega] at this
    have h3 : f (q ^ m) ≤ f t := by
      rcases ht1.eq_or_lt with e' | e'
      · rw [e']
      · exact (h m ⟨le_rfl, zpow_le_zpow_right₀ hq.le (by omega)⟩ ⟨ht1, ht2.le⟩ e').le
    exact lt_of_lt_of_le h1 (h2.trans h3)

/-! ## `lem:gauge-group` -/

/-- **`lem:gauge-group`(2).** `g ↦ g̃`, `g̃(u) = log g(e^u)`, is an isomorphism of `𝒢_q` onto the
increasing homeomorphisms `g̃` of `ℝ` with `g̃(u + ℓ) = g̃(u) + ℓ`: it lands there, is onto, is
injective (elements of `𝒢_q` being read on `(0,∞)`), and turns composition into composition. -/
theorem gauge_group_2 {q : ℝ} (hq : 1 < q) :
    (∀ g : ℝ → ℝ, IsInGaugeGroup q g → IsCircleLift (Real.log q) (logConj g)) ∧
      (∀ G : ℝ → ℝ, IsCircleLift (Real.log q) G → ∃ g : ℝ → ℝ, IsInGaugeGroup q g ∧ logConj g = G) ∧
      (∀ g g' : ℝ → ℝ, IsInGaugeGroup q g → IsInGaugeGroup q g' → logConj g = logConj g' →
        EqOn g g' (Ioi 0)) ∧
      ∀ g g' : ℝ → ℝ, IsInGaugeGroup q g → IsInGaugeGroup q g' →
        IsInGaugeGroup q (g ∘ g') ∧ logConj (g ∘ g') = logConj g ∘ logConj g' := by
  have hq0 : 0 < q := by linarith
  refine ⟨fun g hg => ?_, fun G hG => ?_, fun g g' hg hg' he t ht => ?_, fun g g' hg hg' => ?_⟩
  · -- the map lands among the lifts
    have hpos : ∀ u : ℝ, 0 < g (Real.exp u) := fun u => hg.mapsTo (Real.exp_pos u)
    refine ⟨fun a b hab => ?_, ?_, fun v => ?_, fun u => ?_⟩
    · exact Real.log_lt_log (hpos a)
        (hg.strictMonoOn (Real.exp_pos a) (Real.exp_pos b) (Real.exp_lt_exp.2 hab))
    · have hc : Continuous fun u => g (Real.exp u) :=
        hg.continuousOn.comp_continuous Real.continuous_exp fun u => Real.exp_pos u
      exact hc.log fun u => (hpos u).ne'
    · obtain ⟨s, hs, hsv⟩ := hg.surjOn (Real.exp_pos v)
      refine ⟨Real.log s, ?_⟩
      simp only [logConj]
      rw [Real.exp_log hs, hsv, Real.log_exp]
    · simp only [logConj]
      rw [Real.exp_add, Real.exp_log hq0, mul_comm, hg.equivariant _ (Real.exp_pos u),
        Real.log_mul hq0.ne' (hpos u).ne']
      ring
  · -- the inverse map
    obtain ⟨hmono, hcont, hsurj, hper⟩ := hG
    refine ⟨fun t => Real.exp (G (Real.log t)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      exact Real.exp_lt_exp.2 (hmono (Real.log_lt_log ha hab))
    · intro t _
      exact Real.exp_pos _
    · intro y hy
      obtain ⟨u, hu⟩ := hsurj (Real.log y)
      refine ⟨Real.exp u, Real.exp_pos u, ?_⟩
      simp only [Real.log_exp, hu, Real.exp_log hy]
    · exact (Real.continuous_exp.comp_continuousOn (hcont.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => ne_of_gt ht)))
    · intro t ht
      rw [Real.log_mul hq0.ne' ht.ne', add_comm, hper, Real.exp_add, Real.exp_log hq0, mul_comm]
    · funext u
      simp only [logConj, Real.log_exp]
  · -- injectivity
    have h1 := congrFun he (Real.log t)
    simp only [logConj, Real.exp_log ht] at h1
    exact Real.log_injOn_pos (hg.mapsTo ht) (hg'.mapsTo ht) h1
  · -- composition
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      exact hg.strictMonoOn (hg'.mapsTo ha) (hg'.mapsTo hb) (hg'.strictMonoOn ha hb hab)
    · intro t ht
      exact hg.mapsTo (hg'.mapsTo ht)
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := hg.surjOn hy
      obtain ⟨v, hv, rfl⟩ := hg'.surjOn hu
      exact ⟨v, hv, rfl⟩
    · exact hg.continuousOn.comp hg'.continuousOn fun t ht => hg'.mapsTo ht
    · intro t ht
      simp only [Function.comp_apply]
      rw [hg'.equivariant t ht, hg.equivariant _ (hg'.mapsTo ht)]
    · funext u
      simp only [logConj, Function.comp_apply]
      rw [Real.exp_log (hg'.mapsTo (Real.exp_pos u))]

/-- **`lem:gauge-group`(3).** Restriction to `[1,q]` is a bijection of `𝒢_q` onto the continuous,
strictly increasing `φ : [1,q] → (0,∞)` with `φ(q) = qφ(1)`. -/
theorem gauge_group_3 {q : ℝ} (hq : 1 < q) :
    (∀ g : ℝ → ℝ, IsInGaugeGroup q g →
        ContinuousOn g (Icc 1 q) ∧ StrictMonoOn g (Icc 1 q) ∧ MapsTo g (Icc 1 q) (Ioi 0) ∧
          g q = q * g 1) ∧
      (∀ g g' : ℝ → ℝ, IsInGaugeGroup q g → IsInGaugeGroup q g' → EqOn g g' (Icc 1 q) →
        EqOn g g' (Ioi 0)) ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 1 q) → StrictMonoOn φ (Icc 1 q) →
        MapsTo φ (Icc 1 q) (Ioi 0) → φ q = q * φ 1 →
          ∃ g : ℝ → ℝ, IsInGaugeGroup q g ∧ EqOn g φ (Icc 1 q) := by
  have hq0 : 0 < q := by linarith
  have hsub : Icc 1 q ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le one_pos hu.1
  refine ⟨fun g hg => ⟨hg.continuousOn.mono hsub, hg.strictMonoOn.mono hsub,
    fun u hu => hg.mapsTo (hsub hu), by simpa using hg.equivariant 1 one_pos⟩,
    fun g g' hg hg' he t ht => ?_, fun φ hφc hφm hφp hφq => ?_⟩
  · -- the restriction determines the element
    obtain ⟨h1, h2⟩ := dgLevel_spec hq ht
    have hu := octave_mem hq ht
    have hqn : 0 < q ^ dgLevel q t := zpow_pos hq0 _
    have et : t = q ^ dgLevel q t * (q ^ (-dgLevel q t) * t) := by
      rw [zpow_neg, mul_inv_cancel_left₀ hqn.ne']
    have hu0 : 0 < q ^ (-dgLevel q t) * t := lt_of_lt_of_le one_pos hu.1
    rw [et, hg.zpow hq _ _ hu0, hg'.zpow hq _ _ hu0, he ⟨hu.1, hu.2.le⟩]
  · -- the extension of `φ`
    set g : ℝ → ℝ := fun t => q ^ dgLevel q t * φ (q ^ (-dgLevel q t) * t) with hgdef
    -- `g(qⁿu) = qⁿφ(u)` on the closed octave
    have hoct : ∀ (n : ℤ) (u : ℝ), u ∈ Icc 1 q → g (q ^ n * u) = q ^ n * φ u := by
      intro n u hu
      have hqn : 0 < q ^ n := zpow_pos hq0 n
      rcases hu.2.lt_or_eq with hlt | heq
      · have hlev : dgLevel q (q ^ n * u) = n := by
          refine dgLevel_eq hq (le_mul_of_one_le_right hqn.le hu.1) ?_
          rw [zpow_add_one₀ hq0.ne']; exact mul_lt_mul_of_pos_left hlt hqn
        simp only [hgdef, hlev]
        rw [zpow_neg, inv_mul_cancel_left₀ hqn.ne']
      · rw [heq]
        have hlev : dgLevel q (q ^ n * q) = n + 1 := by
          refine dgLevel_eq hq (by rw [zpow_add_one₀ hq0.ne']) ?_
          rw [zpow_add_one₀ hq0.ne', zpow_add_one₀ hq0.ne']
          exact lt_mul_of_one_lt_right (mul_pos hqn hq0) hq
        have hτ : q ^ (-(n + 1)) * (q ^ n * q) = 1 := by
          rw [← zpow_add_one₀ hq0.ne', ← zpow_add₀ hq0.ne']; simp
        simp only [hgdef, hlev, hτ]
        rw [hφq, zpow_add_one₀ hq0.ne']
        ring
    -- on the closed octave `[qⁿ, q^{n+1}]`, `g = qⁿφ(q^{-n} ·)`
    have hmaps : ∀ n : ℤ, MapsTo (fun t => q ^ (-n) * t) (Icc (q ^ n) (q ^ (n + 1))) (Icc 1 q) := by
      intro n t ht
      have hqn : 0 < q ^ n := zpow_pos hq0 n
      refine ⟨?_, ?_⟩
      · rw [zpow_neg, le_inv_mul_iff₀ hqn, mul_one]; exact ht.1
      · rw [zpow_neg, inv_mul_le_iff₀ hqn, ← zpow_add_one₀ hq0.ne']; exact ht.2
    have hon : ∀ n : ℤ, EqOn g (fun t => q ^ n * φ (q ^ (-n) * t)) (Icc (q ^ n) (q ^ (n + 1))) := by
      intro n t ht
      have hqn : 0 < q ^ n := zpow_pos hq0 n
      have et : t = q ^ n * (q ^ (-n) * t) := by rw [zpow_neg, mul_inv_cancel_left₀ hqn.ne']
      change g t = _
      conv_lhs => rw [et]
      exact hoct n _ (hmaps n ht)
    have hgc : ContinuousOn g (Ioi 0) := continuousOn_Ioi_of_octaves hq fun n =>
      ((continuousOn_const.mul (hφc.comp (continuous_const.mul continuous_id).continuousOn
        (hmaps n)))).congr (hon n)
    have hgm : StrictMonoOn g (Ioi 0) := strictMonoOn_Ioi_of_octaves hq fun n => by
      intro a ha b hb hab
      rw [hon n ha, hon n hb]
      exact mul_lt_mul_of_pos_left (hφm (hmaps n ha) (hmaps n hb)
        (mul_lt_mul_of_pos_left hab (zpow_pos hq0 _))) (zpow_pos hq0 n)
    have hφ1 : 0 < φ 1 := hφp ⟨le_rfl, hq.le⟩
    refine ⟨g, ⟨hgm, fun t ht => ?_, fun y hy => ?_, hgc, fun t ht => ?_⟩, fun u hu => ?_⟩
    · -- positive
      have hu := octave_mem hq ht
      exact mul_pos (zpow_pos hq0 _) (hφp ⟨hu.1, hu.2.le⟩)
    · -- onto: the intermediate value theorem on `[1, q]`
      have hyc : 0 < y / φ 1 := div_pos hy hφ1
      set m := dgLevel q (y / φ 1)
      have hw := octave_mem hq hyc
      set w := q ^ (-m) * (y / φ 1)
      have hw' : φ 1 * w ∈ Icc (φ 1) (φ q) := by
        rw [hφq]
        exact ⟨le_mul_of_one_le_right hφ1.le hw.1, by
          rw [mul_comm q]; exact (mul_lt_mul_of_pos_left hw.2 hφ1).le⟩
      obtain ⟨u, hu, hφu⟩ := intermediate_value_Icc hq.le hφc hw'
      refine ⟨q ^ m * u, mul_pos (zpow_pos hq0 m) (lt_of_lt_of_le one_pos hu.1), ?_⟩
      rw [hoct m u hu, hφu]
      simp only [w]
      rw [zpow_neg]
      field_simp
    · -- equivariant
      have hu := octave_mem hq ht
      have hqn : 0 < q ^ dgLevel q t := zpow_pos hq0 _
      have et : t = q ^ dgLevel q t * (q ^ (-dgLevel q t) * t) := by
        rw [zpow_neg, mul_inv_cancel_left₀ hqn.ne']
      have eqt : q * t = q ^ (dgLevel q t + 1) * (q ^ (-dgLevel q t) * t) := by
        conv_lhs => rw [et]
        rw [zpow_add_one₀ hq0.ne']; ring
      rw [eqt, hoct _ _ ⟨hu.1, hu.2.le⟩]
      conv_rhs => rw [et, hoct _ _ ⟨hu.1, hu.2.le⟩]
      rw [zpow_add_one₀ hq0.ne']; ring
    · -- agrees with `φ` on `[1, q]`
      have := hoct 0 u hu
      simpa using this

end ScaleSpace
