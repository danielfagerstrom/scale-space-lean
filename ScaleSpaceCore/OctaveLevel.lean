/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import ScaleSpaceCore.CylinderDefs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Octave arithmetic and the ladder bracket

Home: none (standard analysis in Mathlib's types: the octave `q^{⌊log_q t⌋} ≤ t < q^{⌊log_q t⌋+1}`
and the bracket `∑ₘ (r/q^{m+1})² ∧ 1` with its two bounds, steps of Paper VI's proofs with no
blueprint node of their own)

`dgLevel_spec` and `octave_mem` locate `t > 0` in its octave, and `dgLevel_eq` reads the octave
index off `qⁿ ≤ t < q^{n+1}`; `ladderBracket q r` `= ∑_{m ≥ 0}
(r/q^{m+1})² ∧ 1` is summable (`ladderBracket_summable`), nonnegative, at most `log₊ r / log q +
q²/(q² - 1) · (1 ∧ r²)` (`ladderBracket_le`), and at least `log₊ r / log q - 1` for `r > 1`
(`posLog_le_ladderBracket`).

Moved by Q-0915, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`) at
`pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`; every file below is identical at
development main `630437f`): `dgLevel_spec` and `octave_mem` from
`Formalization/Pyramids/Pyramid/Synthesis.lean`, the bracket from
`Formalization/Pyramids/Pyramid/LadderNuStar.lean`. They moved because the proofs of `KnotOrbits`
read them; the rest of both files stayed. `dgLevel_eq`, from the same `Synthesis.lean`, was moved
by Q-0919, because the proof of `gauge_group_3` (`GaugeGroup`) reads it.
-/

set_option autoImplicit false

namespace ScaleSpace

open MeasureTheory Set Filter
open scoped Topology ENNReal ComplexOrder RealInnerProductSpace

variable {d : ℕ}

/-! ## Octave arithmetic -/

theorem dgLevel_eq {q : ℝ} (hq : 1 < q) {t : ℝ} {n : ℤ} (h1 : q ^ n ≤ t) (h2 : t < q ^ (n + 1)) :
    dgLevel q t = n := by
  have hq0 : 0 < q := by linarith
  have ht : 0 < t := lt_of_lt_of_le (zpow_pos hq0 n) h1
  unfold dgLevel
  rw [Int.floor_eq_iff]
  constructor
  · rw [Real.le_logb_iff_rpow_le hq ht, Real.rpow_intCast]
    exact h1
  · rw [Real.logb_lt_iff_lt_rpow hq ht]
    have : (q : ℝ) ^ ((n : ℝ) + 1) = q ^ (n + 1) := by
      rw [← Real.rpow_intCast]; push_cast; rfl
    rw [this]
    exact h2

theorem dgLevel_spec {q : ℝ} (hq : 1 < q) {t : ℝ} (ht : 0 < t) :
    q ^ dgLevel q t ≤ t ∧ t < q ^ (dgLevel q t + 1) := by
  unfold dgLevel
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hq ht]
    exact Int.floor_le _
  · have : (q : ℝ) ^ (⌊Real.logb q t⌋ + 1) = q ^ ((⌊Real.logb q t⌋ : ℝ) + 1) := by
      rw [← Real.rpow_intCast]; push_cast; rfl
    rw [this, ← Real.logb_lt_iff_lt_rpow hq ht]
    exact Int.lt_floor_add_one _

/-- `t = qⁿu` with `n = ⌊log_q t⌋` and `u = q^{-n}t ∈ [1, q)`. -/
theorem octave_mem {q : ℝ} (hq : 1 < q) {t : ℝ} (ht : 0 < t) :
    q ^ (-dgLevel q t) * t ∈ Ico 1 q := by
  have hq0 : 0 < q := by linarith
  obtain ⟨h1, h2⟩ := dgLevel_spec hq ht
  have hp : 0 < q ^ dgLevel q t := zpow_pos hq0 _
  rw [zpow_neg]
  constructor
  · rw [le_inv_mul_iff₀ hp, mul_one]; exact h1
  · rw [inv_mul_lt_iff₀ hp, ← zpow_add_one₀ hq0.ne']; exact h2

variable {d : ℕ}

/-! ## The bracket -/

/-- **The bracket** `b(r) := ∑_{m ≥ 0} (1 ∧ (r/q^{m+1})²)`. -/
noncomputable def ladderBracket (q r : ℝ) : ℝ := ∑' m : ℕ, min ((r / q ^ (m + 1)) ^ 2) 1

theorem ladderBracket_term_le (q r : ℝ) (m : ℕ) :
    min ((r / q ^ (m + 1)) ^ 2) 1 ≤ r ^ 2 * ((q ^ 2)⁻¹) ^ (m + 1) := by
  refine (min_le_left _ _).trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul, inv_pow, ← pow_mul, div_eq_mul_inv]
  ring_nf

theorem ladderBracket_summable {q : ℝ} (hq : 1 < q) (r : ℝ) :
    Summable fun m : ℕ => min ((r / q ^ (m + 1)) ^ 2) 1 := by
  have hq2 : (q ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)
  have hg : Summable fun m : ℕ => r ^ 2 * ((q ^ 2)⁻¹) ^ (m + 1) :=
    ((summable_geometric_of_lt_one (by positivity) hq2).comp_injective
      (add_left_injective 1)).mul_left _
  exact Summable.of_nonneg_of_le (fun m => le_min (sq_nonneg _) zero_le_one)
    (ladderBracket_term_le q r) hg

theorem ladderBracket_nonneg (q r : ℝ) : 0 ≤ ladderBracket q r :=
  tsum_nonneg fun _ => le_min (sq_nonneg _) zero_le_one

/-- **The upper bound** `b(r) ≤ log₊ r / log q + q²/(q² - 1) · (1 ∧ r²)`, `r ≥ 0`. -/
theorem ladderBracket_le {q : ℝ} (hq : 1 < q) {r : ℝ} (hr : 0 ≤ r) :
    ladderBracket q r ≤ Real.posLog r / Real.log q + q ^ 2 / (q ^ 2 - 1) * min (r ^ 2) 1 := by
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq
  set N := ⌊Real.logb q r⌋₊ with hN
  set f : ℕ → ℝ := fun m => min ((r / q ^ (m + 1)) ^ 2) 1 with hf
  have hs := ladderBracket_summable hq r
  rw [ladderBracket, ← hs.sum_add_tsum_nat_add N]
  refine add_le_add ?_ ?_
  · -- the first `N` terms are at most `1`
    refine (Finset.sum_le_sum fun m _ => min_le_right _ (1 : ℝ)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact div_nonneg Real.posLog_nonneg hlq.le
    · have hlog : 0 ≤ Real.logb q r := by
        by_contra hneg
        rw [hN, Nat.floor_eq_zero.2 (lt_of_lt_of_le (not_le.1 hneg) zero_le_one)] at hpos
        exact lt_irrefl 0 hpos
      refine (Nat.floor_le hlog).trans ?_
      rw [Real.logb]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hlq.le
  · -- the rest is dominated by a geometric series
    have hq2 : (q ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)
    have hkey : (r / q ^ (N + 1)) ^ 2 ≤ min (r ^ 2) 1 := by
      have hqN : 1 ≤ q ^ (N + 1) := one_le_pow₀ hq.le
      refine le_min ?_ ?_
      · rw [div_pow]
        exact div_le_self (sq_nonneg r) (one_le_pow₀ hqN)
      · rcases hr.eq_or_lt with h0 | hrpos
        · rw [← h0]; simp
        · have hlt : r < q ^ (N + 1) := by
            have h1 : Real.logb q r < (N : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 := Real.rpow_lt_rpow_of_exponent_lt hq h1
            rw [Real.rpow_logb hq0 hq.ne' hrpos] at h2
            exact_mod_cast h2
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hr hlt.le 2
    have hterm : ∀ k : ℕ, f (k + N) ≤ min (r ^ 2) 1 * ((q ^ 2)⁻¹) ^ k := by
      intro k
      refine (min_le_left _ _).trans ?_
      have e : (r / q ^ (k + N + 1)) ^ 2 = (r / q ^ (N + 1)) ^ 2 * ((q ^ 2)⁻¹) ^ k := by
        rw [show k + N + 1 = (N + 1) + k by ring, pow_add, inv_pow, ← pow_mul]
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hkey (by positivity)
    have hg : Summable fun k : ℕ => min (r ^ 2) 1 * ((q ^ 2)⁻¹) ^ k :=
      (summable_geometric_of_lt_one (by positivity) hq2).mul_left _
    refine (hs.comp_injective (add_left_injective N)).tsum_le_tsum hterm hg |>.trans
      (le_of_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq2]
    have hq21 : (0 : ℝ) < q ^ 2 - 1 := by nlinarith
    field_simp

/-- **The lower bound** `log₊ r ≤ log q · (b(r) + 1)` for `r > 1`. -/
theorem posLog_le_ladderBracket {q : ℝ} (hq : 1 < q) {r : ℝ} (hr : 1 < r) :
    Real.posLog r ≤ Real.log q * (ladderBracket q r + 1) := by
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hr0 : 0 < r := by linarith
  set N := ⌊Real.logb q r⌋₊ with hN
  have hlog : 0 ≤ Real.logb q r := (Real.logb_pos hq hr).le
  have hs := ladderBracket_summable hq r
  -- the first `N` terms are `1`
  have hfirst : ∑ m ∈ Finset.range N, min ((r / q ^ (m + 1)) ^ 2) 1 = N := by
    have h1 : ∀ m ∈ Finset.range N, min ((r / q ^ (m + 1)) ^ 2) 1 = 1 := by
      intro m hm
      have hmN : m + 1 ≤ N := Finset.mem_range.1 hm
      have hqm : q ^ (m + 1) ≤ r := by
        have h2 : (q : ℝ) ^ ((N : ℕ) : ℝ) ≤ q ^ Real.logb q r :=
          Real.rpow_le_rpow_of_exponent_le hq.le (Nat.floor_le hlog)
        rw [Real.rpow_natCast, Real.rpow_logb hq0 hq.ne' hr0] at h2
        exact (pow_le_pow_right₀ hq.le hmN).trans h2
      refine min_eq_right ?_
      rw [div_pow, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) hqm 2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hNle : (N : ℝ) ≤ ladderBracket q r := by
    rw [← hfirst, ladderBracket]
    exact hs.sum_le_tsum _ fun m _ => le_min (sq_nonneg _) zero_le_one
  have hlt : Real.logb q r < N + 1 := Nat.lt_floor_add_one _
  rw [Real.posLog, max_eq_right (Real.log_nonneg hr.le)]
  have e : Real.log r = Real.log q * Real.logb q r := by
    rw [Real.logb]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hlq.le

end ScaleSpace
