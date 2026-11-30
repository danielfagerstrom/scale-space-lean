/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Measures that give every set the mass zero or full

Home: pyramids:lem:null-conull-point-mass

A measure on `ℝ` (`eq_smul_dirac_of_zero_one`) or on `ℝ × ℝ` (`eq_smul_dirac_prod_of_zero_one`) that
gives every Borel set either the mass `0` or its full mass is a multiple of a point mass; with the
complement form of each (`eq_smul_dirac_of_compl_null`, `eq_smul_dirac_prod_of_compl_null`,
`compl_null_of_eq_smul_dirac`) and equality of two measures null on `(-∞,0]` from their agreement
on the Borel subsets of every `(ε,∞)`, `ε > 0` (`measure_ext_of_Ioi`).

Moved by Q-0915, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`) at
`pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`; every file below is identical at
development main `630437f`): `Formalization/Pyramids/LineAppendix/QCinRays.lean` (the line),
`Formalization/Pyramids/LineAppendix/KnotCascades.lean` (the plane) and
`Formalization/Pyramids/LineAppendix/QCinRepr.lean` (`measure_ext_of_Ioi`). The rest of those files
stayed.
-/

set_option autoImplicit false

namespace ScaleSpace

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-! ## Measures carried by one point -/

/-- A measure null off `{τ}` is `κ{τ} δ_τ`. -/
theorem eq_smul_dirac_of_compl_null {κ : Measure ℝ} {τ : ℝ} (hτ : κ {τ}ᶜ = 0) :
    κ = κ {τ} • Measure.dirac τ := by
  ext A hA
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul,
    ← measure_inter_add_sdiff A (measurableSet_singleton τ)]
  have h2 : κ (A \ {τ}) = 0 := measure_mono_null (fun x hx => hx.2) hτ
  rw [h2, add_zero]
  by_cases hτA : τ ∈ A
  · rw [inter_eq_right.2 (singleton_subset_iff.2 hτA), indicator_of_mem hτA, Pi.one_apply,
      mul_one]
  · rw [inter_singleton_eq_empty.2 hτA, measure_empty, indicator_of_notMem hτA, mul_zero]

/-- **A measure on `ℝ` for which every Borel set is null or conull is a multiple of a point
mass**, at `τ = inf {x : κ(x,∞) = 0}`. -/
theorem eq_smul_dirac_of_zero_one {κ : Measure ℝ}
    (h : ∀ B : Set ℝ, MeasurableSet B → κ B = 0 ∨ κ Bᶜ = 0) :
    ∃ τ : ℝ, κ = κ {τ} • Measure.dirac τ := by
  have hzero : κ univ = 0 → ∃ τ : ℝ, κ = κ {τ} • Measure.dirac τ := by
    intro h0
    have : κ = 0 := Measure.measure_univ_eq_zero.1 h0
    exact ⟨0, by rw [this]; simp⟩
  set S : Set ℝ := {x | κ (Ioi x) = 0} with hS
  by_cases hne : S.Nonempty
  swap
  · apply hzero
    have hIic : ∀ x : ℝ, κ (Iic x) = 0 := fun x => by
      rcases h (Iic x) measurableSet_Iic with h1 | h1
      · exact h1
      · exact absurd ⟨x, by rw [compl_Iic] at h1; exact h1⟩ hne
    exact measure_mono_null (fun x _ => mem_iUnion.2 ⟨⌈x⌉₊, mem_Iic.2 (Nat.le_ceil x)⟩)
      (measure_iUnion_null fun n : ℕ => hIic n)
  by_cases hbdd : BddBelow S
  swap
  · apply hzero
    have hIoi : ∀ x : ℝ, κ (Ioi x) = 0 := fun x => by
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hbdd x
      exact measure_mono_null (Ioi_subset_Ioi hyx.le) hy
    refine measure_mono_null (fun x _ => mem_iUnion.2 ⟨⌈-x⌉₊, ?_⟩)
      (measure_iUnion_null fun n : ℕ => hIoi (-(n : ℝ) - 1))
    have := Nat.le_ceil (-x)
    rw [mem_Ioi]
    linarith
  set τ := sInf S with hτ
  have hIoi : κ (Ioi τ) = 0 := by
    have hn : ∀ n : ℕ, κ (Ioi (τ + 1 / ((n : ℝ) + 1))) = 0 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne
        (show sInf S < τ + 1 / ((n : ℝ) + 1) by rw [← hτ]; linarith)
      exact measure_mono_null (Ioi_subset_Ioi hsx.le) hs
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hn)
    have hx' : 0 < x - τ := sub_pos.2 hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
    exact mem_iUnion.2 ⟨n, mem_Ioi.2 (by linarith)⟩
  have hIio : κ (Iio τ) = 0 := by
    have hIic : ∀ x : ℝ, x < τ → κ (Iic x) = 0 := fun x hx => by
      have hxS : x ∉ S := notMem_of_lt_csInf hx hbdd
      rcases h (Iic x) measurableSet_Iic with h1 | h1
      · exact h1
      · exact absurd (by rw [compl_Iic] at h1; exact h1) hxS
    refine measure_mono_null (fun x hx => ?_)
      (measure_iUnion_null fun n : ℕ => hIic (τ - 1 / ((n : ℝ) + 1))
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    have hx' : 0 < τ - x := sub_pos.2 hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
    exact mem_iUnion.2 ⟨n, mem_Iic.2 (by linarith)⟩
  refine ⟨τ, eq_smul_dirac_of_compl_null (measure_mono_null (fun x hx => ?_)
    (measure_union_null hIio hIoi))⟩
  rcases lt_or_gt_of_ne (show x ≠ τ from hx) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

/-! ## Measures on `(0,∞)` -/

/-- Two measures null on `(-∞,0]` that agree on the measurable sets bounded away from `0` are
equal. -/
theorem measure_ext_of_Ioi {m m' : Measure ℝ} (h0 : m (Iic 0) = 0) (h0' : m' (Iic 0) = 0)
    (h : ∀ ε : ℝ, 0 < ε → ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi ε → m A = m' A) : m = m' := by
  ext A hA
  have hsplit : ∀ μ : Measure ℝ, μ (Iic 0) = 0 → μ A = μ (A ∩ Ioi 0) := by
    intro μ hμ
    rw [← measure_inter_add_sdiff A (measurableSet_Ioi (a := (0 : ℝ)))]
    have : μ (A \ Ioi 0) = 0 :=
      measure_mono_null (show A \ Ioi 0 ⊆ Iic 0 from fun x hx => mem_Iic.2 (not_lt.1 hx.2)) hμ
    rw [this, add_zero]
  rw [hsplit m h0, hsplit m' h0']
  have hU : A ∩ Ioi 0 = ⋃ n : ℕ, A ∩ Ioi (1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_iUnion]
    constructor
    · rintro ⟨hx, hx0⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
      exact ⟨n, hx, hn⟩
    · rintro ⟨n, hx, hn⟩
      exact ⟨hx, lt_trans (by positivity) hn⟩
  have hmono : Monotone fun n : ℕ => A ∩ Ioi (1 / ((n : ℝ) + 1)) := by
    intro n k hnk
    refine inter_subset_inter_right _ (Ioi_subset_Ioi ?_)
    have : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
  exact iSup_congr fun n => h _ (by positivity) _ (hA.inter measurableSet_Ioi) inter_subset_right

/-! ## Measures carried by one point of the plane -/

/-- A measure null off `{p}` is `σ{p} δ_p`. -/
theorem eq_smul_dirac_prod_of_compl_null {σ : Measure (ℝ × ℝ)} {p : ℝ × ℝ} (hp : σ {p}ᶜ = 0) :
    σ = σ {p} • Measure.dirac p := by
  ext A hA
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul,
    ← measure_inter_add_sdiff A (measurableSet_singleton p)]
  have h2 : σ (A \ {p}) = 0 := measure_mono_null (fun x hx => hx.2) hp
  rw [h2, add_zero]
  by_cases hpA : p ∈ A
  · rw [inter_eq_right.2 (singleton_subset_iff.2 hpA), indicator_of_mem hpA, Pi.one_apply,
      mul_one]
  · rw [inter_singleton_eq_empty.2 hpA, measure_empty, indicator_of_notMem hpA, mul_zero]

theorem compl_null_of_eq_smul_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {κ : Measure α} {τ : α} (h : κ = κ {τ} • Measure.dirac τ) : κ {τ}ᶜ = 0 := by
  rw [h, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton τ).compl,
    indicator_of_notMem (by simp), smul_zero]

/-- **A measure on `ℝ²` for which every Borel set is null or conull is a multiple of a point
mass**: its marginals are, by `eq_smul_dirac_of_zero_one`. -/
theorem eq_smul_dirac_prod_of_zero_one {σ : Measure (ℝ × ℝ)}
    (h : ∀ B : Set (ℝ × ℝ), MeasurableSet B → σ B = 0 ∨ σ Bᶜ = 0) :
    ∃ p : ℝ × ℝ, σ = σ {p} • Measure.dirac p := by
  have h1 : ∀ B : Set ℝ, MeasurableSet B → σ.map Prod.fst B = 0 ∨ σ.map Prod.fst Bᶜ = 0 := by
    intro B hB
    rw [Measure.map_apply measurable_fst hB, Measure.map_apply measurable_fst hB.compl]
    exact h _ (measurable_fst hB)
  have h2 : ∀ B : Set ℝ, MeasurableSet B → σ.map Prod.snd B = 0 ∨ σ.map Prod.snd Bᶜ = 0 := by
    intro B hB
    rw [Measure.map_apply measurable_snd hB, Measure.map_apply measurable_snd hB.compl]
    exact h _ (measurable_snd hB)
  obtain ⟨θ, hθ⟩ := eq_smul_dirac_of_zero_one h1
  obtain ⟨r, hr⟩ := eq_smul_dirac_of_zero_one h2
  have n1 := compl_null_of_eq_smul_dirac hθ
  have n2 := compl_null_of_eq_smul_dirac hr
  rw [Measure.map_apply measurable_fst (measurableSet_singleton θ).compl] at n1
  rw [Measure.map_apply measurable_snd (measurableSet_singleton r).compl] at n2
  refine ⟨(θ, r), eq_smul_dirac_prod_of_compl_null
    (measure_mono_null (fun x hx => ?_) (measure_union_null n1 n2))⟩
  by_contra hc
  simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, not_or, not_not] at hc
  exact hx (Prod.ext hc.1 hc.2)

end ScaleSpace
