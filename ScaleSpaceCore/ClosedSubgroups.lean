/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Fagerström
-/
import ScaleSpaceCore.CylinderDefs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The closed subgroups of `((0,∞), ×)`

Home: pyramids:lem:closed-subgroups

A closed subgroup of the multiplicative group `(0,∞)` is `{1}`, a discrete group `q^ℤ` with `q > 1`,
or all of `(0,∞)` (`isClosedPosSubgroup_cases`); `q^ℤ` is one (`qPowers_isClosedPosSubgroup`);
clause (1) of `lem:closed-subgroups` (`closed_subgroups_1`).

Moved by Q-0915, verbatim up to the namespace, from Paper VI (`spatial-hemigroup-pyramids`) at
`pyramids-v0.1` (`137e1c9393a11ac3052378e57546b4d6cd5e346e`; every file below is identical at
development main `630437f`): `isClosedPosSubgroup_cases` from
`Formalization/Pyramids/Pyramid/FamilyDilations.lean`, the other two from
`Formalization/Pyramids/Line/ClosedSubgroups.lean`. Clause (2), `closed_subgroups_2`, stayed there:
its statement quantifies over a `CascadeCore` used spatially, and its proof reads the affine
export's `IsIncreasingBijection` and `HasTriplet`.
-/

set_option autoImplicit false

namespace ScaleSpace

open MeasureTheory Set Filter
open scoped Topology ENNReal ComplexOrder RealInnerProductSpace

/-! ### Clause (2): the trichotomy -/

/-- **A closed subgroup of `(0,∞)` is `{1}`, some `q^ℤ` with `q > 1`, or `(0,∞)`**: its logarithms
form a closed subgroup of `ℝ`, dense or cyclic (`AddSubgroup.dense_or_cyclic`). -/
theorem isClosedPosSubgroup_cases {G : Set ℝ} (hG : IsClosedPosSubgroup G) :
    G = {1} ∨ (∃ q : ℝ, 1 < q ∧ G = qPowers q) ∨ G = Ioi 0 := by
  obtain ⟨hpos, h1, hmul, hinv, hcl⟩ := hG
  let K : AddSubgroup ℝ :=
    { carrier := {x | Real.exp x ∈ G}
      add_mem' := fun {a b} ha hb => by
        change Real.exp (a + b) ∈ G
        rw [Real.exp_add]
        exact hmul _ ha _ hb
      zero_mem' := by
        change Real.exp 0 ∈ G
        rw [Real.exp_zero]
        exact h1
      neg_mem' := fun {a} ha => by
        change Real.exp (-a) ∈ G
        rw [Real.exp_neg]
        exact hinv _ ha }
  have hmemK : ∀ x : ℝ, x ∈ K ↔ Real.exp x ∈ G := fun x => Iff.rfl
  have hlogK : ∀ g ∈ G, Real.log g ∈ K := fun g hg => by
    rw [hmemK, Real.exp_log (hpos hg)]
    exact hg
  have hKcl : IsClosed (K : Set ℝ) := by
    have hc : Continuous (fun x : ℝ => (⟨Real.exp x, Real.exp_pos x⟩ : Ioi (0 : ℝ))) :=
      Real.continuous_exp.subtype_mk _
    exact hcl.preimage hc
  rcases K.dense_or_cyclic with hd | ⟨a, ha⟩
  · right
    right
    have hK : (K : Set ℝ) = univ := by
      rw [← hKcl.closure_eq]
      exact hd.closure_eq
    refine Subset.antisymm hpos fun y hy => ?_
    have hy' : Real.log y ∈ K := by
      rw [← SetLike.mem_coe, hK]
      trivial
    rwa [hmemK, Real.exp_log hy] at hy'
  · rw [← AddSubgroup.zmultiples_eq_closure] at ha
    have hmz : ∀ x : ℝ, x ∈ K ↔ ∃ k : ℤ, (k : ℝ) * a = x := by
      intro x
      rw [ha, AddSubgroup.mem_zmultiples_iff]
      simp [zsmul_eq_mul]
    by_cases ha0 : a = 0
    · left
      refine Subset.antisymm (fun g hg => ?_) (singleton_subset_iff.2 h1)
      obtain ⟨k, hk⟩ := (hmz _).1 (hlogK g hg)
      rw [ha0, mul_zero] at hk
      change g = 1
      rw [← Real.exp_log (hpos hg), ← hk, Real.exp_zero]
    · right
      left
      have hexp : ∀ x : ℝ, ∀ k : ℤ, Real.exp (k * x) = Real.exp x ^ k := by
        intro x k
        rw [mul_comm, Real.exp_mul, Real.rpow_intCast]
      refine ⟨Real.exp |a|, Real.one_lt_exp_iff.2 (abs_pos.2 ha0),
        Subset.antisymm (fun g hg => ?_) ?_⟩
      · obtain ⟨k, hk⟩ := (hmz _).1 (hlogK g hg)
        have hg' : g = Real.exp (k * a) := by rw [hk, Real.exp_log (hpos hg)]
        rcases le_or_gt 0 a with ha1 | ha1
        · exact ⟨k, by rw [abs_of_nonneg ha1, hg', hexp]⟩
        · refine ⟨-k, ?_⟩
          change Real.exp |a| ^ (-k) = g
          rw [abs_of_neg ha1, hg', ← hexp]
          congr 1
          push_cast
          ring
      · rintro _ ⟨n, rfl⟩
        change Real.exp |a| ^ n ∈ G
        rw [← hexp, ← hmemK, hmz]
        rcases le_or_gt 0 a with ha1 | ha1
        · exact ⟨n, by rw [abs_of_nonneg ha1]⟩
        · exact ⟨-n, by rw [abs_of_neg ha1]; push_cast; ring⟩

variable {d : ℕ}

/-- **`q^ℤ` is a closed subgroup of `(0,∞)`** for `q > 1`. -/
theorem qPowers_isClosedPosSubgroup {q : ℝ} (hq : 1 < q) : IsClosedPosSubgroup (qPowers q) := by
  have hq0 : 0 < q := by linarith
  refine ⟨?_, ⟨0, zpow_zero q⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact zpow_pos hq0 n
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨m + n, zpow_add₀ hq0.ne' m n⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨-n, zpow_neg q n⟩
  · -- the preimage is the preimage of the multiples of `log q` under the logarithm
    have hcl : IsClosed ((AddSubgroup.zmultiples (Real.log q) : AddSubgroup ℝ) : Set ℝ) :=
      AddSubgroup.isClosed_of_discrete
    have hlog : Continuous fun x : Ioi (0 : ℝ) => Real.log (x : ℝ) :=
      Real.continuousOn_log.comp_continuous continuous_subtype_val fun x => (ne_of_gt x.2)
    have he : ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' qPowers q) =
        (fun x : Ioi (0 : ℝ) => Real.log (x : ℝ)) ⁻¹'
          ((AddSubgroup.zmultiples (Real.log q) : AddSubgroup ℝ) : Set ℝ) := by
      ext x
      simp only [mem_preimage, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, by rw [← hn, Real.log_zpow]⟩
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        change q ^ n = (x : ℝ)
        have hx : (0 : ℝ) < x := x.2
        rw [← Real.exp_log (zpow_pos hq0 n), ← Real.exp_log hx, Real.log_zpow, hn]
    rw [he]
    exact hcl.preimage hlog

/-- **`lem:closed-subgroups`, the classification.** The closed subgroups of `((0,∞), ×)` are
`{1}`, the `q^ℤ` with `q > 1`, and `(0,∞)`. -/
theorem closed_subgroups_1 (H : Set ℝ) :
    IsClosedPosSubgroup H ↔ H = {1} ∨ (∃ q : ℝ, 1 < q ∧ H = qPowers q) ∨ H = Ioi 0 := by
  refine ⟨isClosedPosSubgroup_cases, ?_⟩
  rintro (rfl | ⟨q, hq, rfl⟩ | rfl)
  · refine ⟨fun x hx => ?_, rfl, fun x hx y hy => ?_, fun x hx => ?_, ?_⟩
    · rw [mem_singleton_iff.1 hx]
      exact (one_pos : (0 : ℝ) < 1)
    · rw [mem_singleton_iff.1 hx, mem_singleton_iff.1 hy, one_mul]
      rfl
    · rw [mem_singleton_iff.1 hx, inv_one]
      rfl
    · exact isClosed_eq continuous_subtype_val continuous_const
  · exact qPowers_isClosedPosSubgroup hq
  · refine ⟨subset_rfl, mem_Ioi.2 one_pos,
      fun x hx y hy => mem_Ioi.2 (mul_pos (mem_Ioi.1 hx) (mem_Ioi.1 hy)),
      fun x hx => mem_Ioi.2 (inv_pos.2 (mem_Ioi.1 hx)), ?_⟩
    have he : ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Ioi 0) = univ :=
      eq_univ_of_forall fun x => x.2
    rw [he]
    exact isClosed_univ

end ScaleSpace
