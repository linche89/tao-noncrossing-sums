import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The numerical part of the peeling argument. The strengthened induction is the
one-step form of choosing a nonnegative weighted prefix. The lower bound on
remaining lengths advances to the length of the edge just removed.
-/

namespace Tao68

open Finset

/-- Summation by parts with an arbitrary terminal level `t`. Substituting
`t = ∑ i ∈ range j, s i` is equation (2) in the paper. -/
theorem abelPrefix (s h : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    (∑ i ∈ range j, s i * h i) + h j * (t - ∑ i ∈ range j, s i) =
      h 0 * t + ∑ i ∈ range j, (h (i+1) - h i) * (t - ∑ k ∈ range (i+1), s k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    rw [sum_range_succ]
    linarith only [ih]

/-- A concrete version of the nonempty-prefix choice, independent of the
abstract one-step induction used for the main Lean theorem. -/
theorem exists_weighted_prefix_margin (s h : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0)
    (h₀ : 0 ≤ h 0) (hmono : ∀ i < n, h i ≤ h (i+1))
    (ht : 0 ≤ ∑ i ∈ range n, s i) :
    ∃ j, 0 < j ∧ j ≤ n ∧ h 0 * (∑ i ∈ range n, s i) ≤ ∑ i ∈ range j, s i * h i := by
  let S (j : ℕ) : ℝ := ∑ i ∈ range j, s i
  have hne : (range (n+1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨j, hj, hmax⟩ := (range (n+1)).exists_max_image S hne
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have pick : ∃ j, 0 < j ∧ j ≤ n ∧ (∀ k ≤ n, S k ≤ S j) := by
    by_cases hj0 : j = 0
    · refine ⟨n, by omega, le_rfl, ?_⟩
      intro k hk
      have hk' := hmax k (mem_range.mpr (by omega))
      change 0 ≤ S n at ht
      have : S j = 0 := by simp [hj0, S]
      linarith only [hk', this, ht]
    · exact ⟨j, by omega, hjle, fun k hk => hmax k (mem_range.mpr (by omega))⟩
  obtain ⟨m, hm, hmn, hdom⟩ := pick
  refine ⟨m, hm, hmn, ?_⟩
  have hnonneg :
      0 ≤ ∑ i ∈ range m, (h (i+1) - h i) * (S m - S (i+1)) := by
    apply sum_nonneg
    intro i hi
    have him := mem_range.mp hi
    exact mul_nonneg (sub_nonneg.mpr (hmono i (by omega)))
      (sub_nonneg.mpr (hdom (i+1) (by omega)))
  have heq := abelPrefix s h (S m) m
  change (∑ i ∈ range m, s i * h i) + h m * (S m - S m) =
    h 0 * S m + ∑ i ∈ range m, (h (i+1) - h i) * (S m - S (i+1)) at heq
  simp only [sub_self, mul_zero, add_zero] at heq
  rw [heq]
  exact (mul_le_mul_of_nonneg_left (hdom n le_rfl) h₀).trans (le_add_of_nonneg_right hnonneg)

theorem exists_weighted_prefix (s h : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0)
    (h₀ : 0 ≤ h 0) (hmono : ∀ i < n, h i ≤ h (i+1))
    (ht : 0 ≤ ∑ i ∈ range n, s i) :
    ∃ j, 0 < j ∧ j ≤ n ∧ 0 ≤ ∑ i ∈ range j, s i * h i := by
  obtain ⟨j,hj,hjn,H⟩ := exists_weighted_prefix_margin s h n hn h₀ hmono ht
  exact ⟨j,hj,hjn,(mul_nonneg h₀ ht).trans H⟩

/-- A deletion system with two edge colors. The state type may already
incorporate the two noncrossing hypotheses, for example as a subtype. -/
structure PeelingSystem (X : Type*) where
  size : X → ℕ
  value : X → ℝ
  count : X → Bool → ℝ
  lowerBound : X → Bool → ℝ → Prop
  zero_lowerBound : ∀ x c, lowerBound x c 0
  available : ∀ x, ∃ c, 0 ≤ count x c
  base : ∀ x, size x = 0 → value x < 0 ∧ ∀ c, count x c = 0
  step : ∀ x, size x ≠ 0 → ∀ c d, lowerBound x c d →
    ∃ y h, size y < size x ∧ d ≤ h ∧ lowerBound y c h ∧
      value y = value x + h * (count x c - count y c)

private theorem PeelingSystem.bound_at_size {X : Type*} (P : PeelingSystem X)
    (n : ℕ) :
    ∀ x, P.size x = n →
      P.value x < 0 ∧
        ∀ c d, 0 ≤ d → P.lowerBound x c d → P.value x < -(d * P.count x c) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hbase : P.size x = 0
    · obtain ⟨hq, hc⟩ := P.base x hbase
      exact ⟨hq, fun c d _ _ => by simpa [hc c] using hq⟩
    · have active (c : Bool) (d : ℝ) (hcount : 0 ≤ P.count x c)
          (hd : 0 ≤ d) (hlo : P.lowerBound x c d) :
          P.value x < -(d * P.count x c) := by
        obtain ⟨y, w, hy, hdw, hly, hval⟩ := P.step x hbase c d hlo
        have hchild := (ih (P.size y) (by simpa [←hx] using hy) y rfl).2
          c w (hd.trans hdw) hly
        have hmon := mul_le_mul_of_nonneg_right hdw hcount
        rw [hval] at hchild
        linarith only [hchild, hmon]
      obtain ⟨c₀, hc₀⟩ := P.available x
      have hneg : P.value x < 0 := by
        simpa using active c₀ 0 hc₀ le_rfl (P.zero_lowerBound x c₀)
      refine ⟨hneg, ?_⟩
      intro c d hd hlo
      by_cases hc : 0 ≤ P.count x c
      · exact active c d hc hd hlo
      · exact hneg.trans_le (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hd (le_of_not_ge hc)))

/-- The qualitative and single-color quantitative bounds on every state. -/
theorem PeelingSystem.value_neg_and_bound {X : Type*} (P : PeelingSystem X) (x : X) :
    P.value x < 0 ∧
      ∀ c d, 0 ≤ d → P.lowerBound x c d → P.value x < -(d * P.count x c) :=
  P.bound_at_size _ x rfl

/-- If the color totals are opposites, a common lower bound on lengths
yields the margin in Corollary 5. -/
theorem PeelingSystem.value_lt_neg_abs {X : Type*} (P : PeelingSystem X) (x : X)
    (d : ℝ) (hd : 0 ≤ d) (hlo : ∀ c, P.lowerBound x c d)
    (hcount : P.count x false = - P.count x true) :
    P.value x < -(d * |P.count x true|) := by
  have H := (P.value_neg_and_bound x).2
  by_cases hc : 0 ≤ P.count x true
  · simpa [abs_of_nonneg hc] using H true d hd (hlo true)
  · simpa [abs_of_neg (lt_of_not_ge hc), hcount] using H false d hd (hlo false)

end Tao68
