import Tao68.Batch

/-!
The paper's batch induction. For an available color, carry out one legal
step at a time until no finite edge remains. The successive states give a
genuine trace. A nonempty prefix selected by summation by parts ends at a
smaller state with value at least that of the start.
-/

namespace Tao68
namespace PeelingSystem

open Finset

variable {X : Type*}

/-- Entries beyond the terminal index have no mathematical significance.
The last weight repeats the last lower bound, which also makes the terminal
case of the Abel formula uniform. -/
structure ColorTrace (P : PeelingSystem X) (x : X) (c : Bool) (d : ℝ) where
  steps : ℕ
  state : ℕ → X
  weight : ℕ → ℝ
  first : state 0 = x
  terminal : P.size (state steps) = 0
  lower : d ≤ weight 0
  monotone : ∀ i < steps, weight i ≤ weight (i+1)
  decreases : ∀ i < steps, P.size (state (i+1)) < P.size (state i)
  legalLower : ∀ i < steps, P.lowerBound (state (i+1)) c (weight i)
  increment : ∀ i < steps, P.value (state (i+1)) =
    P.value (state i) + weight i * (P.count (state i) c - P.count (state (i+1)) c)

private def pushFirst {Y : Type*} (first : Y) (tail : ℕ → Y) : ℕ → Y
  | 0 => first
  | n+1 => tail n

/-- Construct the trace using the one-edge existence theorem for the same
color at each step. Termination is justified by a strict decrease of size. -/
theorem colorTrace_exists (P : PeelingSystem X) (x : X) (c : Bool)
    (d : ℝ) (hd : P.lowerBound x c d) : Nonempty (ColorTrace P x c d) := by
  generalize hx : P.size x = n
  induction n using Nat.strong_induction_on generalizing x d with
  | h n ih =>
    by_cases hx0 : P.size x = 0
    · exact ⟨{
        steps := 0, state := fun _ => x, weight := fun _ => d
        first := rfl, terminal := hx0, lower := le_rfl
        monotone := by intros; omega
        decreases := by intros; omega
        legalLower := by intros; omega
        increment := by intros; omega }⟩
    · obtain ⟨y, w, hy, hw, hly, hv⟩ := P.step x hx0 c d hd
      obtain ⟨t⟩ := ih (P.size y) (hy.trans_eq hx) y w hly rfl
      refine ⟨{
        steps := t.steps+1, state := pushFirst x t.state, weight := pushFirst w t.weight
        first := rfl, terminal := t.terminal, lower := hw
        monotone := ?_, decreases := ?_, legalLower := ?_, increment := ?_ }⟩
      · intro i hi
        cases i with
        | zero => exact t.lower
        | succ i => exact t.monotone i (by omega)
      · intro i hi
        cases i with
        | zero => simpa only [pushFirst, t.first] using hy
        | succ i => exact t.decreases i (by omega)
      · intro i hi
        cases i with
        | zero => simpa only [pushFirst, t.first] using hly
        | succ i => exact t.legalLower i (by omega)
      · intro i hi
        cases i with
        | zero => simpa only [pushFirst, t.first] using hv
        | succ i => exact t.increment i (by omega)

/-- A nonempty prefix consisting of actual successive states of the chosen
color. The real vote differences and the value differences both telescope. -/
theorem batch_for_color (P : PeelingSystem X) (x : X) (hn : P.size x ≠ 0)
    (c : Bool) (hc : 0 ≤ P.count x c) (d : ℝ) (hd : 0 ≤ d) (hdx : P.lowerBound x c d) :
    ∃ (t : ColorTrace P x c d) (j : ℕ),
      0 < j ∧ j ≤ t.steps ∧ P.size (t.state j) < P.size x ∧
        P.value x + d * P.count x c ≤ P.value (t.state j) := by
  obtain ⟨t⟩ := P.colorTrace_exists x c d hdx
  let score (i : ℕ) := P.count (t.state i) c - P.count (t.state (i+1)) c
  have hsize0 : t.steps ≠ 0 := by
    intro h
    exact hn (by simpa only [h, t.first] using t.terminal)
  have sumScore (m : ℕ) :
      ∑ i ∈ range m, score i = P.count (t.state 0) c - P.count (t.state m) c := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; dsimp [score]; ring
  have htotal : ∑ i ∈ range t.steps, score i = P.count x c := by
    rw [sumScore, t.first, (P.base _ t.terminal).2 c, sub_zero]
  obtain ⟨j,hj,hjn,hs⟩ :=
    exists_weighted_prefix_margin score t.weight t.steps hsize0 (hd.trans t.lower) t.monotone
      (by rw [htotal]; exact hc)
  have sumValue (m : ℕ) (hm : m ≤ t.steps) :
      ∑ i ∈ range m, score i * t.weight i =
        P.value (t.state m) - P.value (t.state 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih (by omega), t.increment m (by omega)]
      dsimp [score]
      ring
  have size_le (m : ℕ) (hm : m ≤ t.steps) : P.size (t.state m) ≤ P.size x := by
    induction m with
    | zero => simp [t.first]
    | succ m ih => exact (t.decreases m (by omega)).le.trans (ih (by omega))
  have size_lt : P.size (t.state j) < P.size x := by
    cases j with
    | zero => omega
    | succ i => exact (t.decreases i (by omega)).trans_le (size_le i (by omega))
  rw [sumValue j hjn, t.first, htotal] at hs
  exact ⟨t, j, hj, hjn, size_lt, by
    linarith only [hs, mul_le_mul_of_nonneg_right t.lower hc]⟩

theorem available_batch (P : PeelingSystem X) (x : X) (hn : P.size x ≠ 0) :
    ∃ (c : Bool) (t : ColorTrace P x c 0) (j : ℕ),
      0 < j ∧ j ≤ t.steps ∧ P.size (t.state j) < P.size x ∧
        P.value x ≤ P.value (t.state j) := by
  obtain ⟨c, hc⟩ := P.available x
  obtain ⟨t,j,hj,hjn,hl,hv⟩ := P.batch_for_color x hn c hc 0 le_rfl (P.zero_lowerBound x c)
  exact ⟨c,t,j,hj,hjn,hl,by simpa using hv⟩

/-- The qualitative theorem following the proof by whole batches, separately
from the strengthened one-step quantitative induction in `Batch.lean`. -/
theorem value_neg_by_batches (P : PeelingSystem X) (x : X) : P.value x < 0 := by
  generalize hx : P.size x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h0 : P.size x = 0
    · exact (P.base x h0).1
    · obtain ⟨c,t,j,_,_,hlt,hle⟩ := P.available_batch x h0
      exact hle.trans_lt (ih _ (hlt.trans_eq hx) (t.state j) rfl)

/-- The absolute-vote margin from the same prefix construction. It only
uses the qualitative induction on the state reached after the batch. -/
theorem value_lt_neg_abs_by_batches (P : PeelingSystem X) (x : X)
    (d : ℝ) (hd : 0 ≤ d) (hlo : ∀ c, P.lowerBound x c d)
    (hcount : P.count x false = - P.count x true) :
    P.value x < -(d * |P.count x true|) := by
  by_cases hx : P.size x = 0
  · obtain ⟨hv,hz⟩ := P.base x hx
    simpa [hz true] using hv
  have margin (c : Bool) (hc : 0 ≤ P.count x c) : P.value x < -(d * P.count x c) := by
    obtain ⟨t,j,_,_,_,hv⟩ := P.batch_for_color x hx c hc d hd (hlo c)
    linarith only [hv, P.value_neg_by_batches (t.state j)]
  by_cases hc : 0 ≤ P.count x true
  · simpa [abs_of_nonneg hc] using margin true hc
  · have hc' : 0 ≤ P.count x false := by rw [hcount]; linarith
    simpa [abs_of_neg (lt_of_not_ge hc), hcount] using margin false hc'

end PeelingSystem
end Tao68
