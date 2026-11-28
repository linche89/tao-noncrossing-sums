import Tao68.Marked
import Mathlib.Tactic.NormNum

/-! Sharpness of the universal coefficient in Corollary 5. All assumptions
are checked using the marked endpoints, so this example is independent of
the proof of the upper bound. -/

namespace Tao68

noncomputable section

private def threeLevels : Row := ([(0, 1)], 2)
private def oneLevel (x : ℝ) : Row := ([], x)

private theorem singleton_tao (x : ℝ) : TaoRow (oneLevel x) := by
  constructor <;> simp [oneLevel, verts, vals, marked, rr, revPairs]

private theorem three_tao : TaoRow threeLevels := by
  constructor <;>
    norm_num [threeLevels, verts, vals, marked, markEdge, rr, revPairs, snoc,
      List.pairwise_cons, TaoPair, compareMarked, cmp]

private theorem sharp_boxes {e : ℝ} (he : 0 < e) :
    TaoBoxes threeLevels (oneLevel 0) (oneLevel (-2-e)) := by
  have h₀ : -2 - e < 0 := by linarith
  have h₁ : 1 + (-2 - e) < 0 := by linarith
  have h₂ : 2 + (-2 - e) < 0 := by linarith
  constructor <;>
    simp [MarkedBoxes, marked, markEdge, rr, revPairs, snoc, threeLevels,
      oneLevel, TaoCube, sumSign, cmp, h₀, h₁, h₂]

/-- Pairwise separation by one including a pair at distance exactly one
identifies the smallest positive within-row gap as one. -/
theorem coefficient_one_optimal (C : ℝ) (hC : 1 < C) :
    ∃ a b c : Row,
      TaoRow a ∧ TaoRow b ∧ TaoRow c ∧ TaoBoxes a b c ∧
      (∀ r ∈ [a,b,c], ∀ x ∈ verts r, ∀ y ∈ verts r, x ≠ y → 1 ≤ |x-y|) ∧
      (∃ r ∈ [a,b,c], ∃ x ∈ verts r, ∃ y ∈ verts r, |x-y| = 1) ∧
      ((a.1.map rise).sum + (b.1.map rise).sum + (c.1.map rise).sum = 1) ∧
      -C < alt a + alt b + alt c := by
  let e := (C-1)/2
  have he : 0 < e := by dsimp [e]; linarith
  refine ⟨threeLevels, oneLevel 0, oneLevel (-2-e), three_tao,
    singleton_tao _, singleton_tao _, sharp_boxes he, ?_, ?_, ?_, ?_⟩
  · norm_num [threeLevels, oneLevel, verts, vals]
    rintro x ((rfl | rfl) | rfl) y ((rfl | rfl) | rfl) <;> norm_num
  · exact ⟨threeLevels, by simp, 0, by norm_num [threeLevels, verts, vals],
      1, by norm_num [threeLevels, verts, vals], by norm_num⟩
  · norm_num [threeLevels, oneLevel, rise, cmp]
  · simp [threeLevels, oneLevel, alt, e]
    linarith

end
end Tao68
