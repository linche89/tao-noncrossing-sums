import Tao68.IndexedBoxes
import Tao68.Theorem

/-! The public, parameter-indexed statements. The input consists of three
ordinary lists of real heights. Edge indices start at zero and include both
sentinel edges. The exponent in the conclusion is the original position
minus one, i.e. the zero-based list index. -/

namespace Tao68
noncomputable section

/-- Conjecture 6.8 of Tao, arXiv:1611.07441v2, for arbitrary lists
of distinct heights of odd length, using the signed corner axioms. -/
theorem conjecture_6_8 (xs ys zs : List ℝ)
    (ox : xs.length % 2 = 1) (oy : ys.length % 2 = 1) (oz : zs.length % 2 = 1)
    (nx : xs.Nodup) (ny : ys.Nodup) (nz : zs.Nodup)
    (hx : IndexPair xs) (hy : IndexPair ys) (hz : IndexPair zs)
    (h : IndexBoxes xs ys zs) :
    indexedAlt xs + indexedAlt ys + indexedAlt zs < 0 := by
  simpa only [alt_rowOfPath] using encoded_conjecture_6_8
    (hx.toTaoRow ox nx) (hy.toTaoRow oy ny) (hz.toTaoRow oz nz) (h.toTaoBoxes ox oy oz)

/-- Within each row, any two distinct finite heights are separated by δ. -/
def ListSeparated (δ : ℝ) (xs : List ℝ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → δ ≤ |y-x|

private theorem ListSeparated.toRow {δ : ℝ} {xs : List ℝ}
    (h : ListSeparated δ xs) (odd : xs.length % 2 = 1) :
    Separated δ (rowOfPath xs odd) := by
  simpa only [Separated, verts_rowOfPath, ListSeparated] using h

private theorem votes_rowOfPath (xs : List ℝ) (h : xs.length % 2 = 1) :
    rcount (rowOfPath xs h) = oddVotes xs := by
  rw [← oddVotes_verts, verts_rowOfPath]

/-- Corollary 5 of the elimination note. Taking δ to be the smallest
within-row adjacent height-rank gap is a special case. -/
theorem corollary_5 (xs ys zs : List ℝ)
    (ox : xs.length % 2 = 1) (oy : ys.length % 2 = 1) (oz : zs.length % 2 = 1)
    (nx : xs.Nodup) (ny : ys.Nodup) (nz : zs.Nodup)
    (hx : IndexPair xs) (hy : IndexPair ys) (hz : IndexPair zs)
    (h : IndexBoxes xs ys zs) (δ : ℝ) (hδ : 0 ≤ δ)
    (dx : ListSeparated δ xs) (dy : ListSeparated δ ys) (dz : ListSeparated δ zs) :
    indexedAlt xs + indexedAlt ys + indexedAlt zs <
      -(δ * |((oddVotes xs + oddVotes ys + oddVotes zs : ℤ) : ℝ)|) := by
  simpa only [alt_rowOfPath, votes_rowOfPath] using encoded_quantitative_6_8
    (hx.toTaoRow ox nx) (hy.toTaoRow oy ny) (hz.toTaoRow oz nz) (h.toTaoBoxes ox oy oz)
    hδ (dx.toRow ox) (dy.toRow oy) (dz.toRow oz)

end
end Tao68
