import Tao68.IndexedOriginal
import Tao68.Gap
import Tao68.Sharp
import Tao68.Equivalence

/-! Entry points for Conjecture 6.8 and the smallest-gap bound.
See also the signed-corner definitions in Tao68/IndexedBoxes.lean. -/
namespace Tao68

/-- Corollary 5 with the gap calculated from the actual input rows. In the
all-singleton case the gap is defined as zero and this gives strict negativity. -/
theorem corollary_5_min_gap (xs ys zs : List ℝ)
    (ox : xs.length % 2 = 1) (oy : ys.length % 2 = 1) (oz : zs.length % 2 = 1)
    (nx : xs.Nodup) (ny : ys.Nodup) (nz : zs.Nodup)
    (hx : IndexPair xs) (hy : IndexPair ys) (hz : IndexPair zs)
    (h : IndexBoxes xs ys zs) :
    indexedAlt xs + indexedAlt ys + indexedAlt zs <
      -(minRowGap xs ys zs * |((oddVotes xs + oddVotes ys + oddVotes zs : ℤ) : ℝ)|) := by
  apply corollary_5 _ _ _ ox oy oz nx ny nz hx hy hz h _ (minRowGap_nonneg xs ys zs)
  · exact fun _ ha _ hb hn => minRowGap_le_of_mem xs ys zs (r := xs) (by simp) ha hb hn
  · exact fun _ ha _ hb hn => minRowGap_le_of_mem xs ys zs (r := ys) (by simp) ha hb hn
  · exact fun _ ha _ hb hn => minRowGap_le_of_mem xs ys zs (r := zs) (by simp) ha hb hn

end Tao68
