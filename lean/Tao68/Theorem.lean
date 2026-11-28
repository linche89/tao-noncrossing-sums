import Tao68.Engine
import Tao68.Original
import Tao68.Bounds

/-! Conjecture 6.8 and the margin estimate on arbitrary real rows. The public
hypotheses use a literal lower sentinel, not a cutoff supplied by the caller. -/

namespace Tao68
noncomputable section

private def asInstance {a b c : Row} {M : ℝ}
    (ha : TaoRow a) (hb : TaoRow b) (hc : TaoRow c) (h : TaoBoxes a b c)
    (hM : 0 ≤ M) (fa : fits M a) (fb : fits M b) (fc : fits M c) :
    Instance M (lowered M) where
  a := a
  b := b
  c := c
  oka := ha.toRowOK hM fa
  okb := hb.toRowOK hM fb
  okc := hc.toRowOK hM fc
  fa := fa
  fb := fb
  fc := fc
  boxes := h.toBoxRows hM fa fb fc
  nz := fun _ hx _ hy _ hz => h.finite_ne hx hy hz

/-- Three arbitrary odd rows satisfying Tao's signed two- and three-edge
conditions have negative total alternating sum. -/
theorem encoded_conjecture_6_8 {a b c : Row}
    (ha : TaoRow a) (hb : TaoRow b) (hc : TaoRow c) (h : TaoBoxes a b c) :
    alt a + alt b + alt c < 0 := by
  obtain ⟨M,hM,fa,fb,fc⟩ := exists_common_bound a b c
  exact (asInstance ha hb hc h hM fa fb fc).negative hM le_rfl

/-- Any nonnegative lower bound on the gaps between distinct heights in
each row gives the quantitative conclusion. In particular the smallest
adjacent gap in the three height-sorted rows is an admissible choice. -/
theorem encoded_quantitative_6_8 {a b c : Row}
    (ha : TaoRow a) (hb : TaoRow b) (hc : TaoRow c) (h : TaoBoxes a b c)
    {d : ℝ} (hd : 0 ≤ d) (da : Separated d a) (db : Separated d b)
    (dc : Separated d c) :
    alt a + alt b + alt c < -(d * |((rcount a + rcount b + rcount c : ℤ) : ℝ)|) := by
  obtain ⟨M,hM,fa,fb,fc⟩ := exists_common_bound a b c
  let P := asInstance ha hb hc h hM fa fb fc
  have hl : P.lower d := by
    intro e he
    change e ∈ a.1 ++ b.1 ++ c.1 at he
    rcases List.mem_append.mp he with hab | h3
    · rcases List.mem_append.mp hab with h1 | h2
      · exact da.edge ha.nodup e h1
      · exact db.edge hb.nodup e h2
    · exact dc.edge hc.nodup e h3
  have hr : P.flip.lower d := by
    intro e he
    change e ∈ (rr a).1 ++ (rr b).1 ++ (rr c).1 at he
    rcases List.mem_append.mp he with hab | h3
    · rcases List.mem_append.mp hab with h1 | h2
      · exact da.reverse.edge (by simpa using ha.nodup) e h1
      · exact db.reverse.edge (by simpa using hb.nodup) e h2
    · exact dc.reverse.edge (by simpa using hc.nodup) e h3
  exact P.margin hM le_rfl d hd hl hr

end
end Tao68
