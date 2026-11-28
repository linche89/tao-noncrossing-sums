import Tao68.Marked
import Tao68.Triple
import Tao68.Matching

/-! From the literal signed-sum endpoint assumptions to the real arithmetic
and matching lemmas. The representative of the sentinel is chosen after
the finite heights have been bounded. -/

namespace Tao68
noncomputable section

private theorem good_of_marked {M : ℝ} (hM : 0 ≤ M) {r : Row}
    (hr : ∀ x ∈ verts r, |x| ≤ M) (hp : (marked r).Pairwise TaoPair) :
    GoodMatch (en (lowered M) r) := by
  rw [← replace_marked M r]
  unfold GoodMatch
  rw [List.pairwise_map]
  exact hp.imp_of_mem fun he hf h => h.replace hM (marked_bounded hr he) (marked_bounded hr hf)

private theorem bounds_reverse {M : ℝ} {r : Row} (hr : ∀ x ∈ verts r, |x| ≤ M) :
    ∀ x ∈ verts (rr r), |x| ≤ M := by
  simpa using hr

theorem TaoRow.toRowOK {M : ℝ} {r : Row} (h : TaoRow r) (hM : 0 ≤ M)
    (hr : ∀ x ∈ verts r, |x| ≤ M) : RowOK (lowered M) r :=
  rowOK_of_en (good_of_marked hM hr h.first) (good_of_marked hM (bounds_reverse hr) h.second)

private theorem boxes_of_marked {M : ℝ} (hM : 0 ≤ M) {a b c : Row}
    (ha : ∀ x ∈ verts a, |x| ≤ M) (hb : ∀ x ∈ verts b, |x| ≤ M)
    (hc : ∀ x ∈ verts c, |x| ≤ M) (h : MarkedBoxes a b c) :
    FullBoxes (lowered M) a b c := by
  unfold FullBoxes
  rw [← replace_marked M a, ← replace_marked M b, ← replace_marked M c]
  intro e he f hf g hg
  obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
  obtain ⟨f',hf',rfl⟩ := List.mem_map.mp hf
  obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
  exact (h e' he' f' hf' g' hg').replace hM (marked_bounded ha he')
    (marked_bounded hb hf') (marked_bounded hc hg')

theorem TaoBoxes.toBoxRows {M : ℝ} {a b c : Row} (h : TaoBoxes a b c) (hM : 0 ≤ M)
    (ha : ∀ x ∈ verts a, |x| ≤ M) (hb : ∀ x ∈ verts b, |x| ≤ M)
    (hc : ∀ x ∈ verts c, |x| ≤ M) : BoxRows (lowered M) a b c :=
  ⟨boxes_of_marked hM ha hb hc h.first,
   boxes_of_marked hM (bounds_reverse ha) (bounds_reverse hb) (bounds_reverse hc) h.second⟩

theorem marked_covers {r : Row} {x : ℝ} (hx : x ∈ verts r) :
    ∃ e ∈ marked r, some x ∈ [e.1,e.2] := by
  obtain ⟨e,he,hy⟩ := (endpoints_en (x+1) r x).mpr (List.mem_cons_of_mem _ hx)
  simp only [en, List.mem_append, List.mem_singleton] at he
  rcases he with hf | rfl
  · refine ⟨markEdge e, ?_, ?_⟩
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨e,hf,rfl⟩
    · simpa [markEdge] using
        (List.mem_map_of_mem (f := (some : ℝ → Option ℝ)) hy)
  · refine ⟨(some r.2,none), by simp [marked], ?_⟩
    have h : x = r.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h
      · exact h
      · linarith
    simp [h]

theorem TaoBoxes.finite_ne {a b c : Row} (h : TaoBoxes a b c)
    {x y z : ℝ} (hx : x ∈ verts a) (hy : y ∈ verts b) (hz : z ∈ verts c) :
    x+y+z ≠ 0 := by
  obtain ⟨e,he,hx'⟩ := marked_covers hx
  obtain ⟨f,hf,hy'⟩ := marked_covers hy
  obtain ⟨g,hg,hz'⟩ := marked_covers hz
  have ne := (h.first e he f hf g hg).1 _ hx' _ hy' _ hz'
  intro eqn
  have eqn' : x + (y+z) = 0 := by linarith
  simp [sumSign, eqn', cmp] at ne

end
end Tao68
