import Tao68.PathMarked
import Tao68.Sign
import Tao68.MatchingCore

/-! Convert the hypotheses with Tao's original edge indices to the paired-row
representation. A finite row is numbered from 1 to k. Edge p runs from p to
p+1; the entries at 0 and k+1 are both the literal lower sentinel `none`. -/

namespace Tao68
noncomputable section

def indexEdge (xs : List ℝ) (p : ℕ) : MarkedEdge :=
  pathEdge none (xs.map some) p

/-- Hypothesis (i). `TaoPair` uses the signs of x-y on its four corners. -/
def IndexPair (xs : List ℝ) : Prop :=
  ∀ p q : ℕ, p < q → q ≤ xs.length → p % 2 = q % 2 →
    TaoPair (indexEdge xs p) (indexEdge xs q)

/-- Hypothesis (ii). `TaoCube` requires every signed sum to be nonzero
and has exactly the alternating eight-corner sum in Definition 6.3. -/
def IndexBoxes (xs ys zs : List ℝ) : Prop :=
  ∀ p q r : ℕ, p ≤ xs.length → q ≤ ys.length → r ≤ zs.length →
    p % 2 = q % 2 → q % 2 = r % 2 →
    TaoCube (indexEdge xs p) (indexEdge ys q) (indexEdge zs r)

private theorem marked_rev_color (r : Row) :
    marked (rr r) = ((paramEdges none ((verts r).map some) false).map Prod.swap).reverse := by
  rw [paramEdges_even_marked, List.reverse_reverse]

private theorem valid_index {k i : ℕ} {c : Bool} (odd : k % 2 = 1)
    (hi : i < (k+1)/2) : 2*i+c.toNat ≤ k := by
  cases c <;> simp <;> omega

private theorem pairwise_color {xs : List ℝ} (odd : xs.length % 2 = 1)
    (h : IndexPair xs) (c : Bool) :
    (paramEdges none (xs.map some) c).Pairwise TaoPair := by
  rw [paramEdges_indices]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.length_map, List.length_range] at hi hj
  simp only [List.getElem_map, List.getElem_range]
  apply h
  · omega
  · apply valid_index odd
    simpa using hj
  · cases c <;> simp

private theorem at_color {xs ys zs : List ℝ}
    (ox : xs.length % 2 = 1) (oy : ys.length % 2 = 1) (oz : zs.length % 2 = 1)
    (h : IndexBoxes xs ys zs) {c : Bool} :
    ∀ e ∈ paramEdges none (xs.map some) c, ∀ f ∈ paramEdges none (ys.map some) c,
    ∀ g ∈ paramEdges none (zs.map some) c, TaoCube e f g := by
  intro e he f hf g hg
  rw [paramEdges_indices] at he hf hg
  simp only [List.mem_map, List.mem_range, List.length_map] at he hf hg
  obtain ⟨i,hi,rfl⟩ := he
  obtain ⟨j,hj,rfl⟩ := hf
  obtain ⟨k,hk,rfl⟩ := hg
  apply h <;> first | exact valid_index ox hi | exact valid_index oy hj |
    exact valid_index oz hk | cases c <;> simp

theorem IndexPair.toTaoRow {xs : List ℝ} (h : IndexPair xs)
    (odd : xs.length % 2 = 1) (hn : xs.Nodup) : TaoRow (rowOfPath xs odd) := by
  let r := rowOfPath xs odd
  have hverts : verts r = xs := verts_rowOfPath xs odd
  change TaoRow r
  constructor
  · rwa [hverts]
  · rw [← paramEdges_odd_marked, hverts]
    exact pairwise_color odd h true
  · rw [marked_rev_color, pairwiseTaoPair_reverse, pairwiseTaoPair_swap, hverts]
    exact pairwise_color odd h false

theorem IndexBoxes.toTaoBoxes {xs ys zs : List ℝ} (h : IndexBoxes xs ys zs)
    (ox : xs.length % 2 = 1) (oy : ys.length % 2 = 1) (oz : zs.length % 2 = 1) :
    TaoBoxes (rowOfPath xs ox) (rowOfPath ys oy) (rowOfPath zs oz) := by
  constructor
  · unfold MarkedBoxes
    simp only [← paramEdges_odd_marked, verts_rowOfPath]
    exact at_color ox oy oz h
  · intro e he f hf g hg
    simp only [marked_rev_color, List.mem_reverse, List.mem_map, verts_rowOfPath] at he hf hg
    obtain ⟨e',he',rfl⟩ := he
    obtain ⟨f',hf',rfl⟩ := hf
    obtain ⟨g',hg',rfl⟩ := hg
    simpa only [TaoCube.swap1, TaoCube.swap2, TaoCube.swap3] using
      (at_color ox oy oz h e' he' f' hf' g' hg')

private theorem index_color (p : ℕ) : ∃ c : Bool, p % 2 = c.toNat := by
  by_cases h : p % 2 = 0
  · exact ⟨false,h⟩
  · exact ⟨true, by change p % 2 = 1; omega⟩

private theorem index_coordinates {k p : ℕ} {c : Bool}
    (hk : k % 2 = 1) (hp : p ≤ k) (hc : p % 2 = c.toNat) :
    p/2 < (k+1)/2 ∧ 2*(p/2)+c.toNat = p := by
  cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at * <;> omega

private theorem pair_at_indices {xs : List ℝ} {c : Bool}
    (h : (paramEdges none (xs.map some) c).Pairwise TaoPair)
    (odd : xs.length % 2 = 1) {p q : ℕ} (hpq : p < q) (hq : q ≤ xs.length)
    (hpc : p % 2 = c.toNat) (hqc : q % 2 = c.toNat) :
    TaoPair (indexEdge xs p) (indexEdge xs q) := by
  rw [paramEdges_indices] at h
  obtain ⟨ip,ep⟩ := index_coordinates odd (hpq.le.trans hq) hpc
  obtain ⟨iq,eq⟩ := index_coordinates odd hq hqc
  have tab := List.pairwise_iff_getElem.mp h (p/2) (q/2) (by simpa using ip)
    (by simpa using iq) (by omega)
  simpa only [indexEdge, List.getElem_map, List.getElem_range, ep, eq] using tab

/-- No information is lost in passing from numerical edge indices to the
two paired matchings. The separate non-repetition hypothesis is retained. -/
theorem indexed_row_iff {xs : List ℝ} (odd : xs.length % 2 = 1) :
    TaoRow (rowOfPath xs odd) ↔ xs.Nodup ∧ IndexPair xs := by
  refine ⟨fun h => ⟨by simpa only [verts_rowOfPath] using h.nodup, ?_⟩,
    fun h => h.2.toTaoRow odd h.1⟩
  intro p q hpq hq hpar
  obtain ⟨c,hc⟩ := index_color p
  apply pair_at_indices (c:=c) _ odd hpq hq hc (hpar.symm.trans hc)
  cases c with
  | true =>
    have H := h.first
    rwa [← paramEdges_odd_marked, verts_rowOfPath] at H
  | false =>
    have H := h.second
    rwa [marked_rev_color, pairwiseTaoPair_reverse, pairwiseTaoPair_swap, verts_rowOfPath] at H

private theorem edge_in_color {xs : List ℝ} {c : Bool} {p : ℕ}
    (odd : xs.length % 2 = 1) (hp : p ≤ xs.length) (hc : p % 2 = c.toNat) :
    indexEdge xs p ∈ paramEdges none (xs.map some) c := by
  obtain ⟨i,eq⟩ := index_coordinates odd hp hc
  rw [paramEdges_indices, List.mem_map]
  exact ⟨p/2, by simpa using i, by rw [eq]; rfl⟩

private theorem in_rev_marked {xs : List ℝ} (odd : xs.length % 2 = 1)
    {e : MarkedEdge} (he : e ∈ paramEdges none (xs.map some) false) :
    e.swap ∈ marked (rr (rowOfPath xs odd)) := by
  rw [marked_rev_color, verts_rowOfPath, List.mem_reverse, List.mem_map]
  exact ⟨e, he, rfl⟩

private theorem in_odd_marked {xs : List ℝ} (odd : xs.length % 2 = 1)
    {e : MarkedEdge} (he : e ∈ paramEdges none (xs.map some) true) :
    e ∈ marked (rowOfPath xs odd) := by
  rwa [← paramEdges_odd_marked, verts_rowOfPath]

theorem indexed_boxes_iff {xs ys zs : List ℝ}
    (ox : xs.length % 2 = 1) (oy : ys.length % 2 = 1) (oz : zs.length % 2 = 1) :
    TaoBoxes (rowOfPath xs ox) (rowOfPath ys oy) (rowOfPath zs oz) ↔ IndexBoxes xs ys zs := by
  refine ⟨?_, fun h => h.toTaoBoxes ox oy oz⟩
  intro h p q r hp hq hr hi hj
  obtain ⟨c,hc⟩ := index_color p
  have ep := edge_in_color ox hp hc
  have eq := edge_in_color oy hq (hi.symm.trans hc)
  have er := edge_in_color oz hr (hj.symm.trans (hi.symm.trans hc))
  cases c with
  | true => exact h.first _ (in_odd_marked ox ep) _ (in_odd_marked oy eq) _ (in_odd_marked oz er)
  | false =>
    simpa only [TaoCube.swap1, TaoCube.swap2, TaoCube.swap3] using
      h.second _ (in_rev_marked ox ep) _ (in_rev_marked oy eq) _ (in_rev_marked oz er)

/-- The odd finite edges are (y1,y2), (y3,y4), ... in the original row. -/
def oddVotes (xs : List ℝ) : ℤ := ((consecutivePairs xs).map rise).sum

theorem oddVotes_verts (r : Row) : oddVotes (verts r) = rcount r := by
  obtain ⟨l,t⟩ := r
  have pairs : consecutivePairs (verts (l,t)) = l := by
    induction l with
    | nil => rfl
    | cons e l ih => exact congrArg (List.cons e) ih
  simp [oddVotes, rcount, pairs]

end
end Tao68
