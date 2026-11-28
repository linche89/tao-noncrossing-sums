import Tao68.Original

/-! Bidirectional checks of the signed-sum transcription in §1. Distinct row
vertices and nonzero finite triple sums are kept visible on the real side. -/
namespace Tao68
noncomputable section

def CornersNonzero (e f g : MarkedEdge) : Prop :=
  ∀ x ∈ [e.1,e.2], ∀ y ∈ [f.1,f.2], ∀ z ∈ [g.1,g.2], sumSign x y z ≠ 0

/-- In a color matching only the terminal unmatched vertex is paired with the
lower sentinel. Thus the negative and positive infinities of a comparison
from two distinct edges in Tao's (i) never occur together. -/
theorem marked_no_mixed_infinities (r : Row) :
    (marked r).Pairwise (fun e f =>
      none ∈ [e.1,e.2] → none ∉ [f.1,f.2]) := by
  obtain ⟨es,t⟩ := r
  induction es with
  | nil => simp [marked]
  | cons e es ih =>
    change (markEdge e :: marked (es,t)).Pairwise _
    apply List.Pairwise.cons
    · intro f hf h
      simp [markEdge] at h
    · exact ih

private theorem cmp_ne_of_ne {x y : ℝ} (h : x ≠ y) : cmp x y ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [cmp,h]
  · simp [cmp,h,not_lt_of_gt h]

theorem taoPair_iff_apart_nc {M : ℝ} (hM : 0 ≤ M) {e f : MarkedEdge}
    (he : boundedEdge M e) (hf : boundedEdge M f) :
    TaoPair e f ↔ Apart (replaceEdge M e) (replaceEdge M f) ∧
                   NC (replaceEdge M e) (replaceEdge M f) := by
  refine ⟨fun h => h.replace hM he hf, ?_⟩
  rintro ⟨⟨a,b,c,d⟩,h⟩
  constructor
  · intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [← replace_compare hM he.1 hf.1]; exact cmp_ne_of_ne a
    · rw [← replace_compare hM he.1 hf.2]; exact cmp_ne_of_ne b
    · rw [← replace_compare hM he.2 hf.1]; exact cmp_ne_of_ne c
    · rw [← replace_compare hM he.2 hf.2]; exact cmp_ne_of_ne d
  · simpa only [NC,replaceEdge,replace_compare hM he.1 hf.1,replace_compare hM he.1 hf.2,
      replace_compare hM he.2 hf.1,replace_compare hM he.2 hf.2] using h

theorem taoCube_iff_nonzero_box {M : ℝ} (hM : 0 ≤ M) {e f g : MarkedEdge}
    (he : boundedEdge M e) (hf : boundedEdge M f) (hg : boundedEdge M g) :
    TaoCube e f g ↔ CornersNonzero e f g ∧ box (replaceEdge M e) (replaceEdge M f) (replaceEdge M g) := by
  refine ⟨fun h => ⟨h.1, h.replace hM he hf hg⟩, ?_⟩
  rintro ⟨hn, hb⟩
  refine ⟨hn, ?_⟩
  have h000 := replace_sumSign hM he.1 hf.1 hg.1 (hn _ (by simp) _ (by simp) _ (by simp))
  have h001 := replace_sumSign hM he.1 hf.1 hg.2 (hn _ (by simp) _ (by simp) _ (by simp))
  have h010 := replace_sumSign hM he.1 hf.2 hg.1 (hn _ (by simp) _ (by simp) _ (by simp))
  have h011 := replace_sumSign hM he.1 hf.2 hg.2 (hn _ (by simp) _ (by simp) _ (by simp))
  have h100 := replace_sumSign hM he.2 hf.1 hg.1 (hn _ (by simp) _ (by simp) _ (by simp))
  have h101 := replace_sumSign hM he.2 hf.1 hg.2 (hn _ (by simp) _ (by simp) _ (by simp))
  have h110 := replace_sumSign hM he.2 hf.2 hg.1 (hn _ (by simp) _ (by simp) _ (by simp))
  have h111 := replace_sumSign hM he.2 hf.2 hg.2 (hn _ (by simp) _ (by simp) _ (by simp))
  rw [h000,h001,h010,h011,h100,h101,h110,h111]
  simp only [box,face,replaceEdge] at hb
  omega

private theorem marked_pairwise_iff {M : ℝ} (hM : 0 ≤ M) {r : Row} (hr : fits M r) :
    (marked r).Pairwise TaoPair ↔ GoodMatch (en (lowered M) r) := by
  rw [← replace_marked M r, GoodMatch, List.pairwise_map]
  exact List.Pairwise.iff_of_mem fun he hf =>
    taoPair_iff_apart_nc hM (marked_bounded hr he) (marked_bounded hr hf)

theorem taoRow_iff_nodup_rowOK {M : ℝ} (hM : 0 ≤ M) {r : Row} (hr : fits M r) :
    TaoRow r ↔ (verts r).Nodup ∧ RowOK (lowered M) r := by
  refine ⟨fun h => ⟨h.nodup, h.toRowOK hM hr⟩, ?_⟩
  rintro ⟨hn,ha,hb⟩
  refine ⟨hn,(marked_pairwise_iff hM hr).mpr ha, (marked_pairwise_iff hM (fits_rr hr)).mpr ?_⟩
  simpa only [en_rr,goodMatch_reverse] using hb

private theorem marked_finite_mem {r : Row} {e : MarkedEdge} (he : e ∈ marked r)
    {x : ℝ} (hx : some x ∈ [e.1,e.2]) : x ∈ verts r := by
  simp only [marked,List.mem_append,List.mem_map,List.mem_singleton] at he
  rcases he with ⟨d,hd,rfl⟩ | rfl
  · simp [markEdge] at hx
    rcases hx with rfl | rfl
    · exact fst_mem_verts_of_mem r hd
    · exact snd_mem_verts_of_mem r hd
  · have h : x = r.2 := by simpa using hx
    rw [h]
    exact last_mem_verts r

private def NoZeroFinite (a b c : Row) : Prop :=
  ∀ x ∈ verts a, ∀ y ∈ verts b, ∀ z ∈ verts c, x+y+z ≠ 0

private theorem markedBoxes_of_full {M : ℝ} (hM : 0 ≤ M) {a b c : Row}
    (ha : fits M a) (hb : fits M b) (hc : fits M c)
    (nz : NoZeroFinite a b c) (h : FullBoxes (lowered M) a b c) : MarkedBoxes a b c := by
  intro e he f hf g hg
  apply (taoCube_iff_nonzero_box hM (marked_bounded ha he) (marked_bounded hb hf)
    (marked_bounded hc hg)).mpr
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz
    cases x with
    | none => simp [sumSign]
    | some x =>
      cases y with
      | none => simp [sumSign]
      | some y =>
        cases z with
        | none => simp [sumSign]
        | some z =>
          have nn := nz x (marked_finite_mem he hx) y (marked_finite_mem hf hy)
            z (marked_finite_mem hg hz)
          exact cmp_ne_of_ne (by simpa only [← add_assoc] using nn)
  · apply h <;> rw [← replace_marked]
    · exact List.mem_map_of_mem he
    · exact List.mem_map_of_mem hf
    · exact List.mem_map_of_mem hg

theorem taoBoxes_iff_finite_nonzero_boxRows {M : ℝ} (hM : 0 ≤ M) {a b c : Row}
    (ha : fits M a) (hb : fits M b) (hc : fits M c) :
    TaoBoxes a b c ↔
      (∀ x ∈ verts a, ∀ y ∈ verts b, ∀ z ∈ verts c, x+y+z ≠ 0) ∧
        BoxRows (lowered M) a b c := by
  refine ⟨fun h => ⟨fun _ hx _ hy _ hz => h.finite_ne hx hy hz,
    h.toBoxRows hM ha hb hc⟩, ?_⟩
  rintro ⟨nz,h₁,h₂⟩
  refine ⟨markedBoxes_of_full hM ha hb hc nz h₁,
    markedBoxes_of_full hM (fits_rr ha) (fits_rr hb) (fits_rr hc) ?_ h₂⟩
  intro x hx y hy z hz
  exact nz x (by simpa using hx) y (by simpa using hy) z (by simpa using hz)

end
end Tao68
