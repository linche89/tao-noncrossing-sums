import Tao68.Row
import Tao68.Box

namespace Tao68

/-- The boxes for one color.  The sentinel edge is included in each row. -/
def FullBoxes (s : ℝ) (A B C : Row) : Prop :=
  ∀ e ∈ en s A, ∀ f ∈ en s B, ∀ g ∈ en s C, box e f g

/-- Reversing each row changes the color simultaneously in all three rows. -/
def BoxRows (s : ℝ) (A B C : Row) : Prop :=
  FullBoxes s A B C ∧ FullBoxes s (rr A) (rr B) (rr C)

theorem BoxRows.reverse {s : ℝ} {A B C : Row} (h : BoxRows s A B C) :
    BoxRows s (rr A) (rr B) (rr C) :=
  ⟨h.2, by simpa using h.1⟩

theorem FullBoxes.swap12 {s : ℝ} {A B C : Row} (h : FullBoxes s A B C) :
    FullBoxes s B A C :=
  fun e he f hf g hg => box_swap12.mp (h f hf e he g hg)

theorem FullBoxes.swap23 {s : ℝ} {A B C : Row} (h : FullBoxes s A B C) :
    FullBoxes s A C B :=
  fun e he f hf g hg => box_swap23.mp (h e he g hg f hf)

theorem BoxRows.swap12 {s : ℝ} {A B C : Row} (h : BoxRows s A B C) :
    BoxRows s B A C := ⟨h.1.swap12, h.2.swap12⟩

theorem BoxRows.swap23 {s : ℝ} {A B C : Row} (h : BoxRows s A B C) :
    BoxRows s A C B := ⟨h.1.swap23, h.2.swap23⟩

theorem BoxRows.cycle {s : ℝ} {A B C : Row} (h : BoxRows s A B C) :
    BoxRows s B C A := h.swap12.swap23

private theorem endpoint_across_colors {s : ℝ} {r : Row} {d : Edge}
    (hd : d ∈ en s (rr r)) {x : ℝ} (hx : x ∈ [d.1, d.2]) :
    ∃ f ∈ en s r, x ∈ [f.1, f.2] := by
  have h := (endpoints_en s (rr r) x).mp ⟨d, hd, hx⟩
  apply (endpoints_en s r x).mpr
  simpa using h

/-- Remove an edge in the first row. Shortness is needed only in the *other*
two rows for the box argument. Compare with the selected row when checking
the separate noncrossing axiom for that row. -/
theorem BoxRows.eraseFirst {s t : ℝ} {B C : Row} {l m : List Edge} {e : Edge}
    (h : BoxRows s (l ++ e :: m, t) B C)
    (hb : ∀ f ∈ en s B, |e.2-e.1| ≤ |f.2-f.1|)
    (hc : ∀ g ∈ en s C, |e.2-e.1| ≤ |g.2-g.1|) :
    BoxRows s (l ++ m, t) B C := by
  constructor
  · intro d hd f hf g hg
    apply h.1 d _ f hf g hg
    simp only [en, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    tauto
  · intro d hd f hf g hg
    have old (d' : Edge) (h' : d' ∈ back s (l ++ e :: m,t)) : box d' f g :=
      h.2 d' (by simpa only [en_rr, List.mem_reverse] using h') f hf g hg
    have he : e ∈ en s (l ++ e :: m,t) := by simp [en]
    have neutral : ShortNeutral (e.2,e.1) f g := by
      intro y hy z hz
      obtain ⟨f',hf',hy'⟩ := endpoint_across_colors hf hy
      obtain ⟨g',hg',hz'⟩ := endpoint_across_colors hg hz
      exact (shortest_neutral (h.1 e he f' hf' g' hg') (hb f' hf') (hc g' hg')
        y hy' z hz').symm
    obtain ⟨pre, tail, hOld, hNew⟩ := back_splice s l e m t
    rw [en_rr, List.mem_reverse, hNew] at hd
    by_cases hp : d ∈ pre
    · exact old d (by rw [hOld]; simp [hp])
    by_cases ht : d ∈ tail
    · exact old d (by rw [hOld]; simp [ht])
    have eq : d = (headVal m t, lastPrev s l) := by simpa [hp, ht] using hd
    rw [eq]
    exact box_bridge
      (old (headVal m t,e.2) (by rw [hOld]; simp))
      neutral
      (old (e.1,lastPrev s l) (by rw [hOld]; simp))

theorem BoxRows.eraseSecond {s t : ℝ} {A C : Row} {l m : List Edge} {e : Edge}
    (h : BoxRows s A (l ++ e :: m, t) C)
    (ha : ∀ f ∈ en s A, |e.2-e.1| ≤ |f.2-f.1|)
    (hc : ∀ g ∈ en s C, |e.2-e.1| ≤ |g.2-g.1|) :
    BoxRows s A (l ++ m, t) C := (h.swap12.eraseFirst ha hc).swap12

theorem BoxRows.eraseThird {s t : ℝ} {A B : Row} {l m : List Edge} {e : Edge}
    (h : BoxRows s A B (l ++ e :: m, t))
    (ha : ∀ f ∈ en s A, |e.2-e.1| ≤ |f.2-f.1|)
    (hb : ∀ g ∈ en s B, |e.2-e.1| ≤ |g.2-g.1|) :
    BoxRows s A B (l ++ m, t) :=
  (h.swap23.swap12.eraseFirst ha hb).swap12.swap23

/-- Finite-row bounds allow us to use a single ordinary real for minus infinity. -/
def fits (M : ℝ) (r : Row) : Prop := ∀ x ∈ verts r, |x| ≤ M

theorem fits_rr {M : ℝ} {r : Row} (h : fits M r) : fits M (rr r) := by
  intro x hx
  apply h x
  simpa using hx

theorem fits_erase {M t : ℝ} {l m : List Edge} {e : Edge}
    (h : fits M (l ++ e :: m,t)) : fits M (l ++ m,t) :=
  fun x hx => h x (verts_erase_subset l e m t hx)

theorem full_short {M s : ℝ} {r : Row} {e : Edge}
    (hM : 0 ≤ M) (hs : s ≤ -(3*M+1))
    (hu : |e.1| ≤ M) (hv : |e.2| ≤ M) (hr : fits M r)
    (h : ∀ f ∈ r.1, |e.2-e.1| ≤ |f.2-f.1|) :
    ∀ f ∈ en s r, |e.2-e.1| ≤ |f.2-f.1| := by
  intro f hf
  change f ∈ r.1 ++ [(r.2,s)] at hf
  rcases List.mem_append.mp hf with ha | hb
  · exact h f ha
  · have heq : f = (r.2,s) := by simpa using hb
    rw [heq]
    change |e.2-e.1| ≤ |s-r.2|
    have ht := (abs_le.mp (hr r.2 (last_mem_verts r))).1
    have hle : |e.2-e.1| ≤ 2*M := abs_le.mpr ⟨by
      linarith [(abs_le.mp hv).1, (abs_le.mp hu).2], by
      linarith [(abs_le.mp hu).1, (abs_le.mp hv).2]⟩
    rw [abs_of_nonpos (show s-r.2 ≤ 0 by linarith)]
    linarith

theorem BoxRows.singleton_zero {M s a b c : ℝ} (hM : 0 ≤ M) (hs : s ≤ -(3*M+1))
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (h : BoxRows s ([],a) ([],b) ([],c)) : h3 a b c = 0 := by
  have hbox := h.1 (a,s) (by simp [en]) (b,s) (by simp [en]) (c,s) (by simp [en])
  have a' := (abs_le.mp ha).2
  have b' := (abs_le.mp hb).2
  have c' := (abs_le.mp hc).2
  simpa [box, face, h3, pos,
    show ¬ 0 < a+(b+s) by linarith, show ¬ 0 < a+(s+c) by linarith,
    show ¬ 0 < a+(s+s) by linarith, show ¬ 0 < s+(b+c) by linarith,
    show ¬ 0 < s+(b+s) by linarith, show ¬ 0 < s+(s+c) by linarith,
    show ¬ 0 < s+(s+s) by linarith] using hbox

end Tao68
