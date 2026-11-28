import Tao68.Triple

namespace Tao68

private theorem finite_bound (xs : List ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ xs, |x| ≤ M := by
  induction xs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨M,hM,h⟩ := ih
    refine ⟨max |y| M, hM.trans (le_max_right _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (h _ hx).trans (le_max_right _ _)

/-- The real sentinel for all three rows may be chosen *after* the input rows. -/
theorem exists_common_bound (a b c : Row) :
    ∃ M : ℝ, 0 ≤ M ∧ fits M a ∧ fits M b ∧ fits M c := by
  obtain ⟨M,hM,h⟩ := finite_bound (verts a ++ verts b ++ verts c)
  refine ⟨M,hM,?_,?_,?_⟩ <;> intro x hx <;> apply h <;> simp [hx]

/-- A lower bound for the absolute difference between distinct finite heights. -/
def Separated (δ : ℝ) (r : Row) : Prop :=
  ∀ x ∈ verts r, ∀ y ∈ verts r, x ≠ y → δ ≤ |y-x|

theorem Separated.reverse {δ : ℝ} {r : Row} (h : Separated δ r) :
    Separated δ (rr r) := by
  intro x hx y hy hne
  exact h x (by simpa using hx) y (by simpa using hy) hne

private theorem pair_appears {e : Edge} (l : List Edge) (t : ℝ) (he : e ∈ l) :
    [e.1,e.2].Sublist (verts (l,t)) := by
  induction l with
  | nil => simp at he
  | cons d ds ih =>
    rcases List.mem_cons.mp he with rfl | hd
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
    · exact List.Sublist.cons _ (List.Sublist.cons _ (ih hd))

theorem Separated.edge {δ : ℝ} {r : Row} (h : Separated δ r)
    (hd : (verts r).Nodup) (e : Edge) (he : e ∈ r.1) : δ ≤ |e.2 - e.1| := by
  have hpair := hd.sublist (pair_appears r.1 r.2 he)
  have hne : e.1 ≠ e.2 := by simpa using hpair
  exact h _ (fst_mem_verts_of_mem r he) _ (snd_mem_verts_of_mem r he) hne

theorem Separated.erase {δ t : ℝ} {l m : List Edge} {e : Edge}
    (h : Separated δ (l ++ e :: m,t)) : Separated δ (l ++ m,t) :=
  fun x hx y hy hne => h x (verts_erase_subset l e m t hx)
    y (verts_erase_subset l e m t hy) hne

end Tao68
