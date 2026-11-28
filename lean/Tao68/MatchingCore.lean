import Tao68.Row
import Tao68.MatchingBase
import Mathlib.Data.Finset.Max

namespace Tao68

noncomputable section

def RowOK (s : ℝ) (r : Row) : Prop := GoodMatch (en s r) ∧ GoodMatch (back s r)

def rcount (r : Row) : ℤ := (r.1.map rise).sum

theorem rowOK_of_en {s : ℝ} {r : Row} (h₁ : GoodMatch (en s r))
    (h₂ : GoodMatch (en s (rr r))) : RowOK s r :=
  ⟨h₁, goodMatch_reverse.mp (en_rr s r ▸ h₂)⟩

theorem rowOK_rr_iff (s : ℝ) (r : Row) : RowOK s (rr r) ↔ RowOK s r := by
  have swapEn (q : Row) : GoodMatch (en s (rr q)) ↔ GoodMatch (back s q) := by
    rw [en_rr,goodMatch_reverse]
  constructor
  · intro h
    exact ⟨by simpa using (swapEn (rr r)).mpr h.2, (swapEn r).mp h.1⟩
  · intro h
    exact rowOK_of_en ((swapEn r).mpr h.2) (by simpa using h.1)

theorem goodSplice (l : List Edge) (e : Edge) (m : List Edge) :
    GoodMatch (l ++ e :: m) ↔
      (∀ f ∈ l ++ m, Apart e f ∧ NC e f) ∧ GoodMatch (l ++ m) := by
  unfold GoodMatch
  exact (List.pairwise_middle goodPair_symm).trans List.pairwise_cons

theorem backEnd {s : ℝ} {r : Row} {e : Edge} (h : e ∈ back s r)
    {w : ℝ} (hw : w ∈ [e.1,e.2]) : w ∈ s :: verts r := by
  have hen : e ∈ en s (rr r) := by simpa [en_rr] using h
  simpa using (endpoints_en s (rr r) w).mp ⟨e,hen,hw⟩

/-- The untouched heights of the shortened row, including the sentinel,
all compare identically to the two removed endpoints. -/
theorem survivingComparisons {s t : ℝ} {l m : List Edge} {e : Edge}
    (ok : RowOK s (l ++ e :: m, t))
    (small : ∀ f ∈ en s (l ++ e :: m, t), |e.2-e.1| ≤ |f.2-f.1|) :
    GoodMatch (en s (l ++ m, t)) ∧
      ∀ w ∈ s :: verts (l ++ m, t), cmp e.1 w = cmp e.2 w := by
  have h := (goodSplice l e (m ++ [(t,s)])).mp
    (by simpa [en,List.append_assoc] using ok.1)
  refine ⟨by simpa [en,List.append_assoc] using h.2, ?_⟩
  intro w hw
  obtain ⟨f,hf,hw'⟩ := (endpoints_en s (l++m,t) w).mpr hw
  have hf' : f ∈ l ++ (m ++ [(t,s)]) := by simpa [en,List.append_assoc] using hf
  have hfOld : f ∈ en s (l++e::m,t) := by
    simpa only [en, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] using
      (show (f ∈ l ∨ f = e ∨ f ∈ m) ∨ f = (t,s) by
         simp only [List.mem_append,List.mem_singleton] at hf'
         tauto)
  have hn := matching_shortest (h.1 _ hf') (small _ hfOld)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw'
  rcases hw' with rfl | rfl
  · exact hn.1
  · exact hn.2

/-- Removing a shortest finite edge preserves the two noncrossing matchings. -/
theorem eraseOK {s t : ℝ} {e : Edge} {l m : List Edge}
    (ok : RowOK s (l ++ e :: m, t))
    (small : ∀ f ∈ en s (l ++ e :: m, t), |e.2-e.1| ≤ |f.2-f.1|) :
    RowOK s (l ++ m, t) := by
  obtain ⟨hen,hneut⟩ := survivingComparisons ok small
  refine ⟨hen, ?_⟩
  obtain ⟨pre,tail,hold,hnew⟩ := back_splice s l e m t
  let x := lastPrev s l
  let z := headVal m t
  have hA : GoodMatch (pre ++ (e.1,x) :: (z,e.2) :: tail) := by
    simpa [hold,x,z,List.append_assoc] using ok.2
  obtain ⟨hLeft,hRest⟩ := (goodSplice _ _ _).mp hA
  obtain ⟨hRight,hRemainder⟩ := (goodSplice _ _ _).mp hRest
  rw [hnew]
  change GoodMatch ((pre ++ [(z,x)]) ++ tail)
  rw [List.append_assoc]
  apply (goodSplice _ _ _).mpr
  refine ⟨?_,hRemainder⟩
  intro f hf
  have hL : Apart (e.1,x) f ∧ NC (e.1,x) f := hLeft f (by
    simp only [List.mem_append,List.mem_cons] at *
    tauto)
  have hR := hRight f hf
  have hm : f ∈ back s (l++m,t) := by
    rw [hnew]
    simp only [List.mem_append,List.mem_singleton] at *
    tauto
  have h₁ := hneut f.1 (backEnd hm (by simp))
  have h₂ := hneut f.2 (backEnd hm (by simp))
  refine ⟨⟨hR.1.1,hR.1.2.1,hL.1.2.2.1,hL.1.2.2.2⟩, ?_⟩
  have h₃ := hL.2
  have h₄ := hR.2
  simp only [NC] at h₃ h₄ ⊢
  omega

end
end Tao68
