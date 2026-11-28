import Tao68.MatchingCore

namespace Tao68
noncomputable section

private def fullCount (s : ℝ) (r : Row) : ℤ :=
  ((en s r).map rise).sum + ((back s r).map rise).sum

private theorem fullCount_erase {s t : ℝ} {e : Edge} {l m : List Edge}
    (ok : RowOK s (l ++ e :: m, t))
    (small : ∀ f ∈ en s (l ++ e :: m, t), |e.2-e.1| ≤ |f.2-f.1|) :
    fullCount s (l ++ e :: m, t) = fullCount s (l ++ m, t) := by
  obtain ⟨_,hneut⟩ := survivingComparisons ok small
  obtain ⟨pre,tail,hold,hnew⟩ := back_splice s l e m t
  let x := lastPrev s l
  let z := headVal m t
  have hA : GoodMatch (pre ++ (e.1,x) :: (z,e.2) :: tail) := by
    simpa [hold,x,z,List.append_assoc] using ok.2
  have hN := ((goodSplice _ _ _).mp hA).1 (z,e.2) (by simp)
  have hb : (z,x) ∈ back s (l++m,t) := by simp [hnew,x,z]
  have hx := hneut x (backEnd hb (by simp))
  have hz := hneut z (backEnd hb (by simp))
  have hX : cmp x e.1 = cmp x e.2 := by
    rw [cmp_antisymm x e.1,cmp_antisymm x e.2,hx]
  have hNC : cmp e.1 z + cmp x e.2 = cmp e.1 e.2 + cmp x z := hN.2
  have hs := cmp_antisymm e.1 e.2
  unfold fullCount
  rw [hold,hnew]
  simp only [en,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,rise]
  change _ + (_ + (cmp x e.1 + cmp e.2 z) + _) = _ + (_ + cmp x z + _)
  omega

private theorem fullCount_neg_two (s : ℝ) (r : Row) (ok : RowOK s r)
    (low : ∀ a ∈ verts r, s < a)
    (far : ∀ e ∈ r.1, |e.2-e.1| ≤ |s-r.2|) :
    fullCount s r = -2 := by
  classical
  match r with
  | ([],t) =>
    have ht := low t (last_mem_verts _)
    simp [fullCount,en,back,backs,rise,cmp,ht]
  | (a::es,t) =>
    have hex : (a::es).toFinset.Nonempty := ⟨a,by simp⟩
    obtain ⟨e,he,hle⟩ := (a::es).toFinset.exists_min_image (fun f : Edge => |f.2-f.1|) hex
    have he' := List.mem_toFinset.mp he
    obtain ⟨l,m,hlist,_⟩ := List.eq_append_cons_of_mem he'
    have hs : ∀ f ∈ en s (l++e::m,t), |e.2-e.1| ≤ |f.2-f.1| := by
      intro f hf
      change f ∈ (l++e::m) ++ [(t,s)] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hle _ (List.mem_toFinset.mpr (hlist.symm ▸ hf))
      · have heq : f = (t,s) := by simpa using hf
        subst f
        exact far _ he'
    have ok' : RowOK s (l++e::m,t) := hlist ▸ ok
    have heq : fullCount s (a::es,t) = fullCount s (l++m,t) := by
      rw [hlist]
      exact fullCount_erase ok' hs
    rw [heq]
    apply fullCount_neg_two _ _ (eraseOK ok' hs)
    · intro z hz
      exact low z (hlist.symm ▸ verts_erase_subset l e m t hz)
    · intro f hf
      apply far
      change f ∈ a :: es
      rw [hlist]
      simp only [List.mem_append,List.mem_cons] at *
      tauto
termination_by r.1.length
decreasing_by simp_all

theorem balance {s : ℝ} {r : Row} (ok : RowOK s r)
    (low : ∀ a ∈ verts r, s < a)
    (far : ∀ e ∈ r.1, |e.2-e.1| ≤ |s-r.2|) :
    rcount r + rcount (rr r) = 0 := by
  have h := fullCount_neg_two s r ok low far
  have ht := low r.2 (last_mem_verts _)
  have hlast : (rr r).2 ∈ verts r := by
    simpa using last_mem_verts (rr r)
  have ht' := low _ hlast
  unfold fullCount at h
  have hback : ((back s r).map rise).sum = ((en s (rr r)).map rise).sum := by
    rw [en_rr,List.map_reverse,List.sum_reverse]
  rw [hback] at h
  simp [en,rise,cmp,ht,ht'] at h
  unfold rcount
  omega

end
end Tao68
