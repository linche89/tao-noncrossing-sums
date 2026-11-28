import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The intrinsic gap parameter in Corollary 5. Only pairs within one row
are compared. When all three rows have at most one distinct height, the
minimum is defined to be zero. Attainment includes the absence of any
intermediate height in the attaining row, i.e. adjacency in height order. -/

namespace Tao68
noncomputable section

private def rowGaps (r : List ℝ) : Finset ℝ :=
  ((r.toFinset ×ˢ r.toFinset).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)

private def allGaps (a b c : List ℝ) := rowGaps a ∪ rowGaps b ∪ rowGaps c

def minRowGap (a b c : List ℝ) : ℝ :=
  if h : (allGaps a b c).Nonempty then (allGaps a b c).min' h else 0

private theorem mem_rowGaps {r : List ℝ} {g : ℝ} :
    g ∈ rowGaps r ↔ ∃ x ∈ r, ∃ y ∈ r, x < y ∧ y - x = g := by
  constructor
  · rintro hg
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    exact ⟨x,List.mem_toFinset.mp hx,y,List.mem_toFinset.mp hy,hlt,rfl⟩
  · rintro ⟨x,hx,y,hy,hlt,rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨(x,y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx,List.mem_toFinset.mpr hy⟩,hlt⟩,rfl⟩

private theorem mem_allGaps {a b c : List ℝ} {g : ℝ} :
    g ∈ allGaps a b c ↔ ∃ r ∈ [a,b,c], ∃ x ∈ r, ∃ y ∈ r, x < y ∧ y-x = g := by
  simp only [allGaps, Finset.mem_union, mem_rowGaps]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨a,by simp,h⟩
    · exact ⟨b,by simp,h⟩
    · exact ⟨c,by simp,h⟩
  · rintro ⟨r,hr,h⟩
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private theorem minRowGap_le_sub (a b c : List ℝ) {r : List ℝ} (hr : r ∈ [a,b,c])
    {x y : ℝ} (hx : x ∈ r) (hy : y ∈ r) (hlt : x < y) :
    minRowGap a b c ≤ y - x := by
  have hm := mem_allGaps.mpr ⟨r,hr,x,hx,y,hy,hlt,rfl⟩
  have hne : (allGaps a b c).Nonempty := ⟨_,hm⟩
  simpa [minRowGap,hne] using (allGaps a b c).min'_le _ hm

/-- Any pair of different heights in the same row is separated by the
canonical minimum gap, independent of parameter order. -/
theorem minRowGap_le_of_mem (a b c : List ℝ) {r : List ℝ} (hr : r ∈ [a,b,c])
    {x y : ℝ} (hx : x ∈ r) (hy : y ∈ r) (hne : x ≠ y) :
    minRowGap a b c ≤ |y-x| := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [abs_of_pos (sub_pos.mpr h)] using minRowGap_le_sub a b c hr hx hy h
  · rw [abs_of_neg (sub_neg.mpr h),neg_sub]
    exact minRowGap_le_sub a b c hr hy hx h

theorem minRowGap_pos_iff (a b c : List ℝ) :
    0 < minRowGap a b c ↔ ∃ r ∈ [a,b,c], ∃ x ∈ r, ∃ y ∈ r, x ≠ y := by
  by_cases h : (allGaps a b c).Nonempty
  · obtain ⟨r,hr,x,hx,y,hy,hlt,heq⟩ := mem_allGaps.mp ((allGaps a b c).min'_mem h)
    have hpos : 0 < minRowGap a b c := by
      rw [minRowGap, dif_pos h, ← heq]
      exact sub_pos.mpr hlt
    exact ⟨fun _ => ⟨r,hr,x,hx,y,hy,hlt.ne⟩,fun _ => hpos⟩
  · simp only [minRowGap,dif_neg h,lt_irrefl,false_iff]
    rintro ⟨r,hr,x,hx,y,hy,hne⟩
    apply h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨y-x,mem_allGaps.mpr ⟨r,hr,x,hx,y,hy,hlt,rfl⟩⟩
    · exact ⟨x-y,mem_allGaps.mpr ⟨r,hr,y,hy,x,hx,hlt,rfl⟩⟩

theorem minRowGap_nonneg (a b c : List ℝ) : 0 ≤ minRowGap a b c := by
  by_cases h : (allGaps a b c).Nonempty
  · obtain ⟨r,hr,x,hx,y,hy,hlt,_⟩ := mem_allGaps.mp ((allGaps a b c).min'_mem h)
    exact ((minRowGap_pos_iff _ _ _).mpr ⟨r,hr,x,hx,y,hy,hlt.ne⟩).le
  · simp [minRowGap,h]

/-- A positive minimum is achieved by two adjacent heights in sorted order. -/
theorem minRowGap_attained (a b c : List ℝ) (hpos : 0 < minRowGap a b c) :
    ∃ r ∈ [a,b,c], ∃ x ∈ r, ∃ y ∈ r, x < y ∧ minRowGap a b c = y-x ∧
      ¬∃ z ∈ r, x < z ∧ z < y := by
  have h : (allGaps a b c).Nonempty := by
    by_contra hn
    simp [minRowGap,hn] at hpos
  obtain ⟨r,hr,x,hx,y,hy,hlt,heq⟩ := mem_allGaps.mp ((allGaps a b c).min'_mem h)
  have he : minRowGap a b c = y-x := by simpa [minRowGap,h] using heq.symm
  refine ⟨r,hr,x,hx,y,hy,hlt,he,?_⟩
  rintro ⟨z,hz,hxz,hzy⟩
  have := minRowGap_le_sub a b c hr hx hz hxz
  linarith

end
end Tao68
