import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Tao68

noncomputable section

/-- The sign of the difference, also used for comparisons with a finite sentinel. -/
def cmp (a b : ℝ) : ℤ := if a < b then -1 else if b < a then 1 else 0

def NC (e f : ℝ × ℝ) : Prop :=
  cmp e.1 f.1 + cmp e.2 f.2 = cmp e.1 f.2 + cmp e.2 f.1

def Apart (e f : ℝ × ℝ) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def GoodMatch (es : List (ℝ × ℝ)) : Prop :=
  es.Pairwise (fun e f => Apart e f ∧ NC e f)

def rise (e : ℝ × ℝ) : ℤ := cmp e.2 e.1

theorem cmp_antisymm (a b : ℝ) : cmp a b = -cmp b a := by
  rcases lt_trichotomy a b with h | h | h
  · simp [cmp, h, not_lt_of_gt h]
  · simp [cmp, h]
  · simp [cmp, h, not_lt_of_gt h]

theorem apart_symm {e f : ℝ × ℝ} (h : Apart e f) : Apart f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem nc_symm {e f : ℝ × ℝ} (h : NC e f) : NC f e := by
  unfold NC at *
  rw [cmp_antisymm f.1 e.1, cmp_antisymm f.1 e.2,
      cmp_antisymm f.2 e.1, cmp_antisymm f.2 e.2]
  omega

theorem goodPair_symm {e f : ℝ × ℝ} (h : Apart e f ∧ NC e f) : Apart f e ∧ NC f e :=
  ⟨apart_symm h.1, nc_symm h.2⟩

theorem goodMatch_reverse {es : List (ℝ × ℝ)} :
    GoodMatch es.reverse ↔ GoodMatch es := by
  simp only [GoodMatch, List.pairwise_reverse]
  exact ⟨fun h => h.imp (fun r => goodPair_symm r),
         fun h => h.imp (fun r => goodPair_symm r)⟩

/-- Whether a height lies strictly between the ends in numerical height order. -/
def insideEdge (e : ℝ × ℝ) (w : ℝ) : Prop :=
  min e.1 e.2 < w ∧ w < max e.1 e.2

private theorem ordered_cmp_difference {u v w : ℝ} (huv : u ≤ v)
    (hu : u ≠ w) (hv : v ≠ w) :
    cmp v w - cmp u w = if u < w ∧ w < v then 2 else 0 := by
  rcases lt_or_gt_of_ne hu with hl | hl
  · rcases lt_or_gt_of_ne hv with hr | hr
    · simp [cmp, hl, hr, not_lt_of_gt hr]
    · simp [cmp, hl, hr, not_lt_of_gt hr]
  · have hr := lt_of_lt_of_le hl huv
    simp [cmp, hl, hr, not_lt_of_gt hl, not_lt_of_gt hr]

private theorem ordered_nc {u v a b : ℝ} (ho : u ≤ v)
    (ha : u ≠ a ∧ v ≠ a) (hb : u ≠ b ∧ v ≠ b) :
    NC (u,v) (a,b) ↔ ((u < a ∧ a < v) ↔ (u < b ∧ b < v)) := by
  have rearrange : NC (u,v) (a,b) ↔ cmp v a - cmp u a = cmp v b - cmp u b := by
    unfold NC
    dsimp
    omega
  rw [rearrange, ordered_cmp_difference ho ha.1 ha.2, ordered_cmp_difference ho hb.1 hb.2]
  by_cases h₁ : u < a ∧ a < v <;> by_cases h₂ : u < b ∧ b < v <;> simp [h₁,h₂]

/-- For disjoint endpoints the pairwise mixed comparison condition is precisely
noninterlacing: both ends of the second pair are on the same side of the first chord. -/
theorem nc_iff_noninterlacing {e f : ℝ × ℝ} (h : Apart e f) :
    NC e f ↔ (insideEdge e f.1 ↔ insideEdge e f.2) := by
  obtain ⟨u,v⟩ := e
  obtain ⟨a,b⟩ := f
  obtain ⟨hua,hub,hva,hvb⟩ := h
  rcases le_total u v with h | h
  · simpa [insideEdge, min_eq_left h, max_eq_right h] using
      (ordered_nc h ⟨hua,hva⟩ ⟨hub,hvb⟩)
  · have rev : NC (u,v) (a,b) ↔ NC (v,u) (a,b) := by
      unfold NC
      dsimp
      omega
    rw [rev]
    simpa [insideEdge, min_eq_right h, max_eq_left h] using
      (ordered_nc h ⟨hva,hua⟩ ⟨hvb,hub⟩)

/-- The endpoints of a disjoint comparison edge whose comparison changes are
strictly interior to the ordered interval. -/
private theorem between_of_diff {u v w : ℝ} (huv : u ≤ v)
    (hu : u ≠ w) (hv : v ≠ w) (hd : cmp u w ≠ cmp v w) : u < w ∧ w < v := by
  constructor
  · by_contra! h
    have hwu : w < u := lt_of_le_of_ne h hu.symm
    have hwv : w < v := lt_of_lt_of_le hwu huv
    exact hd (by simp [cmp, hwu, hwv, not_lt_of_gt hwu, not_lt_of_gt hwv])
  · by_contra! h
    have hvw : v < w := lt_of_le_of_ne h hv
    have huw : u < w := lt_of_le_of_lt huv hvw
    exact hd (by simp [cmp, huw, hvw])

/-- Noncrossing plus length minimality gives identical comparisons at either
endpoint of the other edge. -/
theorem matching_shortest {e f : ℝ × ℝ}
    (h : Apart e f ∧ NC e f) (hlen : |e.2 - e.1| ≤ |f.2 - f.1|) :
    cmp e.1 f.1 = cmp e.2 f.1 ∧ cmp e.1 f.2 = cmp e.2 f.2 := by
  obtain ⟨⟨hua, hub, hva, hvb⟩, heq⟩ := h
  unfold NC at heq
  by_cases ha : cmp e.1 f.1 = cmp e.2 f.1
  · exact ⟨ha, by omega⟩
  have hb : cmp e.1 f.2 ≠ cmp e.2 f.2 := by omega
  exfalso
  rcases le_total e.1 e.2 with huv | hvu
  · obtain ⟨ha₁, ha₂⟩ := between_of_diff huv hua hva ha
    obtain ⟨hb₁, hb₂⟩ := between_of_diff huv hub hvb hb
    have he := abs_lt.mpr (show -(e.2-e.1) < f.2-f.1 ∧ f.2-f.1 < e.2-e.1 by
      constructor <;> linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hlen
    linarith
  · obtain ⟨ha₁, ha₂⟩ := between_of_diff hvu hva hua (Ne.symm ha)
    obtain ⟨hb₁, hb₂⟩ := between_of_diff hvu hvb hub (Ne.symm hb)
    have he := abs_lt.mpr (show -(e.1-e.2) < f.2-f.1 ∧ f.2-f.1 < e.1-e.2 by
      constructor <;> linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hvu)] at hlen
    linarith

end
end Tao68
