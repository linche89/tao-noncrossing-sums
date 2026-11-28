import Tao68.Row
import Tao68.Box
import Tao68.MatchingBase

/-! A literal extended endpoint is either a real value or Tao's lower sentinel.
The comparison of two lower sentinels is undefined in the two-row hypothesis;
we assign zero so that nonvanishing explicitly excludes that corner. -/

namespace Tao68
noncomputable section

abbrev MarkedEdge := Option ℝ × Option ℝ
def markEdge (e : Edge) : MarkedEdge := (some e.1, some e.2)
def marked (r : Row) : List MarkedEdge := r.1.map markEdge ++ [(some r.2, none)]

def compareMarked : Option ℝ → Option ℝ → ℤ
  | none, none => 0
  | none, some _ => -1
  | some _, none => 1
  | some x, some y => cmp x y

def sumSign : Option ℝ → Option ℝ → Option ℝ → ℤ
  | some x, some y, some z => cmp (x + (y + z)) 0
  | _, _, _ => -1

def TaoPair (e f : MarkedEdge) : Prop :=
  (∀ x ∈ [e.1, e.2], ∀ y ∈ [f.1, f.2], compareMarked x y ≠ 0) ∧
  compareMarked e.1 f.1 + compareMarked e.2 f.2 =
    compareMarked e.1 f.2 + compareMarked e.2 f.1

def TaoCube (e f g : MarkedEdge) : Prop :=
  (∀ x ∈ [e.1, e.2], ∀ y ∈ [f.1, f.2], ∀ z ∈ [g.1, g.2],
     sumSign x y z ≠ 0) ∧
  sumSign e.1 f.1 g.1 + sumSign e.1 f.2 g.2 +
    sumSign e.2 f.1 g.2 + sumSign e.2 f.2 g.1 =
  sumSign e.1 f.1 g.2 + sumSign e.1 f.2 g.1 +
    sumSign e.2 f.1 g.1 + sumSign e.2 f.2 g.2

structure TaoRow (r : Row) : Prop where
  nodup : (verts r).Nodup
  first : (marked r).Pairwise TaoPair
  second : (marked (rr r)).Pairwise TaoPair

def MarkedBoxes (a b c : Row) : Prop :=
  ∀ e ∈ marked a, ∀ f ∈ marked b, ∀ g ∈ marked c, TaoCube e f g

structure TaoBoxes (a b c : Row) : Prop where
  first : MarkedBoxes a b c
  second : MarkedBoxes (rr a) (rr b) (rr c)

/-- A concrete real representative of the lower sentinel. -/
def lowered (M : ℝ) := -(3*M+1)
def replaceEnd (M : ℝ) (x : Option ℝ) := x.getD (lowered M)
def replaceEdge (M : ℝ) (e : MarkedEdge) : Edge :=
  (replaceEnd M e.1, replaceEnd M e.2)
def within (M : ℝ) : Option ℝ → Prop
  | none => True
  | some x => |x| ≤ M
def boundedEdge (M : ℝ) (e : MarkedEdge) := within M e.1 ∧ within M e.2

theorem replace_marked (M : ℝ) (r : Row) :
    (marked r).map (replaceEdge M) = en (lowered M) r := by
  simp [marked, en, List.map_map, Function.comp_def, replaceEdge, replaceEnd, markEdge]

theorem marked_bounded {M : ℝ} {r : Row} (hr : ∀ x ∈ verts r, |x| ≤ M)
    {e : MarkedEdge} (he : e ∈ marked r) : boundedEdge M e := by
  simp only [marked, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨d, hd, rfl⟩ | rfl
  · exact ⟨hr _ (fst_mem_verts_of_mem r hd), hr _ (snd_mem_verts_of_mem r hd)⟩
  · exact ⟨hr _ (last_mem_verts r), trivial⟩

private theorem inside_upper {M : ℝ} {x : Option ℝ} (hM : 0 ≤ M)
    (hx : within M x) : replaceEnd M x ≤ M := by
  cases x with
  | none => change -(3*M+1) ≤ M; linarith
  | some v => exact (abs_le.mp hx).2

private theorem below {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) : lowered M < x := by
  have h := (abs_le.mp hx).1
  unfold lowered
  linarith

theorem replace_compare {M : ℝ} {x y : Option ℝ} (hM : 0 ≤ M)
    (hx : within M x) (hy : within M y) :
    cmp (replaceEnd M x) (replaceEnd M y) = compareMarked x y := by
  cases x with
  | none =>
    cases y with
    | none => simp [cmp, compareMarked, replaceEnd]
    | some v => simp [cmp, compareMarked, replaceEnd, below hM hy]
  | some u =>
    cases y with
    | none => simp [cmp, compareMarked, replaceEnd, below hM hx, not_lt_of_gt (below hM hx)]
    | some v => rfl

private theorem sign_as_pos {x : ℝ} (hx : cmp x 0 ≠ 0) : cmp x 0 = 2 * pos x - 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [cmp, pos, h, not_lt_of_gt h]
  · subst x; simp [cmp] at hx
  · simp [cmp, pos, h, not_lt_of_gt h]

theorem replace_sumSign {M : ℝ} {x y z : Option ℝ} (hM : 0 ≤ M)
    (hx : within M x) (hy : within M y) (hz : within M z) (hn : sumSign x y z ≠ 0) :
    sumSign x y z = 2 * h3 (replaceEnd M x) (replaceEnd M y) (replaceEnd M z) - 1 := by
  have ux := inside_upper hM hx
  have uy := inside_upper hM hy
  have uz := inside_upper hM hz
  cases x with
  | none =>
    have h : ¬ 0 < lowered M + (replaceEnd M y + replaceEnd M z) := by
      unfold lowered; linarith
    change (-1:ℤ) = 2 * (if 0 < lowered M + (replaceEnd M y + replaceEnd M z) then 1 else 0) - 1
    rw [if_neg h]
    decide
  | some a =>
    cases y with
    | none =>
      have h : ¬ 0 < a + (lowered M + replaceEnd M z) := by
        change a ≤ M at ux
        unfold lowered; linarith
      change (-1:ℤ) = 2 * (if 0 < a + (lowered M + replaceEnd M z) then 1 else 0) - 1
      rw [if_neg h]
      decide
    | some b =>
      cases z with
      | none =>
        have h : ¬ 0 < a + (b + lowered M) := by
          change a ≤ M at ux
          change b ≤ M at uy
          unfold lowered; linarith
        change (-1:ℤ) = 2 * (if 0 < a + (b + lowered M) then 1 else 0) - 1
        rw [if_neg h]
        decide
      | some c => exact sign_as_pos hn

theorem TaoPair.replace {M : ℝ} (hM : 0 ≤ M) {e f : MarkedEdge}
    (he : boundedEdge M e) (hf : boundedEdge M f) (h : TaoPair e f) :
    Apart (replaceEdge M e) (replaceEdge M f) ∧ NC (replaceEdge M e) (replaceEdge M f) := by
  obtain ⟨hne,hc⟩ := h
  have neq {x y : Option ℝ} (hx : x ∈ [e.1,e.2]) (hy : y ∈ [f.1,f.2])
      (wx : within M x) (wy : within M y) : replaceEnd M x ≠ replaceEnd M y := by
    intro hxy
    have t := hne x hx y hy
    rw [← replace_compare hM wx wy, hxy] at t
    simp [cmp] at t
  constructor
  · exact ⟨neq (by simp) (by simp) he.1 hf.1, neq (by simp) (by simp) he.1 hf.2,
           neq (by simp) (by simp) he.2 hf.1, neq (by simp) (by simp) he.2 hf.2⟩
  · simpa only [NC, replaceEdge, replace_compare hM he.1 hf.1,
      replace_compare hM he.1 hf.2, replace_compare hM he.2 hf.1,
      replace_compare hM he.2 hf.2] using hc

theorem TaoCube.replace {M : ℝ} (hM : 0 ≤ M) {e f g : MarkedEdge}
    (he : boundedEdge M e) (hf : boundedEdge M f) (hg : boundedEdge M g)
    (h : TaoCube e f g) : box (replaceEdge M e) (replaceEdge M f) (replaceEdge M g) := by
  obtain ⟨nz,eqn⟩ := h
  have h000 := replace_sumSign hM he.1 hf.1 hg.1 (nz _ (by simp) _ (by simp) _ (by simp))
  have h001 := replace_sumSign hM he.1 hf.1 hg.2 (nz _ (by simp) _ (by simp) _ (by simp))
  have h010 := replace_sumSign hM he.1 hf.2 hg.1 (nz _ (by simp) _ (by simp) _ (by simp))
  have h011 := replace_sumSign hM he.1 hf.2 hg.2 (nz _ (by simp) _ (by simp) _ (by simp))
  have h100 := replace_sumSign hM he.2 hf.1 hg.1 (nz _ (by simp) _ (by simp) _ (by simp))
  have h101 := replace_sumSign hM he.2 hf.1 hg.2 (nz _ (by simp) _ (by simp) _ (by simp))
  have h110 := replace_sumSign hM he.2 hf.2 hg.1 (nz _ (by simp) _ (by simp) _ (by simp))
  have h111 := replace_sumSign hM he.2 hf.2 hg.2 (nz _ (by simp) _ (by simp) _ (by simp))
  rw [h000, h001, h010, h011, h100, h101, h110, h111] at eqn
  simp only [box, face, replaceEdge]
  omega

end
end Tao68
