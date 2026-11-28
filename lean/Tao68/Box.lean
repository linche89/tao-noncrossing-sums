import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The sign box in Tao's Conjecture 6.8, and its shortest-edge criterion.
The local results apply to real corners (including a finite representative
of the lower sentinel).  The open/closed endpoints in the proof allow a
zero corner as well, although Tao's hypotheses exclude all finite zeros. -/

namespace Tao68

noncomputable section

def pos (s : ℝ) : ℤ := if 0 < s then 1 else 0

def h3 (x y z : ℝ) : ℤ := pos (x + (y + z))

def face (x : ℝ) (f g : ℝ × ℝ) : ℤ :=
  h3 x f.1 g.1 - h3 x f.1 g.2 - h3 x f.2 g.1 + h3 x f.2 g.2

def box (e f g : ℝ × ℝ) : Prop := face e.1 f g = face e.2 f g

def ShortNeutral (e f g : ℝ × ℝ) : Prop :=
  ∀ y ∈ [f.1, f.2], ∀ z ∈ [g.1, g.2], h3 e.1 y z = h3 e.2 y z

theorem box_swap12 {e f g : ℝ × ℝ} : box e f g ↔ box f e g := by
  unfold box face h3
  simp only [add_left_comm, add_comm]
  omega

theorem box_swap23 {e f g : ℝ × ℝ} : box e f g ↔ box e g f := by
  unfold box face h3
  simp only [add_left_comm, add_comm]
  omega

theorem neutral_face {x y : ℝ} {f g : ℝ × ℝ}
    (hn : ShortNeutral (x, y) f g) : face x f g = face y f g := by
  unfold face
  rw [hn f.1 (by simp) g.1 (by simp), hn f.1 (by simp) g.2 (by simp),
      hn f.2 (by simp) g.1 (by simp), hn f.2 (by simp) g.2 (by simp)]

theorem box_bridge {x u v z : ℝ} {f g : ℝ × ℝ} (hxu : box (x, u) f g)
    (huv : ShortNeutral (u, v) f g) (hvz : box (v, z) f g) : box (x, z) f g :=
  hxu.trans ((neutral_face huv).trans hvz)

private def inc (u v s : ℝ) : ℤ := pos (v + s) - pos (u + s)

private lemma inc_alternatives {u v : ℝ} (huv : u ≤ v) (s : ℝ) :
    inc u v s = 0 ∨ (inc u v s = 1 ∧ 0 < v + s ∧ u + s ≤ 0) := by
  unfold inc pos
  split_ifs <;> simp_all
  linarith

private lemma no_double_jump {u v s t : ℝ} (huv : u ≤ v)
    (hst : v-u ≤ |s-t|) (hs : inc u v s = 1) (ht : inc u v t = 1) : False := by
  rcases inc_alternatives huv s with h | ⟨_, hs₁, hs₂⟩
  · omega
  rcases inc_alternatives huv t with h | ⟨_, ht₁, ht₂⟩
  · omega
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hst
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst
    linarith

private theorem shortest_increasing {u v : ℝ} {f g : ℝ × ℝ} (huv : u ≤ v)
    (hb : box (u, v) f g) (hf : v-u ≤ |f.2-f.1|) (hg : v-u ≤ |g.2-g.1|) :
    ShortNeutral (u, v) f g := by
  have hsum :
      inc u v (f.1+g.1) + inc u v (f.2+g.2) =
      inc u v (f.1+g.2) + inc u v (f.2+g.1) := by
    change face u f g = face v f g at hb
    unfold inc face h3 at *
    omega
  have row (z : ℝ) :
      ¬(inc u v (f.1+z) = 1 ∧ inc u v (f.2+z) = 1) := by
    rintro ⟨h₁,h₂⟩
    exact no_double_jump huv (by simpa using hf) h₂ h₁
  have col (y : ℝ) :
      ¬(inc u v (y+g.1) = 1 ∧ inc u v (y+g.2) = 1) := by
    rintro ⟨h₁,h₂⟩
    exact no_double_jump huv (by simpa using hg) h₂ h₁
  have h00 := inc_alternatives huv (f.1+g.1)
  have h01 := inc_alternatives huv (f.1+g.2)
  have h10 := inc_alternatives huv (f.2+g.1)
  have h11 := inc_alternatives huv (f.2+g.2)
  have hr₁ := row g.1
  have hr₂ := row g.2
  have hc₁ := col f.1
  have hc₂ := col f.2
  have hz : inc u v (f.1+g.1) = 0 ∧ inc u v (f.1+g.2) = 0 ∧
            inc u v (f.2+g.1) = 0 ∧ inc u v (f.2+g.2) = 0 := by
    omega
  intro y hy z hz'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz'
  obtain ⟨hz00,hz01,hz10,hz11⟩ := hz
  unfold inc at hz00 hz01 hz10 hz11
  change pos (u + (y+z)) = pos (v + (y+z))
  rcases hy with rfl | rfl <;> rcases hz' with rfl | rfl <;> omega

theorem shortest_neutral {e f g : ℝ × ℝ} (hb : box e f g)
    (hf : |e.2-e.1| ≤ |f.2-f.1|) (hg : |e.2-e.1| ≤ |g.2-g.1|) :
    ShortNeutral e f g := by
  rcases e with ⟨u,v⟩
  change |v-u| ≤ |f.2-f.1| at hf
  change |v-u| ≤ |g.2-g.1| at hg
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hf hg
    exact shortest_increasing h hb hf hg
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hf hg
    have hb' : box (v,u) f g := hb.symm
    have hn := shortest_increasing h hb' hf hg
    intro y hy z hz
    exact (hn y hy z hz).symm

end
end Tao68
