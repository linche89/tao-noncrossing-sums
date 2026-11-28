import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace Tao68

noncomputable section

abbrev Edge := ℝ × ℝ
abbrev Row := List Edge × ℝ

/-- The finite vertices before the unpaired terminal vertex. -/
def vals : List Edge → List ℝ
  | [] => []
  | (a,b) :: es => a :: b :: vals es

def verts (r : Row) : List ℝ := vals r.1 ++ [r.2]
def en (s : ℝ) (r : Row) : List Edge := r.1 ++ [(r.2,s)]

def alt (r : Row) : ℝ := (r.1.map (fun e => e.1-e.2)).sum + r.2

def snoc (r : Row) (b a : ℝ) : Row := (r.1 ++ [(r.2,b)],a)
def revPairs : List Edge → ℝ → Row
  | [], t => ([],t)
  | (a,b) :: es, t => snoc (revPairs es t) b a
def rr (r : Row) : Row := revPairs r.1 r.2

def backs (s : ℝ) : List Edge → ℝ → List Edge
  | [], t => [(t,s)]
  | (a,b) :: es, t => (a,s) :: backs b es t
def back (s : ℝ) (r : Row) : List Edge := backs s r.1 r.2

def lastPrev (s : ℝ) : List Edge → ℝ
  | [] => s
  | (_,b) :: es => lastPrev b es

def headVal : List Edge → ℝ → ℝ
  | [], t => t
  | (a,_) :: _, _ => a

@[simp] theorem vals_append (l m : List Edge) : vals (l ++ m) = vals l ++ vals m := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [vals, ih]

@[simp] theorem last_mem_verts (r : Row) : r.2 ∈ verts r := by simp [verts]

private theorem endsInVals (l : List Edge) {e : Edge} (h : e ∈ l) :
    e.1 ∈ vals l ∧ e.2 ∈ vals l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [vals]
    · obtain ⟨h₁, h₂⟩ := ih h
      simp [vals, h₁, h₂]

theorem fst_mem_verts_of_mem (r : Row) {e : Edge} (he : e ∈ r.1) :
    e.1 ∈ verts r := List.mem_append_left _ (endsInVals _ he).1

theorem snd_mem_verts_of_mem (r : Row) {e : Edge} (he : e ∈ r.1) :
    e.2 ∈ verts r := List.mem_append_left _ (endsInVals _ he).2

private theorem vals_has_edge (l : List Edge) {y : ℝ} (h : y ∈ vals l) :
    ∃ e ∈ l, y ∈ [e.1,e.2] := by
  induction l with
  | nil => simp [vals] at h
  | cons a l ih =>
    simp only [vals, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨a, by simp, by simp [h]⟩
    · exact ⟨a, by simp, by simp [h]⟩
    · obtain ⟨e,he,hy⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ he, hy⟩

theorem endpoints_en (s : ℝ) (r : Row) (y : ℝ) :
    (∃ e ∈ en s r, y ∈ [e.1,e.2]) ↔ y ∈ s :: verts r := by
  constructor
  · rintro ⟨e, he, hy⟩
    simp [en] at he
    rcases he with he | rfl
    · simp at hy
      rcases hy with rfl | rfl
      · exact List.mem_cons_of_mem _ (fst_mem_verts_of_mem r he)
      · exact List.mem_cons_of_mem _ (snd_mem_verts_of_mem r he)
    · simp at hy
      rcases hy with rfl | rfl
      · exact List.mem_cons_of_mem _ (last_mem_verts _)
      · simp
  · intro hy
    simp [verts] at hy
    rcases hy with h | hy | h
    · exact ⟨(r.2,s), by simp [en], by simp [h]⟩
    · obtain ⟨e, he, h⟩ := vals_has_edge _ hy
      exact ⟨e, List.mem_append_left _ he, h⟩
    · exact ⟨(r.2,s), by simp [en], by simp [h]⟩

theorem verts_snoc (r : Row) (b a : ℝ) : verts (snoc r b a) = verts r ++ [b,a] := by
  simp [verts, snoc, vals, List.append_assoc]

private theorem verts_revPairs (l : List Edge) (t : ℝ) :
    verts (revPairs l t) = (verts (l,t)).reverse := by
  induction l with
  | nil => simp [revPairs, verts, vals]
  | cons e l ih =>
    rw [revPairs, verts_snoc, ih]
    simp [verts, vals, List.reverse_cons, List.append_assoc]

@[simp] theorem verts_rr (r : Row) : verts (rr r) = (verts r).reverse :=
  verts_revPairs r.1 r.2

private theorem row_ext_aux (l : List Edge) (t : ℝ) (m : List Edge) (z : ℝ)
    (h : verts (l,t) = verts (m,z)) : (l,t) = (m,z) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simpa [verts, vals] using h
    | cons e m => simp [verts, vals] at h
  | cons e l ih =>
    cases m with
    | nil => simp [verts, vals] at h
    | cons f m =>
      simp only [verts, vals, List.cons_append, List.cons.injEq] at h
      obtain ⟨h₁,h₂,h₃⟩ := h
      have he : e = f := Prod.ext h₁ h₂
      have hr := ih m h₃
      cases he
      cases hr
      rfl

theorem verts_injective : Function.Injective verts := fun ⟨l,t⟩ ⟨m,z⟩ => row_ext_aux l t m z

@[simp] theorem rr_rr (r : Row) : rr (rr r) = r := by
  apply verts_injective
  simp

private theorem length_revPairs (l : List Edge) (t : ℝ) :
    (revPairs l t).1.length = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [revPairs, snoc, ih]

@[simp] theorem length_rr (r : Row) : (rr r).1.length = r.1.length := length_revPairs r.1 r.2

theorem alt_snoc (r : Row) (b a : ℝ) : alt (snoc r b a) = alt r - b + a := by
  simp [alt, snoc]
  ring

private theorem alt_revPairs (l : List Edge) (t : ℝ) :
    alt (revPairs l t) = alt (l,t) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [revPairs, alt_snoc, ih]
    simp [alt]
    ring

@[simp] theorem alt_rr (r : Row) : alt (rr r) = alt r := alt_revPairs r.1 r.2

theorem alt_erase (l : List Edge) (e : Edge) (m : List Edge) (t : ℝ) :
    alt (l++m,t) - alt (l++e::m,t) = e.2 - e.1 := by
  simp [alt]

private theorem en_revPairs (s : ℝ) (l : List Edge) (t : ℝ) :
    en s (revPairs l t) = (backs s l t).reverse := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    rw [backs, List.reverse_cons, ← ih]
    simp [revPairs, snoc, en, List.append_assoc]

theorem en_rr (s : ℝ) (r : Row) : en s (rr r) = (back s r).reverse :=
  en_revPairs s r.1 r.2

theorem back_splice (s : ℝ) (l : List Edge) (e : Edge) (m : List Edge) (t : ℝ) :
    ∃ pre tail : List Edge,
      back s (l++e::m,t) = pre ++ [(e.1,lastPrev s l), (headVal m t,e.2)] ++ tail ∧
      back s (l++m,t) = pre ++ [(headVal m t,lastPrev s l)] ++ tail := by
  unfold back
  induction l generalizing s with
  | nil =>
    cases m with
    | nil => exact ⟨[],[],rfl,rfl⟩
    | cons f m => exact ⟨[],backs f.2 m t,rfl,rfl⟩
  | cons f l ih =>
    obtain ⟨pre,tail,h₁,h₂⟩ := ih f.2
    exact ⟨(f.1,s)::pre, tail, congrArg (List.cons _) h₁, congrArg (List.cons _) h₂⟩

theorem verts_erase_sublist (l : List Edge) (e : Edge) (m : List Edge) (t : ℝ) :
    (verts (l++m,t)).Sublist (verts (l++e::m,t)) := by
  induction l with
  | nil => exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))
  | cons f l ih => exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ ih)

theorem verts_erase_subset (l : List Edge) (e : Edge) (m : List Edge) (t : ℝ) :
    verts (l++m,t) ⊆ verts (l++e::m,t) := (verts_erase_sublist l e m t).subset

private theorem head_mem_verts (m : List Edge) (t : ℝ) : headVal m t ∈ verts (m,t) := by
  cases m <;> simp [headVal,verts,vals]

theorem splice_four_sublist (s : ℝ) (l : List Edge) (e : Edge) (m : List Edge) (t : ℝ) :
    [lastPrev s l,e.1,e.2,headVal m t].Sublist (s :: verts (l++e::m,t)) := by
  induction l generalizing s with
  | nil =>
    exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
      (List.singleton_sublist.mpr (head_mem_verts m t))))
  | cons f l ih =>
    exact List.Sublist.cons _ (List.Sublist.cons _ (ih f.2))

theorem verts_splice_nodup (s : ℝ) (l : List Edge) (e : Edge) (m : List Edge) (t : ℝ)
    (h : (s :: verts (l++e::m,t)).Nodup) :
    [lastPrev s l,e.1,e.2,headVal m t].Nodup :=
  h.sublist (splice_four_sublist s l e m t)

end

end Tao68
