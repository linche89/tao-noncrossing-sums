import Tao68.Row
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The input rows in their original parameter order. Mathematical position
one is Lean list index zero. The edge index, including the initial ray,
agrees with Tao's zero-based edge index. -/

namespace Tao68
noncomputable section

private def packPath : List ℝ → Row
  | [] => ([], 0)
  | [a] => ([], a)
  | a :: b :: xs => ((a,b) :: (packPath xs).1, (packPath xs).2)

private theorem verts_packPath : ∀ (xs : List ℝ), xs.length % 2 = 1 →
    verts (packPath xs) = xs
  | [], h => by simp at h
  | [_], _ => rfl
  | a::b::xs, h => by
    have ht : xs.length % 2 = 1 := by simp only [List.length_cons] at h; omega
    exact congrArg (fun tail => a::b::tail) (verts_packPath xs ht)

/-- Deterministically group positions (1,2), (3,4), ... and retain the last
vertex separately. The proof guarantees that the terminal vertex exists. -/
def rowOfPath (xs : List ℝ) (_ : xs.length % 2 = 1) : Row := packPath xs

@[simp] theorem verts_rowOfPath (xs : List ℝ) (h : xs.length % 2 = 1) :
    verts (rowOfPath xs h) = xs := verts_packPath xs h

theorem row_of_odd_vertices (xs : List ℝ) (h : xs.length % 2 = 1) :
    ∃ r : Row, verts r = xs := ⟨rowOfPath xs h, verts_rowOfPath xs h⟩

/-- The objective as a sum over the original positions. -/
def indexedAlt (xs : List ℝ) : ℝ :=
  ∑ j ∈ Finset.range xs.length, (-1 : ℝ)^j * xs.getD j 0

theorem alternatingSum_eq_indexedAlt (xs : List ℝ) :
    xs.alternatingSum = indexedAlt xs := by
  induction xs with
  | nil => simp [indexedAlt]
  | cons a xs ih =>
    rw [List.alternatingSum_cons, ih]
    unfold indexedAlt
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib,
      pow_zero, one_mul]
    change a - _ = -_ + a
    ring

theorem alternatingSum_verts (r : Row) : (verts r).alternatingSum = alt r := by
  obtain ⟨es,t⟩ := r
  induction es with
  | nil => simp [verts, vals, alt]
  | cons e es ih =>
    change (e.1 :: e.2 :: verts (es,t)).alternatingSum = _
    rw [List.alternatingSum_cons, List.alternatingSum_cons, ih]
    simp [alt]
    ring

@[simp] theorem alt_rowOfPath (xs : List ℝ) (h : xs.length % 2 = 1) :
    alt (rowOfPath xs h) = indexedAlt xs := by
  rw [← alternatingSum_verts, verts_rowOfPath, alternatingSum_eq_indexedAlt]

/-- Consecutive disjoint pairs, read left to right. -/
def consecutivePairs {α : Type*} : List α → List (α × α)
  | a::b::xs => (a,b)::consecutivePairs xs
  | _ => []

theorem consecutivePairs_map {α β : Type*} (f : α → β) :
    ∀ xs : List α, consecutivePairs (xs.map f) =
      (consecutivePairs xs).map (fun e => (f e.1, f e.2))
  | [] => rfl
  | [_] => rfl
  | a::b::xs => congrArg (List.cons (f a,f b)) (consecutivePairs_map f xs)

/-- A vertex of the padded row. Values used in the statement have
positions between zero and list length plus one, inclusive. -/
def pathVertex {α : Type*} (s : α) (xs : List α) (j : ℕ) : α := (s::xs).getD j s

def pathEdge {α : Type*} (s : α) (xs : List α) (p : ℕ) : α × α :=
  (pathVertex s xs p, pathVertex s xs (p+1))

/-- The true color corresponds to original odd edge indices. All edges have
their original orientation (parameter increasing). -/
def paramEdges {α : Type*} (s : α) (xs : List α) (color : Bool) : List (α × α) :=
  if color then consecutivePairs (xs ++ [s]) else consecutivePairs (s::xs)

theorem paramEdges_map {α β : Type*} (f : α → β) (s : α) (xs : List α) (c : Bool) :
    paramEdges (f s) (xs.map f) c =
      (paramEdges s xs c).map (fun e => (f e.1,f e.2)) := by
  cases c <;> simp [paramEdges, ← consecutivePairs_map]

private theorem consecutivePairs_indices {α : Type*} (s : α) :
    ∀ xs : List α, consecutivePairs xs =
      (List.range (xs.length / 2)).map (fun j => (xs.getD (2*j) s, xs.getD (2*j+1) s))
  | [] => by simp [consecutivePairs]
  | [a] => by
    change [] = (List.range (1 / 2)).map _
    rw [show 1 / 2 = (0 : ℕ) by decide]
    rfl
  | a::b::xs => by
    have hl : (a::b::xs).length / 2 = xs.length / 2 + 1 := by
      simp only [List.length_cons]; omega
    rw [hl, List.range_succ_eq_map, List.map_cons, List.map_map, consecutivePairs,
      consecutivePairs_indices s xs]
    congr 1

private theorem getD_snoc_default {α : Type*} (s : α) (xs : List α) (j : ℕ) :
    (xs++[s]).getD j s = xs.getD j s := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons a xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem paramEdges_indices {α : Type*} (s : α) (xs : List α) (c : Bool) :
    paramEdges s xs c =
      (List.range ((xs.length+1)/2)).map (fun j => pathEdge s xs (2*j + c.toNat)) := by
  cases c with
  | false =>
    change consecutivePairs (s::xs) = _
    rw [consecutivePairs_indices]
    rfl
  | true =>
    change consecutivePairs (xs++[s]) = _
    rw [consecutivePairs_indices s]
    simp only [List.length_append, List.length_singleton, getD_snoc_default]
    rfl

/-- The odd matching used by the elimination algorithm is read in the
same direction as the odd edges in Tao's path. -/
@[simp] theorem paramEdges_odd_verts (s : ℝ) (r : Row) :
    paramEdges s (verts r) true = en s r := by
  obtain ⟨es,t⟩ := r
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons e) ih

/-- The second matching in Row reverses each individual even edge. -/
@[simp] theorem paramEdges_even_verts (s : ℝ) (r : Row) :
    (paramEdges s (verts r) false).map Prod.swap = back s r := by
  obtain ⟨es,t⟩ := r
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons (e.1,s)) (ih e.2)

end
end Tao68
