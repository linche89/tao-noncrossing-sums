import Tao68.Path
import Tao68.Marked

/-! Bridge the two colored, parameter-oriented lists of edges with a genuine
lower sentinel to the matchings used by the elimination proof. -/

namespace Tao68
noncomputable section

@[simp] theorem paramEdges_odd_marked (r : Row) :
    paramEdges none ((verts r).map some) true = marked r := by
  obtain ⟨es,t⟩ := r
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons (markEdge e)) ih

private def markedWith (s : Option ℝ) (r : Row) : List MarkedEdge :=
  r.1.map markEdge ++ [(some r.2,s)]

private theorem even_marked_aux (es : List Edge) (t : ℝ) (s : Option ℝ) :
    ((paramEdges s ((verts (es,t)).map some) false).map Prod.swap).reverse =
      markedWith s (revPairs es t) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change ((some e.1, s) ::
        (paramEdges (some e.2) ((verts (es,t)).map some) false).map Prod.swap).reverse = _
    rw [List.reverse_cons, ih]
    simp [markedWith, revPairs, snoc, markEdge, List.append_assoc]

@[simp] theorem paramEdges_even_marked (r : Row) :
    (paramEdges none ((verts r).map some) false).map Prod.swap = (marked (rr r)).reverse := by
  have h := congrArg List.reverse (even_marked_aux r.1 r.2 none)
  simpa only [List.reverse_reverse, markedWith, marked, rr, Prod.mk.eta] using h

end
end Tao68
