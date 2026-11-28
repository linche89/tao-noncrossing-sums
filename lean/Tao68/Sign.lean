import Tao68.Marked

/-! Tao's two- and three-pair conditions are independent of the order of
the two endpoints of each pair. These lemmas keep the nonvanishing part
of both axioms explicit, including at the literal lower sentinel. -/

namespace Tao68
noncomputable section

private theorem flipMem {α : Type*} {x a b : α} (h : x ∈ [a,b]) : x ∈ [b,a] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  exact h.symm

private theorem compareMarked_neg (a b : Option ℝ) :
    compareMarked a b = -compareMarked b a := by
  cases a <;> cases b <;> first | rfl | exact cmp_antisymm _ _

theorem TaoPair.symm {e f : MarkedEdge} (h : TaoPair e f) : TaoPair f e := by
  obtain ⟨nz, hh⟩ := h
  constructor
  · intro x hx y hy
    rw [compareMarked_neg x y]
    exact neg_ne_zero.mpr (nz y hy x hx)
  · rw [compareMarked_neg f.1 e.1, compareMarked_neg f.2 e.2,
        compareMarked_neg f.1 e.2, compareMarked_neg f.2 e.1]
    omega

@[simp] theorem TaoPair.swap1 {e f : MarkedEdge} : TaoPair e.swap f ↔ TaoPair e f := by
  unfold TaoPair
  dsimp only [Prod.swap]
  constructor <;> rintro ⟨nz, hh⟩ <;> constructor
  · exact fun x hx y hy => nz x (flipMem hx) y hy
  · omega
  · exact fun x hx y hy => nz x (flipMem hx) y hy
  · omega

@[simp] theorem TaoPair.swap2 {e f : MarkedEdge} : TaoPair e f.swap ↔ TaoPair e f :=
  ⟨fun h => (TaoPair.swap1.mp h.symm).symm, fun h => (TaoPair.swap1.mpr h.symm).symm⟩

@[simp] theorem TaoCube.swap1 {e f g : MarkedEdge} : TaoCube e.swap f g ↔ TaoCube e f g := by
  unfold TaoCube
  dsimp only [Prod.swap]
  constructor <;> rintro ⟨nz, hh⟩ <;> constructor
  · exact fun x hx y hy z hz => nz x (flipMem hx) y hy z hz
  · omega
  · exact fun x hx y hy z hz => nz x (flipMem hx) y hy z hz
  · omega

@[simp] theorem TaoCube.swap2 {e f g : MarkedEdge} : TaoCube e f.swap g ↔ TaoCube e f g := by
  unfold TaoCube
  dsimp only [Prod.swap]
  constructor <;> rintro ⟨nz, hh⟩ <;> constructor
  · exact fun x hx y hy z hz => nz x hx y (flipMem hy) z hz
  · omega
  · exact fun x hx y hy z hz => nz x hx y (flipMem hy) z hz
  · omega

@[simp] theorem TaoCube.swap3 {e f g : MarkedEdge} : TaoCube e f g.swap ↔ TaoCube e f g := by
  unfold TaoCube
  dsimp only [Prod.swap]
  constructor <;> rintro ⟨nz, hh⟩ <;> constructor
  · exact fun x hx y hy z hz => nz x hx y hy z (flipMem hz)
  · omega
  · exact fun x hx y hy z hz => nz x hx y hy z (flipMem hz)
  · omega

theorem pairwiseTaoPair_reverse (es : List MarkedEdge) :
    es.reverse.Pairwise TaoPair ↔ es.Pairwise TaoPair := by
  rw [List.pairwise_reverse]
  exact ⟨fun h => h.imp (fun t => t.symm), fun h => h.imp (fun t => t.symm)⟩

theorem pairwiseTaoPair_swap (es : List MarkedEdge) :
    (es.map Prod.swap).Pairwise TaoPair ↔ es.Pairwise TaoPair := by
  simp only [List.pairwise_map, TaoPair.swap1, TaoPair.swap2]

end
end Tao68
