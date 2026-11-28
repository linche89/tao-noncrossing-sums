import Tao68.Triple
import Tao68.Matching
import Tao68.Paper

/-! Apply the verified one-step lemmas to the three actual rows. The real
sentinel is fixed throughout every recursion, including changes of color. -/

namespace Tao68

structure Instance (M s : ℝ) where
  a : Row
  b : Row
  c : Row
  oka : RowOK s a
  okb : RowOK s b
  okc : RowOK s c
  fa : fits M a
  fb : fits M b
  fc : fits M c
  boxes : BoxRows s a b c
  nz : ∀ x ∈ verts a, ∀ y ∈ verts b, ∀ z ∈ verts c, x + y + z ≠ 0

namespace Instance

variable {M s : ℝ}

def size (P : Instance M s) := P.a.1.length + P.b.1.length + P.c.1.length
noncomputable def value (P : Instance M s) := alt P.a + alt P.b + alt P.c
noncomputable def votes (P : Instance M s) : ℝ :=
  ((rcount P.a + rcount P.b + rcount P.c : ℤ) : ℝ)
def edges (P : Instance M s) : List Edge := P.a.1 ++ P.b.1 ++ P.c.1
def lower (P : Instance M s) (d : ℝ) : Prop := ∀ e ∈ edges P, d ≤ |e.2 - e.1|

def cycle (P : Instance M s) : Instance M s where
  a := P.b
  b := P.c
  c := P.a
  oka := P.okb
  okb := P.okc
  okc := P.oka
  fa := P.fb
  fb := P.fc
  fc := P.fa
  boxes := P.boxes.cycle
  nz := by
    intro x hx y hy z hz
    simpa only [add_comm, add_left_comm, add_assoc] using P.nz z hz x hx y hy

noncomputable def flip (P : Instance M s) : Instance M s where
  a := rr P.a
  b := rr P.b
  c := rr P.c
  oka := (rowOK_rr_iff s P.a).2 P.oka
  okb := (rowOK_rr_iff s P.b).2 P.okb
  okc := (rowOK_rr_iff s P.c).2 P.okc
  fa := fits_rr P.fa
  fb := fits_rr P.fb
  fc := fits_rr P.fc
  boxes := P.boxes.reverse
  nz := fun x hx y hy z hz => P.nz x (by simpa using hx) y (by simpa using hy) z (by simpa using hz)

@[simp] theorem size_cycle (P : Instance M s) : P.cycle.size = P.size := by
  simp [size, cycle, Nat.add_comm, Nat.add_assoc]

@[simp] theorem votes_cycle (P : Instance M s) : P.cycle.votes = P.votes := by
  simp [votes, cycle, add_comm, add_assoc]

@[simp] theorem value_cycle (P : Instance M s) : P.cycle.value = P.value := by
  simp [value, cycle, add_comm, add_assoc]

@[simp] theorem lower_cycle (P : Instance M s) (d : ℝ) : P.cycle.lower d ↔ P.lower d := by
  simp only [lower, edges, cycle, List.forall_mem_append, and_assoc, and_comm]

@[simp] theorem size_flip (P : Instance M s) : P.flip.size = P.size := by simp [size, flip]
@[simp] theorem value_flip (P : Instance M s) : P.flip.value = P.value := by simp [value, flip]
@[simp] theorem flip_flip (P : Instance M s) : P.flip.flip = P := by
  cases P
  simp [flip]

private theorem low_of_fits {r : Row} (hr : fits M r) (hM : 0 ≤ M)
    (hs : s ≤ -(3*M+1)) : ∀ x ∈ verts r, s < x := by
  intro x hx
  have := (abs_le.mp (hr x hx)).1
  linarith

private theorem far_of_fits {r : Row} (hr : fits M r) (hM : 0 ≤ M)
    (hs : s ≤ -(3*M+1)) : ∀ e ∈ r.1, |e.2-e.1| ≤ |s-r.2| := by
  intro e he
  have hu := abs_le.mp (hr e.1 (fst_mem_verts_of_mem r he))
  have hv := abs_le.mp (hr e.2 (snd_mem_verts_of_mem r he))
  have ht := abs_le.mp (hr r.2 (last_mem_verts r))
  have hew : |e.2-e.1| ≤ 2*M := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_of_nonpos (show s-r.2 ≤ 0 by linarith)]
  linarith

theorem votes_flip (P : Instance M s) (hM : 0 ≤ M) (hs : s ≤ -(3*M+1)) :
    P.flip.votes = -P.votes := by
  have rowbal {r : Row} (hk : RowOK s r) (hr : fits M r) :
      rcount (rr r) = -rcount r := by
    have := balance hk (low_of_fits hr hM hs) (far_of_fits hr hM hs)
    omega
  simp [votes, flip, rowbal P.oka P.fa, rowbal P.okb P.fb, rowbal P.okc P.fc]
  ring

private theorem min_edge {es : List Edge} (hne : es ≠ []) :
    ∃ e ∈ es, ∀ f ∈ es, |e.2-e.1| ≤ |f.2-f.1| := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    by_cases hn : es = []
    · subst es
      exact ⟨e, by simp, by simp⟩
    · obtain ⟨f,hf,hm⟩ := ih hn
      by_cases h : |e.2-e.1| ≤ |f.2-f.1|
      · refine ⟨e, by simp, ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact le_rfl
        · exact h.trans (hm _ hg)
      · refine ⟨f, by simp [hf], ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact le_of_not_ge h
        · exact hm _ hg

private theorem weight_rise (e : Edge) : |e.2-e.1| * (rise e : ℝ) = e.2-e.1 := by
  rcases lt_trichotomy e.2 e.1 with h|h|h
  · simp [rise, cmp, h, abs_of_neg (sub_neg.mpr h)]
  · simp [rise, cmp, h]
  · simp [rise, cmp, h, not_lt.mpr h.le, abs_of_pos (sub_pos.mpr h)]

private def Step (P : Instance M s) (d : ℝ) : Prop :=
  ∃ Y : Instance M s, ∃ h : ℝ, Y.size < P.size ∧ d ≤ h ∧
    Y.lower h ∧ Y.value = P.value + h * (P.votes - Y.votes)

private theorem step_front (P : Instance M s) (hM : 0 ≤ M) (hs : s ≤ -(3*M+1))
    {d : ℝ} {e : Edge} (hem : e ∈ P.a.1) (hd : d ≤ |e.2-e.1|)
    (hm : P.lower |e.2-e.1|) : Step P d := by
  obtain ⟨A,B,C,oa,ob,oc,fa,fb,fc,boxP,nz⟩ := P
  rcases A with ⟨es,t⟩
  change e ∈ es at hem
  obtain ⟨l,m,rfl⟩ := List.append_of_mem hem
  change ∀ f ∈ (l ++ e :: m) ++ B.1 ++ C.1, |e.2-e.1| ≤ |f.2-f.1| at hm
  have hu := fa e.1 (fst_mem_verts_of_mem _ (show e ∈ l ++ e :: m by simp))
  have hv := fa e.2 (snd_mem_verts_of_mem _ (show e ∈ l ++ e :: m by simp))
  have sma := full_short hM hs hu hv fa (by
    intro f hf
    exact hm f (List.mem_append_left _ (List.mem_append_left _ hf)))
  have smb := full_short hM hs hu hv fb (by
    intro f hf
    exact hm f (List.mem_append_left _ (List.mem_append_right _ hf)))
  have smc := full_short hM hs hu hv fc (by
    intro f hf
    exact hm f (List.mem_append_right _ hf))
  let Y : Instance M s := {
    a := (l ++ m,t), b := B, c := C
    oka := eraseOK oa sma, okb := ob, okc := oc
    fa := fits_erase fa, fb := fb, fc := fc
    boxes := boxP.eraseFirst smb smc
    nz := fun x hx => nz x (verts_erase_subset l e m t hx) }
  refine ⟨Y, |e.2-e.1|, ?_, hd, ?_, ?_⟩
  · simp [Y, size]
  · intro f hf
    apply hm
    simp only [edges, Y, List.mem_append, List.mem_cons] at hf ⊢
    tauto
  · have ha := alt_erase l e m t
    have hc : rcount (l ++ e :: m,t) = rise e + rcount (l ++ m,t) := by
      simp [rcount]
      omega
    change alt (l ++ m,t) + alt B + alt C =
      alt (l ++ e :: m,t) + alt B + alt C + |e.2-e.1| *
      ((((rcount (l ++ e :: m,t) + rcount B + rcount C : ℤ) : ℝ)) -
       (((rcount (l ++ m,t) + rcount B + rcount C : ℤ) : ℝ)))
    rw [hc]
    push_cast
    linarith only [ha, weight_rise e]

private theorem oneColorStep (P : Instance M s) (hM : 0 ≤ M) (hs : s ≤ -(3*M+1))
    (hn : P.size ≠ 0) {d : ℝ} (hd : P.lower d) : Step P d := by
  have hlen : P.edges.length = P.size := by simp [edges,size,Nat.add_assoc]
  have hne : P.edges ≠ [] := fun h => hn (by simpa [h] using hlen.symm)
  obtain ⟨e,he,hm⟩ := min_edge hne
  have hh := hd e he
  change ∀ f ∈ edges P, _ at hm
  rcases List.mem_append.mp he with hab|hc
  · rcases List.mem_append.mp hab with ha|hb
    · exact step_front P hM hs ha hh hm
    · have hy := step_front P.cycle hM hs (e:=e) hb hh ((lower_cycle _ _).2 hm)
      simpa [Step] using hy
  · have hy := step_front P.cycle.cycle hM hs (e:=e) hc hh
      ((lower_cycle _ _).2 ((lower_cycle _ _).2 hm))
    simpa [Step] using hy

private theorem base (P : Instance M s) (hM : 0 ≤ M) (hs : s ≤ -(3*M+1))
    (hn : P.size = 0) : P.value < 0 ∧ P.votes = 0 ∧ P.flip.votes = 0 := by
  obtain ⟨⟨A,a⟩,⟨B,b⟩,⟨C,c⟩,oa,ob,oc,fa,fb,fc,boxes,nz⟩ := P
  change A.length + B.length + C.length = 0 at hn
  have hA : A = [] := List.length_eq_zero_iff.mp (by omega)
  have hB : B = [] := List.length_eq_zero_iff.mp (by omega)
  have hC : C = [] := List.length_eq_zero_iff.mp (by omega)
  subst A; subst B; subst C
  have h0 := BoxRows.singleton_zero hM hs (fa _ (last_mem_verts _))
    (fb _ (last_mem_verts _)) (fc _ (last_mem_verts _)) boxes
  have hnz := nz _ (last_mem_verts _) _ (last_mem_verts _) _ (last_mem_verts _)
  change a+b+c ≠ 0 at hnz
  have hneg : a+b+c < 0 := by
    by_contra! hnon
    have hp : 0 < a+b+c := lt_of_le_of_ne hnon (Ne.symm hnz)
    have hnonpos : a+b+c ≤ 0 := by simpa [h3,pos,←add_assoc] using h0
    exact (not_lt_of_ge hnonpos) hp
  simpa [value, votes, flip, alt, rr, revPairs, rcount] using hneg

noncomputable def system (M s : ℝ) (hM : 0 ≤ M) (hs : s ≤ -(3*M+1)) :
    PeelingSystem (Instance M s) where
  size := size
  value := value
  count := fun P c => if c then P.votes else P.flip.votes
  lowerBound := fun P c d => if c then P.lower d else P.flip.lower d
  zero_lowerBound := by
    intro P c
    cases c <;> exact fun _ _ => abs_nonneg _
  available := by
    intro P
    by_cases h : 0 ≤ P.votes
    · exact ⟨true,h⟩
    · exact ⟨false, by simpa [votes_flip P hM hs] using (neg_nonneg.mpr (le_of_not_ge h))⟩
  base := by
    intro P hn
    obtain ⟨hn',ha,hb⟩ := base P hM hs hn
    exact ⟨hn', by intro c; cases c <;> assumption⟩
  step := by
    intro P hn c d hd
    cases c with
    | true => exact oneColorStep P hM hs hn hd
    | false =>
      obtain ⟨Y,h,hy,hh,hl,hv⟩ := oneColorStep P.flip hM hs (by simpa using hn) hd
      exact ⟨Y.flip,h,by simpa using hy,hh,by simpa using hl,by simpa using hv⟩

theorem negative (P : Instance M s) (hM : 0 ≤ M) (hs : s ≤ -(3*M+1)) : P.value < 0 :=
  (system M s hM hs).value_neg_by_batches P

theorem margin (P : Instance M s) (hM : 0 ≤ M) (hs : s ≤ -(3*M+1))
    (d : ℝ) (hd : 0 ≤ d) (ho : P.lower d) (he : P.flip.lower d) :
    P.value < -(d * |P.votes|) :=
  (system M s hM hs).value_lt_neg_abs_by_batches P d hd (by intro c; cases c <;> assumption)
    (votes_flip P hM hs)

end Instance
end Tao68
