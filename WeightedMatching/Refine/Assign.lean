import WeightedMatching.Refine.Trace

namespace WM.Route.Refine
open Cut Finset Trie Machine Machine.Code
noncomputable section

abbrev Labels := T ℕ
def read (n : ℕ) (t : Labels) : Owners := fun v => lookup n t v 0
def assign (n : ℕ) (t : Labels) (i : ℕ) (l : List ℕ) :=
  l.foldl (fun t v => put n t (v,i)) t
def LabelsOK (n : ℕ) (X : Verts) (r : Owners) (t : Labels) :=
  ∀ v ∈ X, read n t v = r v
def ones (n : ℕ) (l : List ℕ) := l.foldl (fun s i => Tally.change n s i 1) Tally.zero
namespace P
def read : Code ℝ (fun a : ℕ × Labels × ℕ => Refine.read a.1 a.2.1 a.2.2) :=
  Trie.P.get.binary (atom .zeroI) .getD
def assign : Code ℝ (fun a : ℕ × Labels × ℕ × List ℕ =>
    Refine.assign a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  scan arg.snd.snd.snd arg.snd.fst
    ((arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair arg.fst.snd.snd.fst))).seq Trie.P.store)
def ones : Code ℝ (fun a : ℕ × List ℕ => Refine.ones a.1 a.2) :=
  scan arg.snd Tally.P.zero
    ((arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair (atom .oneI)))).seq Tally.P.change)

theorem read_time (n : ℕ) (t : Labels) (i : ℕ) : read.time (n,t,i) ≤ 151*n+46 := by
  have := Trie.P.get_time (W := ℝ) n i t; unfold read; scalar_time; omega
theorem assign_time (n : ℕ) (t : Labels) (i : ℕ) (l : List ℕ) :
    assign.time (n,t,i,l) ≤ 250*(n+1)*l.length+15 := by
  apply le_trans (scan_le _ _ _ _ (231*n+140) ?_)
  · scalar_time; ring_nf; omega
  · intro v _ s; have := Trie.P.store_time n s v i; scalar_time; omega
theorem ones_time (n : ℕ) (l : List ℕ) :
    ones.time (n,l) ≤ 400*(n+1)*l.length+10 := by
  apply le_trans (scan_le _ _ _ _ (382*n+250) ?_)
  · unfold Tally.P.zero; scalar_time; ring_nf; omega
  · intro v _ s; have := Tally.P.change_time n s v 1; scalar_time; omega
end P
variable {n i v : ℕ} {l : List ℕ} {X : Verts} {t : Labels} {r q : Owners} {e : Notice}
  {a : Tally.Bag} {m m' : Mass}

theorem read_put (t : Labels) (i : ℕ) {j : ℕ} (hj : j < 2^n) (hv : v < 2^n) :
    read n (put n t (j,i)) v = if v=j then i else read n t v :=
  Panel.lookup_put _ _ _ hj hv
theorem read_assign (hl : Fits n l) (hv : v < 2^n) (t : Labels) (i : ℕ) :
    read n (assign n t i l) v = if v ∈ l then i else read n t v := by
  induction l using List.reverseRecOn with
  | nil => simp [assign]
  | append_singleton l j ih =>
    rw [assign,List.foldl_append,List.foldl_cons,List.foldl_nil,read_put _ _ (hl _ (by simp)) hv,← assign,
      ih (fun _ hx => hl _ (by simp [hx]))]
    by_cases he : v = j <;> simp [he]

theorem LabelsOK.assign (h : LabelsOK n X r t) (hf : Tally.Fit n X) (i : ℕ)
    (hs : l.toFinset ⊆ X) : LabelsOK n X (redirect r i l.toFinset) (Refine.assign n t i l) := by
  intro v hv
  have hl : Fits n l := fun _ hx => hf _ (hs (List.mem_toFinset.mpr hx))
  simp only [read_assign hl (hf _ hv),redirect,List.mem_toFinset,h _ hv]
theorem LabelsOK.update (h : LabelsOK n X r t) (hf : Tally.Fit n X) (he : Change X n r e q) :
    LabelsOK n X q (Refine.assign n t e.2.1 e.2.2) :=
  fun _ hv => (h.assign hf _ he.subX _ hv).trans (he.eq _ hv).symm

theorem reset_mass (h : Tally.Rep n a X m) (hi : i < 2^n) (m' : Mass)
    (he : ∀ j ∈ X, j ≠ i → m' j = m j) :
    Tally.Rep n (Tally.change n a i (m' i)) (insert i X) m' := by
  refine ⟨h.toValid.set hi _,?_,fun j hj => ?_⟩
  · intro j hj
    exact (mem_insert.mp hj).elim (fun e => e ▸ hi) (h.fit _)
  · by_cases hij : j=i
    · subst j; simp [Repair.trim]
    rw [Tally.val_ne hi hj hij,h.eq j hj]
    by_cases hx : j ∈ X
    · simp [Repair.trim,hx,he _ hx hij]
    · simp [Repair.trim,hx,hij]

theorem ones_rep (hl : Fits n l) : Tally.Rep n (ones n l) l.toFinset unit := by
  induction l using List.reverseRecOn with
  | nil => exact (Tally.rep_zero (by simp [Tally.Fit])).ext (by simp)
  | append_singleton l i ih =>
    rw [ones,List.foldl_append,List.foldl_cons,List.foldl_nil,← ones]
    rw [show (l++[i]).toFinset = insert i l.toFinset by ext; simp]
    exact reset_mass (ih (fun _ hx => hl _ (by simp [hx]))) (hl _ (by simp)) unit (by intros; rfl)

theorem TallyOne (h : Tally.Rep n a X unit) : a.1 = X.card := h.size.trans (volume_unit X)

end
end WM.Route.Refine
