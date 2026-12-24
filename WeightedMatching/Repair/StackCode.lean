import WeightedMatching.Repair.Stack
import WeightedMatching.LoopResult

namespace WM.Route.Repair
open Machine Machine.Code Tally Cut
noncomputable section

theorem StackOK.mem {p : Rule} {V : Verts} {E : Edges} {m γ : Mass} {j d : ℕ}
    {a : Level} {l : Stack} (h : StackOK p V E m γ j l) (ha : a ∈ l)
    (hd : j+l.length ≤ d+1) : ∃ i ≤ d, Good p V E m γ i a := by
  induction h with
  | nil => simp at ha
  | @cons b l j hb _ ih =>
    rw [List.length_cons] at hd
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨j,by omega,hb⟩
    · exact ih ha (by omega)

theorem credit_scan (l : Stack) (u : ℕ) :
    l.foldl (fun i a => 2*i+count a) u = 2^l.length*u + credit l := by
  induction l generalizing u with
  | nil => simp [credit]
  | cons a l ih => rw [List.foldl_cons,ih,List.length_cons,credit,pow_succ]; ring

namespace P
def credit : Code ℝ Repair.credit :=
  (scan arg (atom .zeroI) (((nat 2).binary arg.snd.fst .mulI).binary arg.snd.snd.snd.fst .plusI)
    (l := fun l : Stack => l)).castFun fun l => by
      change l.foldl (fun i a => 2*i+count a) 0 = _
      rw [credit_scan,mul_zero,zero_add]
def repeatLevel (i : ℕ) : Code ℝ (Repair.repeatLevel i) := ((nat (i+1)).pair arg).seq replicate
def newStack (d : ℕ) : Code ℝ (Repair.newStack d) := emptyLevel.seq (repeatLevel d)
abbrev Expand := ℕ × Stack × ℕ × ℕ
abbrev Event := ℕ × Stack × Edge
abbrev CutInput := ℕ × Stack × List ℕ
def raise : Code ℝ (fun x : Expand => Repair.raise x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  arg.snd.fst.map ((arg.fst.fst.pair (arg.snd.pair arg.fst.snd.snd)).seq plus)
def insertEdge : Code ℝ (fun x : Event => Repair.insertEdge x.1 x.2.1 x.2.2) :=
  arg.snd.fst.map ((arg.fst.fst.pair (arg.snd.pair arg.fst.snd.snd)).seq addEdge)
def removeEdge : Code ℝ (fun x : Event => Repair.removeEdge x.1 x.2.1 x.2.2) :=
  arg.snd.fst.map ((arg.fst.fst.pair (arg.snd.pair arg.fst.snd.snd)).seq dropEdge)
def cutStack : Code ℝ (fun x : CutInput => Repair.cutStack x.1 x.2.1 x.2.2) :=
  let s := (arg.fst.fst.pair (arg.snd.pair arg.fst.snd.snd)).seq divide
  (arg.snd.fst.map s.fst).pair (arg.snd.fst.map s.snd)

theorem credit_time (l : Stack) : credit.time l ≤ 41*l.length+5 := by
  rw [credit,time_castFun]
  apply le_trans (scan_le _ _ _ _ 34 ?_)
  · scalar_time; omega
  · intros; scalar_time; rw [nat_time]; omega
theorem repeat_time (i : ℕ) (a : Level) : (repeatLevel i).time a ≤ 22*i+40 := by
  rw [repeatLevel,time_seq,time_pair,nat_time]
  have := replicate_time (W := ℝ) (i+1) a
  scalar_time; omega
theorem new_time (d : ℕ) (a : Bag) : (newStack d).time a ≤ 22*d+55 := by
  have := repeat_time d (Repair.emptyLevel a)
  rw [newStack,time_seq]; unfold emptyLevel Journal.P.empty; scalar_time; omega

theorem raise_time (n : ℕ) (l : Stack) (v i : ℕ) :
    raise.time (n,l,v,i) ≤ 625*(n+1)*l.length+20 := by
  apply le_trans (map_le _ _ _ (550*(n+1)+25) ?_)
  · scalar_time; ring_nf; omega
  · intro a _; have := plus_time n a v i; scalar_time; omega
theorem insert_time (n : ℕ) (l : Stack) (e : Edge) :
    insertEdge.time (n,l,e) ≤ 325*(n+1)*l.length+20 := by
  apply le_trans (map_le _ _ _ (250*(n+1)+25) ?_)
  · scalar_time; ring_nf; omega
  · intro a _; have := add_time n a e; scalar_time; omega
theorem remove_time {p : Rule} {V : Verts} {E : Edges} {m : Mass} {g d : ℕ} {l : Stack} {e : Edge}
    (hp : Rules p g d) (h : Sound p V E m d l) (he : e ∈ E) :
    removeEdge.time (Repair.bitsOf p,l,e) ≤ 2100*(Repair.bitsOf p+1)*(loadAt p d+1)*(d+1) := by
  obtain ⟨hl,γ,hh⟩ := h
  apply le_trans (map_le _ _ _ (2000*(Repair.bitsOf p+1)*(loadAt p d+1)+25) ?_)
  · scalar_time; rw [hl]; ring_nf; omega
  · intro a ha
    obtain ⟨i,hi,hr⟩ := hh.mem ha (d := d) (by omega)
    have := drop_time hr hp hi he
    scalar_time; omega
theorem cut_time (n : ℕ) (l : Stack) (w : List ℕ) :
    cutStack.time (n,l,w) ≤ 2000*(n+1)*(w.length+1)*l.length+30 := by
  rw [cutStack,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (map_le _ _ _ (920*(n+1)*w.length+125) ?_)
    (map_le _ _ _ (920*(n+1)*w.length+125) ?_)) _)
  · scalar_time; ring_nf; omega
  all_goals intro a _; have := divide_time n a w; scalar_time; omega

end P
end
end WM.Route.Repair
