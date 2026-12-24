import WeightedMatching.Patch.Board
namespace WM.Route.Patch
open Cut Block Refine Trie Machine Machine.Code
noncomputable section

abbrev Edits := Board × ℕ × Batch
abbrev Task := (Param × Directory) × Edits
def update (d : ℕ) (p : Repair.Rule) (y : Edits) :=
  let n := Repair.bitsOf p
  output n y.1 y.2.1 y.2.2.1 (amend n (Block.get d p y.1 y.2.1) y.2.2)
def step (g d : ℕ) (u : Task) :=
  Block.solve g d (u.1,update d u.1.1.1 u.2,u.2.2.1)
def cost (a : Setup) := tariff a+restore a+1500*(a.n+a.d+1)
def effect (a : Setup) (z : World) (s : Owners) (t : Board) (z' : World) (q : Owners)
    (k : ℕ) (y : Block.Result) :=
  ∃ s', Block.Valid a z' s' y.1 [] ∧ Trace z.X a.n (s ∘ z.r) y.2 (s' ∘ z'.r) ∧
  ∃ c, z'.loss s'=z'.loss q+c ∧ a.volume y.1=a.volume t+k+2*a.θ*c ∧
    Repair.ratio a.p*c+a.potential y.1 ≤ a.potential t+2*a.b*k

namespace P
def label : Code ℝ (fun a : ℕ × Labels × ℕ × Option NewPoint => Patch.label a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  caseOpt arg.snd.snd.snd arg.snd.fst
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.snd.fst.pair arg.fst.snd.snd.fst))).seq Trie.P.store)
def output : Code ℝ (fun a : (ℕ × Edits) × Packet =>
    Patch.output a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.2) :=
  let n := arg.fst.fst
  let t := arg.fst.snd.fst
  let i := arg.fst.snd.snd.fst
  t.fst.pair (((n.pair (t.snd.fst.pair (i.pair arg.fst.snd.snd.snd.fst))).seq label).pair
    ((n.pair (t.snd.snd.pair (i.pair arg.snd))).seq Trie.P.store))
def update (d : ℕ) : Code ℝ (fun u : Repair.Rule × Edits => Patch.update d u.1 u.2) :=
  let n := arg.fst.seq Repair.P.bitsOf
  let x := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq (Block.P.get d)
  ((n.pair arg.snd).pair ((n.pair (x.pair arg.snd.snd.snd)).seq amend)).seq output
def step (g d : ℕ) : Code ℝ (Patch.step g d) :=
  (arg.fst.pair (((arg.fst.fst.fst.pair arg.snd).seq (update d)).pair arg.snd.snd.fst)).seq (Block.P.solve g d)
theorem label_time (n i : ℕ) (t : Labels) (o : Option NewPoint) : label.time (n,t,i,o) ≤ 231*n+180 := by
  rw [label,time_caseOpt]; cases o with
  | none => simp only [Option.elim_none]; scalar_time; omega
  | some u =>
    have := Trie.P.store_time n t u.2.1 i
    simp only [Option.elim_some]; scalar_time; omega
theorem output_time (n : ℕ) (t : Board) (i : ℕ) (r : Batch) (y : Packet) :
    output.time ((n,t,i,r),y) ≤ 462*n+390 := by
  have := label_time n i t.2.1 r.1
  have := Trie.P.store_time n t.2.2 i y
  unfold output; scalar_time; omega
theorem step_time (a : Setup) (D : Directory) (t : Board) (i : ℕ) (r : Batch) :
    let b := Patch.output a.n t i r.1 (Patch.amend a.n (a.get t i) r)
    (step a.g a.d).time ((a.index,D),t,i,r) ≤ amend.time (a.n,a.get t i,r)+
      (Block.P.solve a.g a.d).time (input a D b i)+1500*(a.n+a.d+1) := by
  have := output_time a.n t i r (Patch.amend a.n (a.get t i) r)
  have := Block.P.get_time a.d a.p t i
  unfold step update Repair.P.bitsOf
  scalar_time
  unfold Block.input Setup.index Patch.update Setup.get Setup.n Setup.defaultPacket Block.get at *
  dsimp only at *; omega
end P

variable {a : Setup} {z z' : World} {s q : Owners} {t : Board} {i : ℕ}
  {r : Batch} {D : Directory}

theorem step_spec (hd : a.d ≤ a.n) (hz : Sized a z) (hb : Sized a z')
    (hi : Index a.n z'.X z'.r D) (h : Block.Valid a z s t []) (tr : Transition a z s z' q i r)
    (hs : 2*(a.volume t+increase r)<2^a.b) :
    let u := ((a.index,D),t,i,r)
    let y := step a.g a.d u
    effect a z s t z' q (increase r) y ∧
      (P.step a.g a.d).time u+a.bank y.1 ≤ a.bank t+cost a*work r := by
  let b := output a.n t i r.1 (amend a.n (a.get t i) r)
  obtain ⟨hx,hm,hp,ht⟩ := tr.applied hz h hs
  obtain ⟨⟨s',hy,hn,c,he,hv,hc⟩,hu⟩ := Block.solve_spec hd hb hi hx
  rw [tr.support] at hn
  refine ⟨⟨s',hy,hn.replace tr.mapping,c,he,?_,hc.trans hp⟩,?_⟩
  · rw [hm] at hv; exact hv
  · have hh := P.step_time a D t i r
    have hw : 0 < work r := Nat.succ_pos _
    have := Nat.le_mul_of_pos_right (restore a+1500*(a.n+a.d+1)) hw
    change (P.step a.g a.d).time ((a.index,D),t,i,r)+a.bank (Block.solve a.g a.d (input a D b i)).1 ≤ _
    unfold cost b; rw [add_assoc,add_mul]; omega

end
end WM.Route.Patch
