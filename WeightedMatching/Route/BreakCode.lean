import WeightedMatching.Route.Decompose

namespace WM.Route.Break.P
open Machine Machine.Code Trie
noncomputable section
abbrev At := ((ℕ × State) × Token) × ℕ

def init : Code ℝ Break.init :=
  (arg.snd.fst.pair (atom .nil)).pair
    ((((arg.fst.pair arg.snd.snd.snd).seq (Trie.P.group Route.P.tail)).pair
      ((arg.fst.pair arg.snd.snd.fst).seq (Trie.P.group arg.fst))).pair (atom .nil))

abbrev arc : Code ℝ (fun x : At => (x.1.1.1,arcs x.1.1.2,x.2)) :=
  arg.fst.fst.fst.pair (arg.fst.fst.snd.snd.fst.fst.pair arg.snd)
abbrev slot : Code ℝ (fun x : At => (x.1.1.1,sinks x.1.1.2,x.2)) :=
  arg.fst.fst.fst.pair (arg.fst.fst.snd.snd.fst.snd.pair arg.snd)

def push : Code ℝ (fun x : At × Dart => Break.push x.1.1.1.1 x.1.1.1.2 x.1.2 x.2) :=
  let s := arg.fst.fst.fst.snd
  (s.fst.fst.pair (arg.snd.binary s.fst.snd .cons)).pair
    ((((arg.fst.seq arc).seq Trie.P.pop).pair s.snd.fst.snd).pair s.snd.snd)

def send : Code ℝ (fun x : At × Token => Break.send x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) :=
  let s := arg.fst.fst.fst.snd
  ((s.fst.fst.unary .tail).pair (atom .nil)).pair
    ((s.snd.fst.fst.pair ((arg.fst.seq slot).seq Trie.P.pop)).pair
      ((arg.fst.fst.snd.pair (arg.snd.pair s.fst.snd)).binary s.snd.snd .cons))

def proceed : Code ℝ (fun x : At => Break.proceed x.1.1.1 x.1.1.2 x.1.2 x.2) :=
  caseOpt ((slot.seq Trie.P.bucket).unary .head?)
    (caseOpt ((arc.seq Trie.P.bucket).unary .head?) arg.fst.fst.snd push) send

def go : Code ℝ (fun x : ℕ × State => Break.go x.1 x.2) :=
  caseOpt (arg.snd.fst.fst.unary .head?) arg.snd
    (((arg.snd.fst.pair arg.fst.snd.fst.snd).seq Route.P.active).extend proceed)

def bound : Code ℝ (fun x : Info => x.2.1.length+x.2.2.2.length) :=
  arg.snd.fst.len.binary arg.snd.snd.snd.len .plusI

def solve : Code ℝ Break.solve :=
  (times bound init ((arg.fst.fst.pair arg.snd).seq go)).snd.snd

theorem init_time (n : ℕ) (l t : Source) (p : Path) :
    init.time (n,l,t,p) ≤ (382*n+222)*(p.length+t.length)+80 := by
  have ht : ∀ d, Route.P.tail.time d ≤ 12 := by
    intro d; unfold Route.P.tail; scalar_time; split <;> omega
  have := Trie.P.group_time Route.P.tail ht n p
  have := Trie.P.group_time (A := Token) arg.fst (c := 3) (by intros; scalar_time; omega) n t
  unfold init; scalar_time
  simp only [arg,fst,Nat.mul_add,Nat.add_mul] at *; omega

theorem push_time (n : ℕ) (s : State) (a : Token) (i : ℕ) (d : Dart) :
    push.time ((((n,s),a),i),d) ≤ 382*n+260 := by
  have := Trie.P.pop_time n (arcs s) i
  unfold push arc; scalar_time; omega

theorem send_time (n : ℕ) (s : State) (a : Token) (i : ℕ) (b : Token) :
    send.time ((((n,s),a),i),b) ≤ 382*n+260 := by
  have := Trie.P.pop_time n (sinks s) i
  unfold send slot; scalar_time; omega

theorem proceed_time (n : ℕ) (s : State) (a : Token) (i : ℕ) :
    proceed.time (((n,s),a),i) ≤ 684*n+445 := by
  have := Trie.P.bucket_time n (arcs s) i
  have := Trie.P.bucket_time n (sinks s) i
  unfold proceed arc slot; scalar_time
  cases (bucket n (sinks s) i).head? with
  | some b => have := send_time n s a i b; simp only [Option.elim_some]; omega
  | none =>
    cases (bucket n (arcs s) i).head? with
    | none => simp only [Option.elim_none]; omega
    | some d => have := push_time n s a i d; simp only [Option.elim_none,Option.elim_some]; omega

theorem go_time (n : ℕ) (s : State) : go.time (n,s) ≤ 684*n+540 := by
  unfold go; scalar_time
  cases (s.1.1.head?) with
  | none => simp only [Option.elim_none]; omega
  | some a =>
    have := Route.P.active_time a.1 s.1.2
    have := proceed_time n s a (active a.1 s.1.2)
    simp only [Option.elim_some]; omega

theorem bound_time (x : Info) : bound.time x ≤ 15*(x.2.1.length+x.2.2.2.length)+30 := by
  have := len_le (W := ℝ) arg.snd.fst x
  have := len_le (W := ℝ) arg.snd.snd.snd x
  unfold bound
  simp only [binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,arg,fst,snd,Nat.mul_add] at *
  omega

theorem solve_time (n : ℕ) (l t : Source) (p : Path) :
    solve.time (n,l,t,p) ≤ 1200*(n+1)*(l.length+t.length+p.length+1) := by
  have := init_time n l t p
  have hb := bound_time (n,l,t,p)
  rw [solve,snd,time_seq,snd,time_seq]
  have ht := times_le bound init ((arg.fst.fst.pair arg.snd).seq go) (n,l,t,p) (684*n+555)
    (by intro s; have := go_time n s; scalar_time; omega)
  dsimp only at hb ht
  scalar_time
  simp only [arg,fst,snd] at ht
  ring_nf at *
  omega

end
end WM.Route.Break.P
