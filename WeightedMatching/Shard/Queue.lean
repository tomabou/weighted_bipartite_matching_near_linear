import WeightedMatching.Shard.Divide
namespace WM.Route.Shard
open Machine Machine.Code Cut Repair Panel
noncomputable section
abbrev Input := ℕ × Piece
abbrev Work := Input × State
def put (s : State) (o : Response) : State :=
  o.elim (fun y => (s.1.tail,y::s.2)) (fun r => (r.1.1::r.1.2::s.1.tail,s.2))
def tick (g d : ℕ) (x : Work) : State ⊕ Pile :=
  x.2.1.head?.elim (.inr x.2.2) (fun a => .inl (put x.2 (step g d (x.1.1,a))))
def conduct (g d : ℕ) (x : Input) :=
  iterate (fun s => tick g d (x,s)) (2*active x.2+1) ([x.2],[])
def solve (g d : ℕ) (x : Input) := (conduct g d x).elim Prod.snd id
def measure (s : State) := total rank s.1
def due (p : Rule) (g d θ : ℕ) (s : State) :=
  total (amount p g d θ 0) s.1 + (Panel.price p g d+200)*measure s

namespace P
def put : Code ℝ (fun a : State × Response => Shard.put a.1 a.2) :=
  caseSum arg.snd ((arg.fst.fst.fst.unary .tail).pair (arg.snd.binary arg.fst.fst.snd .cons))
    ((arg.snd.fst.fst.binary (arg.snd.fst.snd.binary (arg.fst.fst.fst.unary .tail) .cons) .cons).pair arg.fst.fst.snd)
def tick (g d : ℕ) : Code ℝ (Shard.tick g d) :=
  caseOpt (arg.snd.fst.unary .head?) arg.snd.snd.inr
    ((arg.fst.snd.pair ((arg.fst.fst.fst.pair arg.snd).seq (step g d))).seq put).inl
def fuel : Code ℝ (fun x : Input => 2*active x.2+1) :=
  ((nat 2).binary arg.snd.fst.snd.fst .mulI).binary (atom .oneI) .plusI
def init : Code ℝ (fun x : Input => (([x.2],[]) : State)) :=
  (arg.snd.binary (atom .nil) .cons).pair (atom .nil)
def conduct (g d : ℕ) : Code ℝ (Shard.conduct g d) := loop fuel init (tick g d)
def solve (g d : ℕ) : Code ℝ (Shard.solve g d) := caseSum (conduct g d) arg.snd.snd arg.snd

theorem put_time (s : State) (o : Response) : put.time (s,o) ≤ 60 := by
  rw [put,time_caseSum]; cases o <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> scalar_time <;> omega
theorem tick_time (g d : ℕ) (a : Input) (x : Piece) (l q : Pile) :
    (tick g d).time (a,x::l,q) ≤ (step g d).time (a.1,x)+110 := by
  have := put_time (x::l,q) (Shard.step g d (a.1,x))
  rw [tick,time_caseOpt,List.head?_cons]; simp only [Option.elim_some]; scalar_time; omega
theorem done_time (g d : ℕ) (a : Input) (q : Pile) : (tick g d).time (a,[],q) ≤ 30 := by
  rw [tick,time_caseOpt,List.head?_nil]; simp only [Option.elim_none]; scalar_time; omega
end P

variable {p : Rule} {V : Verts} {J : Edges} {m : Mass} {g d θ : ℕ} {x a b : Piece}

theorem advance (hp : Rules p g d θ) (s : State) (h : Correct p d θ J x s) :
    Continues (Correct p d θ J x) (Partition p d θ J x) measure (due p g d θ)
      (fun _ => 0) (fun _ => 40) s ((P.tick g d).time ((θ,x),s)) (tick g d ((θ,x),s)) := by
  rcases s with ⟨_|⟨y,l⟩,q⟩
  · exact ⟨h.finish,by have := P.done_time g d (θ,x) q; dsimp only; omega⟩
  obtain ⟨U,u,hy⟩ := h.todo _ List.mem_cons_self
  have hr := step_spec hp hy
  have ht := P.tick_time g d (θ,x) y l q
  simp only [tick,List.head?_cons,Option.elim_some]
  cases he : step g d (θ,y) with
  | inl z =>
    rw [he] at hr
    cases hr with
    | steady hz hx hw =>
      refine ⟨h.steady hy hz hx,?_,?_⟩
      · simp only [measure,put,Sum.elim_inl,List.tail_cons,total_cons]
        have := hy.rank_pos; omega
      · have := hw 0
        have := Nat.le_mul_of_pos_right (Panel.price p g d+200) hy.rank_pos
        dsimp only at ht
        simp only [due,measure,put,Sum.elim_inl,List.tail_cons,total_cons]
        ring_nf at *; omega
  | inr z =>
    rw [he] at hr
    cases hr with
    | @split a b w hf ha hb hd hw =>
      obtain ⟨ho,hr⟩ := h.divided hy hf ha hb hd
      refine ⟨ho,?_,?_⟩
      · simp only [measure,put,Sum.elim_inr,List.tail_cons,total_cons]; omega
      · have := hw 0
        have := congrArg ((Panel.price p g d + 200)*·) hr
        dsimp only at ht this
        simp only [due,measure,put,Sum.elim_inr,List.tail_cons,total_cons]
        ring_nf at *; omega

theorem solve_spec (hp : Rules p g d θ) (h : Ready p d θ J V m x) :
    Partition p d θ J x (solve g d (θ,x)) ∧
    (P.solve g d).time (θ,x) ≤ amount p g d θ 0 x + (Panel.price p g d+200)*(2*active x)+100 := by
  have hm : measure ([x],[]) < 2*active x+1 := by simpa [measure] using Nat.lt_succ_of_le h.limit
  obtain ⟨q,he,ho,ht⟩ := loop_result P.fuel P.init (P.tick g d) (θ,x)
    (Correct p d θ J x) (Partition p d θ J x) measure (due p g d θ) (fun _ => 0)
    (fun _ => 40) (initial h) hm (advance hp)
  change conduct g d (θ,x) = .inr q at he
  change (P.conduct g d).time (θ,x)+0 ≤ _ at ht
  simp only [solve,P.solve,time_caseSum,he,Sum.elim_inr,id]
  refine ⟨ho,?_⟩
  have := Nat.mul_le_mul_left (Panel.price p g d+200) h.limit
  simp only [P.fuel,P.init,due,measure,total_cons,total_nil,binary,arg,fst,snd,time_seq,
    time_atom,WM.Machine.Op.steps,time_pair,nat_time,add_zero] at ht
  scalar_time; omega

end
end WM.Route.Shard
