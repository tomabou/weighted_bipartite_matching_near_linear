import WeightedMatching.Greedy.Build

namespace WM.Route.Greedy.P
open Machine Machine.Code Trie
noncomputable section

abbrev Each := Stage × Request
abbrev Ready := Each × Settings
abbrev Done := Ready × State

def problem : Code ℝ (fun a : Ready => Greedy.problem a.1.1 a.2 a.1.2) :=
  arg.snd.pair
    ((arg.fst.fst.fst.snd.snd.binary ((nat 2).binary arg.fst.fst.snd.len .mulI) .plusI).pair
      ((arg.fst.snd.fst.fst.seq tokens).pair
        ((arg.fst.fst.fst.fst.pair arg.fst.snd.fst.snd).seq goals)))

def trim : Code ℝ (fun a : Done => Greedy.trim a.1.2 a.2 a.1.1.2) :=
  (((arg.snd.seq Route.P.lost).map arg.snd.fst).pair
    (((arg.fst.snd.pair arg.snd).pair arg.fst.fst.snd.fst.snd).seq unused)).pair
  ((arg.snd.seq Route.P.sent).append arg.fst.fst.snd.snd)

def search : Code ℝ (fun a : Ready => solve (Greedy.problem a.1.1 a.2 a.1.2)) :=
  problem.seq Route.P.solve

def finish : Code ℝ (fun a : Ready =>
    let s := solve (Greedy.problem a.1.1 a.2 a.1.2)
    (Greedy.trim a.2 s a.1.2,a.2,s)) :=
  search.extend (trim.pair (arg.fst.snd.pair arg.snd))

def offer : Code ℝ (fun a : Each => Greedy.offer a.1 a.2) :=
  (arg.fst.seq settings).extend finish

def spare : Code ℝ (fun a : Report × Edge => Greedy.spare a.1 a.2) :=
  ((arg.fst.snd.fst.pair
    ((arg.fst.snd.snd.seq Route.P.flow).pair (arg.snd.pair (atom (.flag true))))).seq
      Route.P.units).binary arg.fst.snd.fst.fst.snd.snd.fst .eqI

def update : Code ℝ (fun a : Report × List Edge => Greedy.update a.2 a.1) :=
  arg.snd.filter ((arg.fst.fst.pair arg.snd).seq spare)

variable {n H z : ℕ} {l : List Edge} {x : Settings} {V : Verts} {r : Request}

theorem problem_time (a : Stage) (r : Request) (x : Settings) :
    problem.time ((a,r),x) ≤ (382*a.1.1+211)*r.1.2.length + 50*r.1.1.length+
      15*a.2.length+130 := by
  have := goals_time a.1.1 r.1.2
  have := tokens_time r.1.1
  have := len_le (W := ℝ) arg.fst.fst.snd ((a,r),x)
  unfold problem
  simp only [arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,nat_time] at *
  omega

theorem trim_time (a : Stage) (r : Request) (x : Settings) (s : State) :
    trim.time (((a,r),x),s) ≤ 48*(lost s).length+(151*bits x+147)*r.1.2.length+
      38*(sent s).length+100 := by
  have := unused_time x s r.1.2
  have := map_le (W := ℝ) (arg.snd.seq Route.P.lost) arg.snd.fst (((a,r),x),s) 5
    (by intros; scalar_time; omega)
  have := append_le (W := ℝ) (arg.snd.seq Route.P.sent) arg.fst.fst.snd.snd (((a,r),x),s)
  unfold trim Route.P.sent Route.P.lost at *
  simp only [arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps,lost,sent] at *
  omega

theorem finish_time (g : Graph n V l) (hr : Legal V r) (hs : V.card ≤ z) (H : ℕ) :
    finish.time ((((n,H,z),l),r),Greedy.settings ((n,H,z),l)) ≤
      63000*(n+1)*(H+1)*(z+l.length+1) := by
  let x := Greedy.settings ((n,H,z),l)
  let a : Stage := ((n,H,z),l)
  let t := Greedy.goals n r.1.2
  have hz := g.budget (H := H) (b := true) (C := 1) t hs
  have hl := g.layout (C := 1) (by decide) H true
  have ho := (solved hl hr.tokens hz).1.count
  have ht := Route.P.linear_time x (z+2*l.length) (Greedy.tokens r.1.1) t
  have hp := problem_time a r x
  have hm := trim_time a r x (solve (Greedy.problem a x r))
  have hs' := hr.size.trans hs
  have := Nat.mul_le_mul_left (n+1) hs'
  have := Nat.mul_le_mul_left (31000*(n+1)*(H+1)) (show
      z+2*l.length+r.1.1.length+1 ≤ 2*(z+l.length+1) by omega)
  unfold finish search; scalar_time
  simp only [a,t,x,Greedy.problem,Greedy.settings,Greedy.make,bits,height,
    Greedy.tokens,List.length_map] at *
  ring_nf at *
  omega

theorem offer_time (g : Graph n V l) (hr : Legal V r) (hs : V.card ≤ z) (H : ℕ) :
    offer.time (((n,H,z),l),r) ≤ 65000*(n+1)*(H+1)*(z+l.length+1) := by
  have := finish_time g hr hs H
  have := settings_time n H z l
  unfold offer; scalar_time; ring_nf at *; omega

theorem spare_time (q : Report) (e : Edge) :
    spare.time (q,e) ≤ 151*bits q.2.1+145 := by
  have := Route.P.units_time q.2.1 (flow q.2.2) (e,true)
  unfold spare Route.P.flow; scalar_time; unfold flow at *; omega

theorem update_time (q : Report) (l : List Edge) :
    update.time (q,l) ≤ (151*bits q.2.1+205)*l.length+9 := by
  apply le_trans (filter_le _ _ _ (151*bits q.2.1+156) ?_)
  · scalar_time; ring_nf; omega
  · intro e _
    have := spare_time q e
    scalar_time; omega

end
end WM.Route.Greedy.P
