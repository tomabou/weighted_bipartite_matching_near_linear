import WeightedMatching.Block.Track
namespace WM.Route.Block
open Cut Refine Finset Machine Machine.Code
noncomputable section

def input (a : Setup) (D : Directory) (t : Board) (i : ℕ) : Input := ((a.index,D),t,i)
def restore (a : Setup) := a.pending+22*a.n+300
variable {a : Setup} {z : World} {s r : Owners} {t b : Board} {l : List ℕ} {i : ℕ}
  {w : List Notice} {v : Split} {c k j : ℕ} {x : Packet} {D : Directory}

theorem tick_time (a : Setup) (D : Directory) (t b : Board) (i j : ℕ) (l : List ℕ) (r : List Notice) :
    let q := (b,j::l,r)
    let x := ((a.index,D),a.get b j)
    (P.tick a.g a.d).time (input a D t i,q) ≤ (P.serve a.g a.d).time x+
      P.push.time ((a.n,q,j),serve a.g a.d x)+151*a.n+22*a.d+450 :=
  P.tick_time _ _ _ _ _ _ _
theorem tick_eq (a : Setup) (D : Directory) (t b : Board) (i j : ℕ) (l : List ℕ) (r : List Notice) :
    let q := (b,j::l,r)
    tick a.g a.d (input a D t i,q) = .inl
      (push ((a.n,q,j),serve a.g a.d ((a.index,D),a.get b j))) := rfl

variable (hd : a.d ≤ a.n) (hz : Sized a z) (hi : Index a.n z.X z.r D)
include hd hz hi

theorem step (i : ℕ) (q : Queue) (h : Invariant a z s t q) :
    Continues (Invariant a z s t) (fun y => ResultOK a z s t (y.1,y.2.reverse))
      (rank z) (pay a) (due a) (fun _ => 60) q
      ((P.tick a.g a.d).time (input a D t i,q)) (tick a.g a.d (input a D t i,q)) := by
  rcases q with ⟨b,_|⟨j,l⟩,r⟩
  · obtain ⟨s',hv,hp⟩ := h
    exact ⟨⟨s',hv,hp⟩,by
      have := P.last_time a.g a.d (input a D t i) b r
      simp only [due,pay,List.length_nil]; omega⟩
  obtain ⟨s',hv,hp⟩ := h
  dsimp only at hv hp
  have hj := hv.ids j List.mem_cons_self
  have hf := hv.space hz
  have hr := serve_spec hz hi (fiber_sub _ _ _) (hv.rows _ hj)
  have ht := tick_time a D t b i j l r
  rw [tick_eq]
  dsimp only at hr ht
  cases he : serve a.g a.d ((a.index,D),a.get b j) with
  | inl y =>
    rw [he] at hr ht
    cases hr with
    | steady hy hm hc =>
      refine ⟨stable hz hv hp hy hm,by simp [rank,push,replace],?_⟩
      have := replace_total hf hj y a.value
      have := P.push_left a.n j (b,j::l,r) y
      simp only [push,Sum.elim_inl,pay,List.tail_cons,List.length_cons,mul_add,mul_one,
        Setup.pending,Setup.bank]
      omega
  | inr u =>
    rw [he] at hr ht
    cases hr with
    | fork hb hc =>
      obtain ⟨ho,hh⟩ := divided hz hv hp hb
      refine ⟨ho,hh,?_⟩
      have := fork_total hf hj u a.value
      have := P.push_right a.n j (b,j::l,r) u
      have := hb.time
      simp only [push,Sum.elim_inr,pay,List.tail_cons,List.length_cons,mul_add,mul_one,Setup.bank]
      omega

theorem solve_spec (h : Valid a z s t [i]) :
    let u := input a D t i
    let y := solve a.g a.d u
    ResultOK a z s t y ∧
      (P.solve a.g a.d).time u + a.bank y.1 ≤ a.bank t + restore a := by
  let u := input a D t i
  have hh : rank z (start u) < fuel u := by
    change 2*(z.X.card-t.1)+1 < 2*2^a.n+2
    have := hz.size; omega
  obtain ⟨y,he,ho,ht⟩ := loop_result P.fuel P.start (P.tick a.g a.d) u (Invariant a z s t)
    (fun y => ResultOK a z s t (y.1,y.2.reverse)) (rank z) (pay a) (due a) (fun _ => 60)
    (initial h) hh (step hd hz hi _)
  change run a.g a.d u = .inr y at he
  change (P.run a.g a.d).time u + due a y ≤ _ at ht
  change ResultOK a z s t (solve a.g a.d u) ∧ (P.solve a.g a.d).time u + a.bank (solve a.g a.d u).1 ≤ _
  simp only [P.solve,solve,time_caseSum,he,Sum.elim_inr]
  refine ⟨ho,?_⟩
  have hu : P.fuel.time u+P.start.time u ≤ 22*a.n+120 := P.init_time _
  have hr := rev_le (W := ℝ) (l := fun r : Input × Result => r.2.2) arg.snd.snd (u,y)
  have hp : pay a (start u) = a.bank t + a.pending := by simp [start,u,input,pay]
  rw [hp,due] at ht
  unfold restore; scalar_time
  simp only [snd,arg,time_seq,time_atom,WM.Machine.Op.steps] at hr; omega

end
end WM.Route.Block
