import WeightedMatching.Transfer.Data
namespace WM.Route.Transfer
open Trie Cut Machine Machine.Code
noncomputable section
def effort (d : Plan) := (bits (config d)+1)*(height (config d)+1)
def unit (d : Plan) (m : Mass) := effort d * (volume m (vertices d)+1)

namespace P
abbrev Outlet := Plan × State × List Shipment
def inspect : Code ℝ (fun t : Plan × State => Transfer.inspect t.1 t.2) :=
  let x := arg.fst.snd.fst
  let v := arg.fst.snd.snd.snd
  ((x.pair ((arg.snd.seq Route.P.rows).pair arg.fst.snd.snd.fst)).pair
    (v.pair ((x.pair v).seq Cut.P.gather))).pair (arg.fst.fst.fst.pair arg.fst.fst.snd.fst)

def output : Code ℝ (fun t : Outlet => Transfer.decideResult t.1 t.2) :=
  let y := arg.snd.fst.seq Route.P.lost
  branch (y.len.binary arg.fst.fst.snd.snd .leI)
    ((y.pair (((arg.fst.snd.fst.pair (arg.snd.fst.fst.snd.snd.pair
      arg.fst.snd.snd.snd)).seq collect).pair arg.snd.snd)).inl)
    ((((arg.fst.pair arg.snd.fst).seq inspect).seq Scan.P.both).inr)

def send : Code ℝ (fun t : Plan × Source × Source => Transfer.send t.1 t.2.1 t.2.2) :=
  let x := arg.fst.snd.fst
  (x.pair (((nat 2).binary arg.snd.fst.len .mulI).pair
    (arg.snd.fst.pair ((x.pair arg.snd.snd).seq arrange)))).seq Route.P.route

def search : Code ℝ (fun t : Plan × Source × Source => Transfer.search t.1 t.2.1 t.2.2) :=
  (arg.fst.pair send).seq output

variable {d : Plan} {E : Edges} {m : Mass} {k : ℕ} {l r : Source} {s : State}
  {y : List Shipment}

theorem inspect_time (d : Plan) (s : State) :
    inspect.time (d,s) ≤
      600*(bits (config d)+1)*((points d).length+(listRows (config d) (points d)).length+1)+99 := by
  have := Cut.P.gather_time (config d) (points d)
  unfold inspect Route.P.rows; scalar_time; unfold config points at *; omega

theorem search_cut_time (g : Setup d E m k) (s : State) :
    Scan.P.both.time (Transfer.inspect d s) ≤ 4000*unit d m := by
  apply le_trans (Scan.P.both_time _)
  change 2000*((bits (config d)+1)*((points d).length+(gather (config d) (points d)).length+1))*(radius d+1) ≤ _
  have hh : radius d ≤ height (config d) := by have := g.length; omega
  calc
    _ ≤ 2000*((bits (config d)+1)*(volume m (vertices d)+volume m (vertices d)+1))*
          (height (config d)+1) := by
        have := g.length_le; have := g.edges_le; gcongr
    _ ≤ _ := by unfold unit effort; ring_nf; omega

theorem output_time (g : Setup d E m k) (hl : Offered (vertices d) m l)
    (hr : Offered (vertices d) m r)
    (h : Routed (config d) (vertices d) E l (Transfer.arrange (config d) r) s y) :
    output.time (d,s,y) ≤ 7000*unit d m := by
  have ht := inspect_time d s
  have hu := search_cut_time g s
  have hh := collect_time (config d) (room s) (points d)
  have hl' := h.marginals.1.length_eq
  have hr' := (collected g.layout g.nodup hr.inside h).length_eq
  rw [List.length_append,hl.size] at hl'
  rw [List.length_append,hr.size] at hr'
  have := len_le (W := ℝ) (arg.snd.fst.seq Route.P.lost) (d,s,y)
  have := g.length_le
  have := g.rows_le
  have := Nat.mul_le_mul_left (bits (config d)) g.length_le
  have := Nat.mul_le_mul_left (bits (config d)) g.rows_le
  apply le_trans (branch_sum _ _ _ _)
  simp only [arg,fst,snd,binary,time_atom,WM.Machine.Op.steps,time_pair,time_seq,time_inl,time_inr,
    unit,effort,config,points,room,Route.P.lost] at *
  ring_nf at *; omega

theorem send_time (g : Setup d E m k) (hl : Offered (vertices d) m l)
    (hr : Offered (vertices d) m r) : send.time (d,l,r) ≤ 106000*unit d m := by
  have := Route.P.route_time g.layout hl.inside (g.budget hl (Transfer.arrange (config d) r))
  have := len_le (W := ℝ) arg.snd.fst (d,l,r)
  have := arrange_time (config d) r
  unfold send
  simp only [arg,fst,snd,binary,time_atom,WM.Machine.Op.steps,time_pair,time_seq,nat_time,unit,effort,
    hl.size,hr.size,config] at *
  ring_nf at *; omega

theorem search_time (g : Setup d E m k) (hl : Offered (vertices d) m l)
    (hr : Offered (vertices d) m r) : search.time (d,l,r) ≤ 114000*unit d m := by
  have := send_time g hl hr
  have hh := output_time g hl hr (g.transit hl r)
  unfold search; scalar_time; generalize Transfer.send d l r = q at hh ⊢
  rcases q with ⟨s,y⟩; dsimp only at hh
  have hu : 0 < unit d m := by unfold unit effort; positivity
  omega

end P
end
end WM.Route.Transfer
