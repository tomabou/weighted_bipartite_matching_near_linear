import WeightedMatching.Route.Amortized

/-! §11.2 — integer flow, residual certificate and walk decomposition. -/
namespace WM.Route
open Machine Machine.Code Trie
noncomputable section
variable {x : Settings} {V : Verts} {E : Edges} {l : Source} {t : Slots} {s : State}
  {B : ℕ} {y : List Shipment}

def route (a : Input) :=
  let s := solve a
  (s,decompose a.1 (flow s) (sent s))

structure Routed (x : Settings) (V : Verts) (E : Edges) (l : Source) (t : Slots)
    (s : State) (y : List Shipment) : Prop where
  ok : Ok x V E l t s
  done : todo s = []
  paths : Paired x E (sent s) y

theorem Routed.sent_le (hr : Routed x V E l t s y) :
    (sent s).length ≤ l.length := by have := hr.ok.count; omega

theorem Routed.marginals (hr : Routed x V E l t s y) :
    (lost s ++ y.map startOf).Perm l ∧
    ∀ v ∈ V, (used y v ++ slots x (room s) v).Perm (slots x t v) := by
  have hh := hr.ok.supply
  rw [hr.done,List.nil_append] at hh
  refine ⟨(hr.paths.src.append_left _).trans hh,?_⟩
  intro v hv
  rw [hr.ok.demand _ hv]
  have he : ∀ l : List Shipment, used l v =
      (segment Prod.fst (l.map endOf) v).map Prod.snd := by
    intro p; simp [used,segment,List.filter_map,Function.comp_def]
  rw [he,he]
  exact (((hr.paths.dst.filter _).map _).trans (List.reverse_perm _).symm).append_right _

theorem routed (g : Layout x V E) (hl : ∀ a ∈ l, a.1 ∈ V) (hb : Budget x V t B) :
    Routed x V E l t (route (x,B,l,t)).1 (route (x,B,l,t)).2 := by
  simp only [route]
  have h := (solved g hl hb).1
  have he := (solved g hl hb).2
  exact ⟨h,he,h.actions.paired g h.valid⟩

namespace P

def decompose : Code ℝ (fun a : LogInput => Route.decompose a.1 a.2.1 a.2.2) :=
  (arg.fst.fst.fst.pair ((arg.snd.snd.map arg.snd.fst).pair
    ((arg.snd.snd.map arg.snd.snd.fst).pair enumerate))).seq Break.P.solve

def route : Code ℝ Route.route :=
  solve.extend (arg.snd.pair ((arg.fst.fst.pair
    ((arg.snd.seq flow).pair (arg.snd.seq sent))).seq decompose))

theorem decompose_time {f : Flow} {u : List Shipment} (g : Layout x V E) (h : LogOf x V E f u) :
    decompose.time (x,f,u) ≤ 3600*(bits x+1)*(height x+1)*(u.length+1) := by
  have := enumerate_time g h
  have hm := map_le (W := ℝ) arg.snd.snd arg.snd.fst (x,f,u) 5 (by intros; scalar_time; omega)
  have hn := map_le (W := ℝ) arg.snd.snd arg.snd.snd.fst (x,f,u) 7 (by intros; scalar_time; omega)
  have hd := Break.P.solve_time (bits x) (u.map fun a => a.1) (u.map fun a => a.2.1) (Route.enumerate x f u)
  have := Nat.mul_le_mul_left (1200*(bits x+1)) (h.enum_length g)
  rw [decompose,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left hd _) _)
  simp only [bits,arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair,List.length_map] at *
  ring_nf at *
  omega

theorem route_time (g : Layout x V E) (hl : ∀ a ∈ l, a.1 ∈ V) (hb : Budget x V t B) :
    route.time (x,B,l,t) ≤ 35000*(bits x+1)*(height x+1)*(B+l.length+1) := by
  have ho := (solved g hl hb).1
  have := decompose_time g ho.actions
  have := linear_time x B l t
  have hm := Nat.mul_le_mul_left (3600*(bits x+1)*(height x+1))
    (show (Route.sent (Route.solve (x,B,l,t))).length+1 ≤ l.length+1 by have := ho.count; omega)
  unfold route flow sent; scalar_time
  unfold Route.flow Route.sent at *
  ring_nf at *
  omega

end P

end
end WM.Route
