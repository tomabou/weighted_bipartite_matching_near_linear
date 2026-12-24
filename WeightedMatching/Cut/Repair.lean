import WeightedMatching.Cut.Local

namespace WM.Route.Cut
open Machine Machine.Code Trie
noncomputable section

abbrev Config := (Settings × Source × Slots × T ℕ) × ℕ × ℕ × ℕ
abbrev Output := (Source × List Shipment) ⊕ List ℕ

def repair (a : Config) : Output :=
  let r := route (a.1.1,0,a.1.2.1,a.1.2.2.1)
  if decide ((lost r.1).length ≤ a.2.1) then .inl (lost r.1,r.2)
  else .inr (localSide ((a.1.1,r.1,a.1.2.2.2),a.2.2))

structure Ready (x : Settings) (V : Verts) (E : Edges) (l : Source) (t : Slots)
    (w : T ℕ) (A b k R : ℕ) : Prop where
  layout : Layout x V E
  mode : erase x = false
  inside : Within V l
  measure : ∀ v ∈ V, lookup (bits x) w v 1 = free x t v
  positive : ∀ v ∈ V, 0 < free x t v
  rows : ∀ v ∈ V, (row x v).length ≤ free x t v
  supply : Dominated V (free x t) A (freq l)
  capacity : 2*b*A ≤ Route.capacity x
  range : Range V E (free x t) 1 b k R
  radius : R ≤ height x
  small : 2*l.length ≤ volume (free x t) V

structure Success (x : Settings) (V : Verts) (E : Edges) (l : Source) (t : Slots)
    (z : ℕ) (u : Source) (y : List Shipment) : Prop where
  lost : u.length ≤ z
  supply : (u ++ y.map startOf).Perm l
  used : ∀ v ∈ V, freq (y.map endOf) v ≤ free x t v
  inside : Within V (y.map endOf)
  routes : Routes E y (capacity x)
  size : mass y ≤ height x*l.length

def Result (x : Settings) (V : Verts) (E : Edges) (l : Source) (t : Slots)
    (A b z : ℕ) (o : Output) : Prop :=
  o.elim (fun p => Success x V E l t z p.1 p.2) (fun u =>
    Scan.Found V E (free x t) b u ∧ z < A*volume (free x t) u.toFinset ∧
      volume (free x t) u.toFinset ≤ l.length)

variable {x : Settings} {V : Verts} {E : Edges} {l : Source} {t : Slots} {s : State}
  {A b k R z : ℕ} {w : T ℕ} {y : List Shipment}

theorem Ready.budget (h : Ready x V E l t w A b k R) : Budget x V t 0 := by
  refine ⟨fun _ => 0,by simp,fun v hv => ?_⟩
  have := h.positive v hv
  have := h.rows v hv
  unfold free at *
  omega

theorem sent_success (h : Routed x V E l t s y) (hz : (lost s).length ≤ z) :
    Success x V E l t z (lost s) y := by
  refine ⟨hz,h.marginals.1,?_,?_,h.paths.routes,
    h.paths.total.trans (Nat.mul_le_mul_left _ h.sent_le)⟩
  · intro v hv
    rw [freq_perm h.paths.dst,end_count h.ok hv]
    omega
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (h.paths.dst.mem_iff.mp ha)
    exact (h.ok.actions.entries _ hp).2.1

theorem Ready.failed (h : Ready x V E l t w A b k R) (hs : Ok x V E l t s)
    (hz : z < (lost s).length) :
    Result x V E l t A b z (.inr (localSide ((x,s,w),b,R))) := by
  have hl := forward_lower h.inside hs h.supply 0
  have hc := local_cut hs h.layout h.mode h.inside h.supply h.capacity h.range h.radius
    h.small (Nat.zero_le _ |>.trans_lt hz)
  have hr := region_covers h.layout hs h.measure h.radius b
  have hf := hr.found hc (Nat.pos_of_mul_pos_left ((Nat.zero_le _ |>.trans_lt hz).trans_le hl))
  refine ⟨hf.1,hz.trans_le (hl.trans (Nat.mul_le_mul_left _ (volume_mono _ hf.2))),?_⟩
  have hh := (hr.probe hc).1
  unfold localSide
  dsimp only [focus]
  rw [Scan.run,hr.vertices_eq hh.le]
  exact occupied hs (hh.le.trans h.radius)

theorem Ready.correct (h : Ready x V E l t w A b k R) (z : ℕ) :
    Result x V E l t A b z (repair ((x,l,t,w),z,b,R)) := by
  have hr := routed h.layout h.inside h.budget
  simp only [repair,decide_eq_true_eq]
  split
  · next hz => exact sent_success hr hz
  · next hz => exact h.failed hr.ok (lt_of_not_ge hz)

namespace P
def run : Code ℝ (fun x : Config => route (x.1.1,0,x.1.2.1,x.1.2.2.1)) :=
  (arg.fst.fst.pair ((atom .zeroI).pair (arg.fst.snd.fst.pair arg.fst.snd.snd.fst))).seq Route.P.route

def repair : Code ℝ Cut.repair :=
  run.extend (branch (((arg.snd.fst.seq Route.P.lost).len).binary arg.fst.snd.fst .leI)
    (((arg.snd.fst.seq Route.P.lost).pair arg.snd.snd).inl)
    ((((arg.fst.fst.fst.pair (arg.snd.fst.pair arg.fst.fst.snd.snd.snd)).pair
      arg.fst.snd.snd).seq localSide).inr))

theorem repair_time (h : Ready x V E l t w A b k R) (z : ℕ) :
    repair.time ((x,l,t,w),z,b,R) ≤ 47000*(bits x+1)*(height x+1)*(l.length+1) := by
  have hs := (solved h.layout h.inside h.budget).1
  have ht := Route.P.route_time h.layout h.inside h.budget
  have hc := hs.count
  have hh := localSide_time h.layout hs h.positive h.rows w b R
  have hm := Nat.mul_le_mul_left (750*(bits x+1)) (journal_bound x 0 l t)
  have hb := Nat.mul_le_mul_left (4000*(bits x+1)*(l.length+1)) (Nat.add_le_add_right h.radius 1)
  let a : Config := ((x,l,t,w),z,b,R)
  have hu := len_le (W := ℝ) (arg.snd.fst.seq Route.P.lost) (a,route (x,0,l,t))
  unfold repair run
  scalar_time
  split <;> simp only [arg,fst,snd,a,Route.P.lost,route,time_seq,time_atom,WM.Machine.Op.steps,lost] at * <;>
    ring_nf at * <;> omega
end P

end
end WM.Route.Cut
