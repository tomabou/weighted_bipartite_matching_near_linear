import WeightedMatching.Canopy.Family
namespace WM.Canopy
open Route.Refine Finset Machine Machine.Code
open Layer (Base Arc)
open Track (Scene Place)
open Tower (Profile Messages Changes level)
open Partition (Config)
noncomputable section

abbrev Init := (ℕ × Config) × List ℕ × Messages
abbrev Del := (ℕ × Config × Arc) × Stack × Messages
def msg (m : Messages) (i : ℕ) := slot i m []
def label (vs : List ℕ) (i : ℕ) := if decide (i=0) then Tower.first vs else 0
def seed (vs : List ℕ) : Ladder := fun i => Track.seed (label vs i)
def init (h : ℕ) (u : Config) (vs : List ℕ) (m : Messages) :=
  tab h fun i => Track.init u vs (label vs i) (msg m i)
def delete (h : ℕ) (u : Config) (e : Arc) (x : Stack) (m : Messages) :=
  tab h fun i => Track.delete u e (state x i) (msg m i)
def startCost (n h N : ℕ) := h*Track.setup n N+overhead h

namespace P
def msg : Code ℝ (fun a : Messages × ℕ => Canopy.msg a.1 a.2) :=
  (arg.snd.pair (arg.fst.pair (atom .nil))).seq nth
def label : Code ℝ (fun a : List ℕ × ℕ => Canopy.label a.1 a.2) :=
  branch (arg.snd.binary (atom .zeroI) .eqI) (arg.fst.seq Tower.P.first) (atom .zeroI)
def initAt : Code ℝ (fun a : Init × ℕ =>
    Track.init a.1.1.2 a.1.2.1 (Canopy.label a.1.2.1 a.2) (Canopy.msg a.1.2.2 a.2)) :=
  let k := (arg.fst.snd.fst.pair arg.snd).seq label
  let l := (arg.fst.snd.snd.pair arg.snd).seq msg
  ((arg.fst.fst.snd.pair arg.fst.snd.fst).pair (k.pair l)).seq Track.P.init
def deleteAt : Code ℝ (fun a : Del × ℕ =>
    Track.delete a.1.1.2.1 a.1.1.2.2 (Canopy.state a.1.2.1 a.2) (Canopy.msg a.1.2.2 a.2)) :=
  let x := (arg.fst.snd.fst.pair arg.snd).seq state
  let l := (arg.fst.snd.snd.pair arg.snd).seq msg
  (arg.fst.fst.snd.pair (x.pair l)).seq Track.P.delete
def init : Code ℝ (fun a : Init => Canopy.init a.1.1 a.1.2 a.2.1 a.2.2) := arg.fst.fst.tabulate initAt
def delete : Code ℝ (fun a : Del => Canopy.delete a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) :=
  arg.fst.fst.tabulate deleteAt

theorem msg_time (m : Messages) (i : ℕ) : msg.time (m,i) ≤ 15*i+60 := by
  have := nth_time (W:=ℝ) i m []; unfold msg; scalar_time; omega
theorem label_time (vs : List ℕ) (i : ℕ) : label.time (vs,i) ≤ 40 := by
  unfold label Tower.P.first; scalar_time; split <;> omega
theorem initAt_time (h : ℕ) (u : Config) (vs : List ℕ) (m : Messages) (i : ℕ) :
    initAt.time (((h,u),vs,m),i) ≤ Track.P.init.time ((u,vs),Canopy.label vs i,Canopy.msg m i)+40*i+450 := by
  have := label_time vs i; have := msg_time m i; unfold initAt; scalar_time; omega
theorem deleteAt_time (h : ℕ) (u : Config) (e : Arc) (x : Stack) (m : Messages) (i : ℕ) :
    deleteAt.time (((h,u,e),x,m),i) ≤ Track.P.delete.time ((u,e),Canopy.state x i,Canopy.msg m i)+40*i+450 := by
  have := state_time x i; have := msg_time m i; unfold deleteAt; scalar_time; omega
end P

variable {B : Base} {n k N h i : ℕ} {a : Scene} {p : Ladder} {x : Stack}
  {u : Config} {e : Arc} {vs : List ℕ} {g : Save.Gains} {m : Messages} {rs qs : Profile}

theorem trace_at {X : Route.Verts} (ht : Changes X n rs m qs) (i : ℕ) (hi : i<rs.length) :
    Trace X n (level rs i) (msg m i) (level qs i) := by
  induction ht generalizing i with
  | nil => simp at hi
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem label_eq (vs : List ℕ) (h i : ℕ) :
    Route.Patch.only (label vs i)=level (Route.Patch.only (Tower.first vs)::Tower.zeroes h) i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp [label,Tower.zeroes,level,List.getElem?_replicate]
    split <;> rfl

theorem Levels.delete (hx : Levels B k n h a p x) (hb : Ruler.Limits B n k N)
    (hu : Track.Context B n (a.erase e) u) (he : e ∈ a.H)
    (ht : Changes B.X n (profile h p) m qs) (hl : qs.length=h) :
    ∃ q, profile h q=qs ∧ Output B k n h a p (a.erase e) q (expense n h) 0 (Canopy.delete h u e x m)
      (P.delete.time ((h,u,e),x,m)) := by
  have hh (i : ℕ) (hi : i<h) := (hx i hi).delete hb hu he
    (show Trace B.X n (p i).r (msg m i) (level qs i) by
      rw [← level_eq p hi]; exact trace_at ht i (by simpa))
  obtain ⟨q,ha,hy⟩ := pack_exists (r:=level qs) arg.fst.fst P.deleteAt ((h,u,e),x,m)
    rfl (by scalar_time; omega) (fun i _ => P.deleteAt_time h u e x m i) hh
  rw [mul_zero] at hy
  exact ⟨q,profile_eq hl (fun i _ => ha i),hy⟩

theorem init_spec (hb : Ruler.Limits B n k N)
    (hu : Track.Context B n (Scene.initial B g) u) (hd : vs.Nodup) (he : vs.toFinset=B.X)
    (ht : Changes B.X n (Route.Patch.only (Tower.first vs)::Tower.zeroes h) m qs) (hl : qs.length=h+1) :
    ∃ q, profile (h+1) q=qs ∧ Output B k n (h+1) (Scene.initial B g) (seed vs) (Scene.initial B g)
      q (startCost n (h+1) N) 0 (init (h+1) u vs m) (P.init.time ((h+1,u),vs,m)) := by
  have hh (i : ℕ) (hi : i<h+1) := Track.init_spec hb hu hd he
    (i:=label vs i) (by
      unfold label; split
      · exact (Tower.leaf_trace hb.vertices hb.nonempty hd he).1
      · exact pow_pos (by decide) _)
    (show Trace B.X n (Route.Patch.only (label vs i)) (msg m i) (level qs i) by
      rw [label_eq vs h i]; exact trace_at ht i (by simpa [Tower.zeroes] using hi))
  obtain ⟨q,ha,hy⟩ := pack_exists (h:=h+1) (r:=level qs) (p:=seed vs) arg.fst.fst P.initAt ((h+1,u),vs,m)
    rfl (by scalar_time; omega) (fun i _ => P.initAt_time (h+1) u vs m i) hh
  rw [mul_zero] at hy
  exact ⟨q,profile_eq hl (fun i _ => ha i),hy⟩
end
end WM.Canopy
