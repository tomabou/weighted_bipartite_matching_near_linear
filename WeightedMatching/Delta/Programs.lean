import WeightedMatching.Delta.Copy
namespace WM.Delta.P
open Layer (Arc SetE)
open Canopy (Stack)
open Node (Params Look Record)
open Machine Machine.Code
noncomputable section
abbrev Request := Flow.P.Input × List ℕ × Prices × Edits

def emit : Code ℝ (fun a : ℕ × Record => Delta.emit a.1 a.2) :=
  let v := arg.fst
  let j := (nat 2).binary v .mulI
  let w := arg.snd.fst
  let e := (j.pair (v.pair (arg.snd.snd.snd.pair (atom .zero)))).pair w
  branch (w.binary (atom .zero) .le) (atom .nil) (e.binary (atom .nil) .cons)
def link : Code ℝ (fun a : Look => Delta.link a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  (arg.snd.pair (Node.P.inspect.seq Flow.P.record)).seq emit
def list : Code ℝ (fun a : Params × List ℕ => Delta.list a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  arg.snd.flatMap ((arg.fst.fst.pair arg.snd).seq link)
def links : Code ℝ (fun a : Flow.P.Input × List ℕ =>
    Delta.links a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) :=
  let x := arg.fst.fst.pair arg.fst.snd.fst
  let y := arg.fst.fst.pair arg.fst.snd.snd
  ((x.pair arg.snd).seq list).pair ((y.pair arg.snd).seq list)
def join : Code ℝ (fun a : Edits × Edits => Delta.join a.1 a.2) :=
  (arg.fst.fst.append arg.snd.fst).pair (arg.fst.snd.append arg.snd.snd)
def send : Code ℝ (fun a : Request =>
    Delta.send a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1 a.2.2.1 a.2.2.2) :=
  let q := (arg.fst.pair arg.snd.fst).seq links
  let p := ((arg.fst.fst.fst.pair arg.snd.snd.fst).pair arg.snd.snd.snd).seq rename
  (q.pair p).seq join

theorem emit_time (u : ℕ) (a : Record) : emit.time (u,a) ≤ 90 := by
  unfold emit; scalar_time; simp only [nat_time]; split <;> omega
theorem link_time {n h u : ℕ} (x : Stack) (hu : u ∈ Atlas.grid h n) :
    link.time (((n,h),x),u) ≤ 2200*(n+h+1) := by
  have := Node.P.inspect_time n h x u hu
  have := Flow.P.record_time (Node.inspect n h x u)
  have := emit_time u (Node.record (Node.inspect n h x u))
  unfold link; scalar_time; omega
theorem list_time {n h : ℕ} {l : List ℕ} (x : Stack) (hl : Save.onList (Atlas.grid h n) l) :
    list.time (((n,h),x),l) ≤ 2400*(n+h+1)*l.length+10 := by
  unfold list; apply le_trans (flatMap_le _ _ _ (2230*(n+h+1)) 1 ?_)
  · scalar_time; ring_nf; omega
  · intro u hu; have := link_time x (hl u hu)
    refine ⟨by scalar_time; omega,?_⟩
    simp only [Delta.link,Delta.emit]; split <;> simp
theorem links_time {n h : ℕ} {l : List ℕ} (x y : Stack) (hl : Save.onList (Atlas.grid h n) l) :
    links.time (((n,h),x,y),l) ≤ 4800*(n+h+1)*l.length+85 := by
  have := list_time x hl; have := list_time y hl; unfold links; scalar_time; ring_nf at *; omega
theorem join_time (p q : Edits) : join.time (p,q) ≤ 38*cost p+45 := by
  have ha := (arg (Γ:=Edits × Edits) (W:=ℝ)).fst.fst.append_le arg.snd.fst (p,q)
  have hb := (arg (Γ:=Edits × Edits) (W:=ℝ)).fst.snd.append_le arg.snd.snd (p,q)
  simp only [cost,join,arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps] at *; omega
theorem send_time {n h : ℕ} {l : List ℕ} (x y : Stack) (p : Prices) (d : Edits)
    (hl : Save.onList (Atlas.grid h n) l) :
    send.time (((n,h),x,y),l,p,d) ≤ 4900*(n+h+1)*(l.length+cost d+1) := by
  have := links_time x y hl
  have := rename_time n p d
  have hj := join_time (Delta.links n h x y l) (Delta.rename (Atlas.copy (Delta.price n p)) d)
  have hc : cost (Delta.links n h x y l)≤2*l.length := by
    have := Delta.length n h x l; have := Delta.length n h y l; simp only [cost,Delta.links]; omega
  unfold send; scalar_time; ring_nf at *; omega

end
end WM.Delta.P
