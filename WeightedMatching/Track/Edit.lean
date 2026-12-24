import WeightedMatching.Track.Replay
import WeightedMatching.Tabulate

namespace WM.Track
open Route.Refine Finset Machine Machine.Code
open Route.Patch (only)
open Layer (Base SetE Arc)
open Partition (Config)
noncomputable section

def Scene.initial (B : Base) (g : Save.Gains) : Scene := ⟨B.E,∅,g⟩
def seed (i : ℕ) : Place := ⟨only i,Save.empty⟩
def start (u : Config) (vs : List ℕ) (i : ℕ) : State :=
  (Partition.start u.1.1 u.2.2 i vs,Save.idle)
def init (u : Config) (vs : List ℕ) (i : ℕ) (l : List Notice) :=
  replay u (start u vs i,nil) l
def delete (u : Config) (e : Arc) (x : State) (l : List Notice) :=
  replay u (erase u.1.1 u.2.2 x e) l

def setup (n N : ℕ) := 5000*(n+1)*N
def deposit (n N : ℕ) := rate n*(16*n*N)
structure Done (B : Base) (k n : ℕ) (a : Scene) (p : Place) (d : Scene) (q : Place)
    (cost budget : ℕ) (y : Result) (time : ℕ) : Prop where
  valid : Valid B k n d q y.1
  frame : Frame B n a p d q y.2
  localCost : time+250*size B y.2+score B n q ≤ score B n p+cost
  childCost : small y.2+credit B k n d q ≤ credit B k n a p+budget

namespace P
def emptyLog {A : Type} : Code ℝ (fun _ : A => Track.nil) :=
  ((atom .nil).pair (atom .nil)).pair ((atom .nil).pair (atom .nil))
def start : Code ℝ (fun a : Config × List ℕ × ℕ => Track.start a.1 a.2.1 a.2.2) :=
  let w := arg.fst.fst.fst.pair arg.fst.snd.snd
  ((w.pair (arg.snd.snd.pair arg.snd.fst)).seq Partition.P.start).pair
    ((atom .empty).pair (atom .empty))
def init : Code ℝ (fun a : (Config × List ℕ) × ℕ × List Notice => Track.init a.1.1 a.1.2 a.2.1 a.2.2) :=
  let x := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst)).seq start
  (arg.fst.fst.pair ((x.pair emptyLog).pair arg.snd.snd)).seq replay
def delete : Code ℝ (fun a : (Config × Arc) × State × List Notice => Track.delete a.1.1 a.1.2 a.2.1 a.2.2) :=
  let w := arg.fst.fst.fst.fst.pair arg.fst.fst.snd.snd
  let y := (w.pair (arg.snd.fst.pair arg.fst.snd)).seq erase
  (arg.fst.fst.pair (y.pair arg.snd.snd)).seq replay

theorem init_time (u : Config) (vs : List ℕ) (i : ℕ) (l : List Notice) :
    init.time ((u,vs),i,l) ≤ replay.time (u,(Track.start u vs i,Track.nil),l)+
      1800*(u.1.1+1)*(vs.length+1) := by
  have := Partition.P.start_time u.1.1 u.2.2 i vs
  unfold init start emptyLog; scalar_time; ring_nf at *; omega
theorem delete_time (u : Config) (e : Arc) (x : State) (l : List Notice) :
    delete.time ((u,e),x,l) ≤ replay.time (u,Track.erase u.1.1 u.2.2 x e,l)+
      erase.time ((u.1.1,u.2.2),x,e)+80 := by
  unfold delete; scalar_time; omega
end P

variable {B : Base} {n k N i v c b t : ℕ} {a d : Scene} {p q : Place} {x : State} {r : Owners}
  {l : List Notice} {u : Config} {e : Arc} {vs : List ℕ} {g : Save.Gains} {y : Result}
theorem Step.done (h : Step B k n a p d q c b y t) :
    Done B k n a p d q (rate n*c) (quota k n*b) y t :=
  ⟨h.valid,h.frame,by have := h.localCost; omega,h.childCost⟩

theorem start_ok (hb : Ruler.Limits B n k N) (hu : Context B n (Scene.initial B g) u)
    (hd : vs.Nodup) (he : vs.toFinset=B.X) (hi : i<2^n) :
    Valid B k n (Scene.initial B g) (seed i) (start u vs i) := by
  rw [start,hu.bits,hu.gains]
  exact ⟨Partition.start_ok Subset.rfl hb.vertices hi hd he _,Save.empty_ok hb Subset.rfl _,
    Save.idle_ok hb.vertices _,Subset.rfl,empty_subset _⟩

theorem init_spec (hb : Ruler.Limits B n k N) (hu : Context B n (Scene.initial B g) u)
    (hd : vs.Nodup) (he : vs.toFinset=B.X) (hi : i<2^n) (ht : Trace B.X n (only i) l r) :
    ∃ c, Done B k n (Scene.initial B g) (seed i) (Scene.initial B g) ⟨r,c⟩ (setup n N) 0
      (init u vs i l) (P.init.time ((u,vs),i,l)) := by
  have hx := start_ok hb hu hd he hi
  obtain ⟨c,hv,hf,hm,hs⟩ := replay_spec (y:=(start u vs i,nil)) hb hu ht hx (reflexive ..)
  refine ⟨c,hv,hf,?_,by simpa [init] using hs⟩
  have hp := hb.pos
  have hh := hb.cover
  rw [← he,List.toFinset_card_of_nodup hd] at hh
  have := Nat.mul_le_mul_left (1800*(n+1)) (show vs.length+1 ≤ 2*N by omega)
  have h := P.init_time u vs i l; rw [hu.bits] at h
  simp only [setup,init,size_nil,mul_zero] at hm ⊢
  ring_nf at this h ⊢; omega

theorem Valid.delete (hx : Valid B k n a p x) (hb : Ruler.Limits B n k N)
    (hu : Context B n (a.erase e) u) (he : e ∈ a.H) (ht : Trace B.X n p.r l r) :
    ∃ c, Done B k n a p (a.erase e) ⟨r,c⟩ (rate n) 0 (Track.delete u e x l)
      (P.delete.time ((u,e),x,l)) := by
  obtain ⟨s,h⟩ := hx.erase hb he
  obtain ⟨c,hv,hf,hm,hs⟩ := replay_spec (q:=⟨p.r,s⟩) (y:=Track.erase n a.g x e) hb hu ht h.valid h.frame
  have hy := h.localCost; have ht := h.childCost
  have hh := P.delete_time u e x l
  simp only [Track.delete,hu.bits,hu.gains,Scene.erase] at hh hs ht ⊢
  exact ⟨c,hv,hf,by omega,by omega⟩

theorem credit_zero (B : Base) (k n : ℕ) (g : Save.Gains) (i : ℕ) :
    credit B k n (Scene.initial B g) (seed i)=0 := by
  simp [credit,Scene.initial,seed,Save.risk_eq (empty_subset B.X)]
theorem score_seed (hb : Ruler.Limits B n k N) (hh : B.X.card ≤ 2^n) (i : ℕ) :
    score B n (seed i) ≤ deposit n N := by
  apply Nat.mul_le_mul_left
  simp only [funds,seed,Save.bank_empty,add_zero]
  have hu := reserve_bound hh (only i) (Partition.weight B)
  rw [Partition.total] at hu
  have := hb.cover
  have := Nat.mul_le_mul_left n (show B.X.card+2*B.E.card ≤ 2*N by omega)
  ring_nf at this hu ⊢; omega
end
end WM.Track
