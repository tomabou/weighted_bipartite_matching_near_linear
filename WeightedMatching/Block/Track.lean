import WeightedMatching.Block.Queue
namespace WM.Route.Block
open Cut Refine Finset Machine Machine.Code

def Progress (a : Setup) (z : World) (s : Owners) (t : Board) (r : Owners)
    (b : Board) (w : List Notice) :=
  Trace z.X a.n (s ∘ z.r) w (r ∘ z.r) ∧
  ∃ k, z.loss r=z.loss s+k ∧ a.volume b=a.volume t+2*a.θ*k ∧
    Repair.ratio a.p*k+a.potential b ≤ a.potential t

def Invariant (a : Setup) (z : World) (s : Owners) (t : Board) (q : Queue) :=
  ∃ r, Valid a z r q.1 q.2.1 ∧ Progress a z s t r q.1 q.2.2.reverse
def rank (z : World) (q : Queue) := 2*(z.X.card-q.1.1)+q.2.1.length
def pay (a : Setup) (q : Queue) :=
  a.bank q.1 + a.pending*q.2.1.length + 20*q.2.2.length
def due (a : Setup) (y : Result) := a.bank y.1 + 20*y.2.length
def ResultOK (a : Setup) (z : World) (s : Owners) (t : Board) (y : Result) :=
  ∃ r, Valid a z r y.1 [] ∧ Progress a z s t r y.1 y.2

variable {a : Setup} {z : World} {s r : Owners} {t b : Board} {l : List ℕ} {i : ℕ}
  {w : List Notice} {v : Split} {c k j : ℕ} {x : Packet}

theorem initial (h : Valid a z s t [i]) : Invariant a z s t (t,[i],[]) :=
  ⟨s,h,Trace.refl ..,0,by simp⟩

variable (hz : Sized a z) (h : Valid a z r b (i::l)) (hr : Progress a z s t r b w.reverse)

include hz h hr

theorem stable (hx : Record a z (z.partOf r i) x True)
    (hm : Shard.active x.1 = Shard.active (a.get b i).1) :
    Invariant a z s t (replace a.n b i x,l,w) := by
  have hrep (f : Packet → ℕ) := replace_total (h.space hz) (h.ids i List.mem_cons_self) x f
  have he : a.volume (replace a.n b i x) = a.volume b :=
    Nat.add_right_cancel (hrep (fun u => Shard.active u.1) |>.trans (by rw [← hm]; rfl))
  have hp : a.potential (replace a.n b i x) = a.potential b := by
    have hh := hrep (fun u => 2*Shard.integral u.1)
    have hu : Shard.integral x.1 = Shard.integral (a.get b i).1 := congrArg Panel.reserveCost hm
    rw [hu] at hh
    exact Nat.add_right_cancel hh
  obtain ⟨ht,k,ho,hu,hk⟩ := hr
  exact ⟨r,h.steady hz hx,ht,k,ho,he.trans hu,by dsimp only; rw [hp]; exact hk⟩

theorem divided (hb : Branch a z (z.partOf r i) (a.get b i) j c v) :
    let q := (fork a.n b i v,i::b.1::l,note b i v::w)
    Invariant a z s t q ∧ rank z q < rank z (b,i::l,w) := by
  have hi := h.ids i List.mem_cons_self
  have hf := h.space hz
  have hn := h.fork hz hb
  have hm : b.1+1 ≤ z.X.card := hn.size
  have hl := h.loss hz hb
  have hd := h.export_change hb hz
  obtain ⟨ht,k,ho,hu,hk⟩ := hr
  have hh := fork_total hf hi v (fun x => Shard.active x.1)
  have hp := fork_total hf hi v (fun x => 2*Shard.integral x.1)
  refine ⟨⟨_,hn,?_,k+c,by omega,?_,?_⟩,?_⟩
  · rw [List.reverse_cons]
    exact ht.append (.cons hd (Trace.refl ..))
  · have := hb.size; dsimp only at hh ⊢
    unfold Setup.volume at hu ⊢; rw [mul_add]; omega
  · have := hb.pot; dsimp only at hp ⊢
    unfold Setup.potential at hk ⊢; rw [mul_add]; omega
  · simp only [rank,fork,List.length_cons]; omega

end WM.Route.Block
