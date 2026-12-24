import WeightedMatching.Forest.Times
namespace WM.Forest
open Machine Machine.Code Batch Cable
open Wiring (Safe Log applyLog)
noncomputable section

def changes (n b : ℕ) {h : ℕ} (x : SetUp h) (l : Log) :=
  l.foldr (fun p t => write n b t p) x
def send (n b : ℕ) {h : ℕ} (x : SetUp h) (a : ℝ) (l : Wave) :=
  l.foldr (fun p t => inject n b t a p) x
def message (b : ℕ) (s : Scene) (a : ℝ) (l : Wave) : Table :=
  (l.map (shift b s a)).sum
def bill (n b h : ℕ) := fee n b h+110

variable {n b h i : ℕ} {s : Scene} {R : Raws} {D : Table} {x : SetUp h} {l : Wave}

theorem Rep.changes (hx : Rep n b h s R D x) {u : Log} (hu : Safe n b 0 h u) :
    Rep n b h (applyLog u s) R D (changes n b x u) := by
  induction u with
  | nil => exact hx
  | cons p u ih =>
    obtain ⟨_,hd,hi,hr⟩ := hu _ List.mem_cons_self
    exact (ih (fun _ hm => hu _ (List.mem_cons_of_mem _ hm))).write hd hi hr

theorem Rep.send (hx : Rep n b h s R D x) (hl : Legal n 0 h l) (a : ℝ) :
    Rep n b h s R (D+message b s a l) (send n b x a l) := by
  induction l with
  | nil => simpa [message,Forest.send] using hx
  | cons p l ih =>
    obtain ⟨_,hd,hi⟩ := hl _ List.mem_cons_self
    have := (ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))).inject hd hi a
    rw [Forest.send,List.foldr_cons,← Forest.send,message,List.map_cons,List.sum_cons,← message,
      add_comm (shift b s a p),← add_assoc]
    exact this

theorem shift_good (b : ℕ) (s : Scene) (a : ℝ) (p : Tap) (j c : ℕ) :
    (shift b s a p j c).Good := by
  simp only [shift,Wire.pulse,Wire.travel,impulse]
  split
  · apply Tick.Good.scale
    split
    · exact Tick.good_single _
    · exact Tick.zero_good
  · exact Tick.good_zero

theorem message_good (b : ℕ) (s : Scene) (a : ℝ) (l : Wave) (j c : ℕ) :
    (message b s a l j c).Good := by
  induction l with
  | nil => exact Tick.zero_good
  | cons p l ih =>
    rw [message,List.map_cons,List.sum_cons]
    exact (shift_good ..).add ih

theorem spread_scale (b : ℕ) (D : Wire.Fan ℝ) (d : ℕ) (x : Data) (a : ℝ) (j : ℕ) :
    Wire.spread b D d (Batch.times a x) j=Tick.mul a (Wire.spread b D d x j) := by
  induction d generalizing D j with
  | zero => rfl
  | succ d ih =>
    simp only [Wire.spread,ih,Tick.scale_comm _ a,Wire.mul_total]

theorem shift_total (hb : 0<b) {p : Tap} (hd : p.1≤h) (s : Scene) (a : ℝ) (j : ℕ) :
    Tick.total (colors b h) (shift b s a p j)=Tick.mul a (signal b 0 s p j) := by
  have he : impulse p.2.1 (a*p.2.2)=Batch.times a (impulse p.2.1 p.2.2) := by
    funext v; rw [impulse,Batch.times,impulse]; split
    · rw [Tick.scale_single]
    · rw [Tick.scale_zero]
  rw [colors,shift,Wire.pulse_total b hb _ hd,he,spread_scale,signal,Nat.sub_zero]

theorem message_total (hb : 0<b) (hl : Legal n 0 h l) (s : Scene) (a : ℝ) (j : ℕ) :
    Tick.total (colors b h) (message b s a l j)=Tick.mul a (decode b 0 s l j) := by
  induction l with
  | nil => simp [Tick.total_sum,message]
  | cons p l ih =>
    have hi := ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))
    rw [message,List.map_cons,List.sum_cons,← message,decode_cons,Pi.add_apply,Pi.add_apply,
      Tick.scale_add,← hi,← shift_total hb (hl _ List.mem_cons_self).2.1]
    simp only [Tick.total_sum,Pi.add_apply,Finset.sum_add_distrib]

namespace P
def changes (h : ℕ) : Code ℝ (fun u : Job h Log =>
    Forest.changes u.1 u.2.1 u.2.2.1 u.2.2.2) :=
  backward arg.snd.snd.snd arg.snd.snd.fst
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq (write h))
def send (h : ℕ) : Code ℝ (fun u : Job h (ℝ × Wave) =>
    Forest.send u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) :=
  backward arg.snd.snd.snd.snd arg.snd.snd.fst
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.fst.pair
      (arg.fst.snd.snd.snd.fst.pair arg.snd.snd)))).seq (inject h))

theorem changes_time (hx : x.2.length=b^h) (hb : 0<b) {u : Log} (hu : Safe n b 0 h u) :
    (changes h).time (n,b,x,u) ≤ bill n b h*u.length+30 := by
  unfold changes
  apply le_trans (backward_inv _ _ _ _ (fee n b h+60) (fun _ y => y.2.length=b^h) hx ?_)
  · scalar_time; unfold bill; simp only [add_mul]; omega
  · intro p hp _ _ y hy
    have := write_time hb hy n (hu p hp).2.1.le
    exact ⟨by scalar_time; omega,by simp [Forest.write,hy]⟩

theorem send_time (hx : x.2.length=b^h) (a : ℝ) (hl : Legal n 0 h l) :
    (send h).time (n,b,x,a,l) ≤ bill n b h*l.length+30 := by
  unfold send
  apply le_trans (backward_inv _ _ _ _ (fee n b h+75) (fun _ y => y.2.length=b^h) hx ?_)
  · scalar_time; unfold bill; simp only [add_mul]; omega
  · intro p hp _ _ y hy
    have := inject_time hy n a (hl p hp).2.1
    exact ⟨by scalar_time; omega,by simp [Forest.inject,hy]⟩
end P
end
end WM.Forest
