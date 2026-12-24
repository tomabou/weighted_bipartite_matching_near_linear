import WeightedMatching.Game.Halves

namespace WM.Route.Game
open Finset
open Greedy (Pair)

abbrev Slice := Blocks × List ℕ
abbrev Slicing := Slice ⊕ List ℕ
abbrev Task := Arena × ℕ × List ℕ

def slice (a : Arena) (z : List ℕ) (l : List Pair) : Slicing :=
  (exchange a l).elim (fun r => .inl (separate l,Greedy.all r ++ z)) Sum.inr

def bisect (a : Arena) (o : Slicing) :=
  o.elim (fun t => slice a t.2 (divide t.1)) Sum.inr

def partition (u : Task) : Slicing :=
  (bisect u.1)^[u.2.1] (.inl ([u.2.2],[]))

structure Sliced (u : Task) (m i : ℕ) (t : Slice) : Prop where
  flat : t.1.flatten = u.2.2
  len : t.1.length = 2^i
  size : equal t.1 (2^(u.2.1-i)*m)
  small : flag u.1 u.2.2.toFinset i t.2
  bound : ∀ S, side u.2.2.toFinset S ≤ total t.1 S + i*charge u.1 t.2 S

structure Suitable (u : Task) (m : ℕ) : Prop where
  ok : FieldOK u.1
  sub : u.2.2.toFinset ⊆ verts u.1
  nodup : u.2.2.Nodup
  len : u.2.2.length = 2^u.2.1*m

def Running (u : Task) (m i : ℕ) (o : Slicing) :=
  o.elim (Sliced u m i) (Separated u.1)

variable {u : Task} {t : Slice} {m i : ℕ} {r : Greedy.Requests}

theorem Suitable.init (h : Suitable u m) : Sliced u m 0 ([u.2.2],[]) := by
  refine ⟨by simp,by simp,?_,by simp [flag],by simp [total]⟩
  simpa only [equal,List.mem_singleton,forall_eq,Nat.sub_zero] using h.len

theorem Sliced.equal (h : Sliced u m i t) (hi : i < u.2.1) :
    Game.equal t.1 (2*(2^(u.2.1-(i+1))*m)) := by
  convert h.size using 1
  rw [show u.2.1 - i = u.2.1-(i+1)+1 by omega,pow_succ',mul_assoc]

theorem Sliced.grouped (h : Sliced u m i t) (hu : Suitable u m) :
    Grouped (verts u.1) t.1 := by rw [Grouped,h.flat]; exact ⟨hu.nodup,hu.sub⟩

theorem Sliced.step (h : Sliced u m i t) (hu : Suitable u m) (hi : i < u.2.1)
    (hr : Filled u.1 (divide t.1) r) :
    Sliced u m (i+1) (next t.1,Greedy.all r ++ t.2) := by
  have he := h.equal hi
  refine ⟨by simp [h.flat],by simp [h.len,pow_succ'],he.next,
    h.small.add (hr.flag (by rw [divide_items,h.flat])),?_⟩
  intro S
  have hg := bound_total (h.grouped hu).1 he hr.response S
  obtain ⟨hl,hh⟩ := charge_add u.1 t.2 (Greedy.all r) S
  have := (hr.total S).trans hl
  have := Nat.mul_le_mul_left i hh
  have := h.bound S
  dsimp only
  rw [add_mul,one_mul]; omega

def sliceRate (u : Task) :=
  fee u.1 (2^u.2.1)+1000*(u.2.2.length+2^u.2.1+1)
def sliceCost (u : Task) := (u.2.1+1)*(sliceRate u+100)

namespace P
open Machine Machine.Code
noncomputable section

def half : Code ℝ Game.half :=
  ((arg.len.binary (nat 2) .divI).pair arg).seq splitAt
def divide : Code ℝ Game.divide := arg.map (arg.snd.seq half)
def separate : Code ℝ Game.separate :=
  arg.flatMap (arg.snd.fst.binary (arg.snd.snd.binary (atom .nil) .cons) .cons)

def slice : Code ℝ (fun y : (Arena × List ℕ) × List Pair => Game.slice y.1.1 y.1.2 y.2) :=
  caseSum ((arg.fst.fst.pair arg.snd).seq exchange)
    (((arg.fst.snd.seq separate).pair ((arg.snd.seq leftover).append arg.fst.fst.snd)).inl)
    arg.snd.inr
def bisect : Code ℝ (fun y : Arena × Slicing => Game.bisect y.1 y.2) :=
  caseSum arg.snd
    (((arg.fst.fst.pair arg.snd.snd).pair (arg.snd.fst.seq divide)).seq slice) arg.snd.inr

def partition : Code ℝ Game.partition :=
  times arg.snd.fst (((arg.snd.snd.binary (atom .nil) .cons).pair (atom .nil)).inl)
    ((arg.fst.fst.pair arg.snd).seq bisect)

theorem half_time (w : List ℕ) : half.time w ≤ 115*w.length+55 := by
  have := splitAt_time (W := ℝ) (w.length/2) w
  have := len_le (W := ℝ) arg w
  unfold half
  simp only [arg,binary,time_pair,time_seq,time_atom,WM.Machine.Op.steps,nat_time] at *
  omega

theorem divide_time (ws : Blocks) :
    divide.time ws ≤ 115*ws.flatten.length + 103*ws.length + 7 := by
  apply le_trans (map_charge _ _ _ id 60 115 ?_)
  · rw [List.flatMap_def,List.map_id]; scalar_time; omega
  · intro w _
    have := half_time w; scalar_time; exact by dsimp; omega

theorem separate_time (l : List Pair) : separate.time l ≤ 150*l.length+7 := by
  apply le_trans (flatMap_le _ _ _ 24 2 (by intros; exact ⟨by scalar_time; omega,le_rfl⟩))
  scalar_time; omega

end
end P
end WM.Route.Game
