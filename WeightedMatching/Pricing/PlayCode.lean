import WeightedMatching.Pricing.BookCode
namespace WM.Pricing
open Machine Machine.Code Route.Game
noncomputable section
abbrev Task := Env × List ℕ × Arcs

def eventRate (x : Env) (g : ℕ) := (rounds x+1)*
  (141000*((bits x+1)*(depth x+1)*(rounds x+2)*(width x+1))*(crowd x+1) +
    (complexity g x+6000*(bits x+1))*(width x+2)+1000)
def playRate (x : Env) (g d : ℕ) :=
  eventRate x g+1000*(width x+groups x+d+rounds x+1)+1000

variable {x : Env} {g d : ℕ} {w : List ℕ} {l : Arcs}
theorem Low.length (h : Low x w l) : l.length ≤ rounds x*w.length := by have := h.size; omega
theorem Low.pos (h : Low x w l) : 1 ≤ w.length := le_trans (by decide) h.site.pos

theorem Low.event_time (h : Low x w l) (hs : w.length ≤ quota x (d+1)) (g : ℕ) :
    meetCost (matchAt x w l d) (complexity g x) ≤ eventRate x g*w.length := by
  obtain ⟨ha,hb,_,_⟩ := P.chunks_spec h.site hs
  unfold meetCost perTick matchAt
  dsimp only
  rw [ha.length_eq,eventRate,mul_assoc _ (_+1000),add_mul _ 1000 w.length,add_mul _ _ w.length]
  apply Nat.mul_le_mul_left
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.le_mul_of_pos_right _ h.pos)
  · change 141000*((bits x+1)*(depth x+1)*(w.length+(numbered (links l)).length+1)*
      ((chunks x d w).length+1))*(crowd x+1) ≤ _
    rw [length_numbered,links,List.length_map]
    have ht : w.length+l.length+1 ≤ (rounds x+2)*w.length := by
      have := h.length; have := h.pos; rw [Nat.add_mul]; omega
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 141000
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) (Nat.add_le_add_right hb 1))))
    exact le_of_eq (by ring)
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by
      have := Nat.le_mul_of_pos_right (width x) h.pos
      have := h.pos
      rw [add_mul]; omega)

namespace P
def slope : Code ℝ Pricing.slope :=
  ((nat 4).binary arg.snd.snd .mulI).binary (atom .oneI) .plusI
def depth : Code ℝ Pricing.depth :=
  (((nat 4).binary ((nat 8).binary slope .mulI) .mulI).binary
    Route.Game.P.rounds .mulI).binary arg.fst.snd .mulI
def arena : Code ℝ (fun a : Task => Pricing.arena a.1 a.2.1 a.2.2) :=
  (((arg.fst.fst.fst.pair ((arg.fst.seq slope).pair (arg.fst.seq depth))).pair
    (arg.snd.fst.pair ((arg.snd.snd.seq links).seq enum))).pair
      (arg.fst.fst.snd.pair (atom .zeroI)))
def matchAt (d : ℕ) : Code ℝ (fun a : Task => Pricing.matchAt a.1 a.2.1 a.2.2 d) :=
  (arg.fst.pair arena).pair ((arg.fst.pair arg.snd.fst).seq (chunks d))
def played (g d : ℕ) : Code ℝ (fun a : Task => Pricing.played a.1 a.2.1 a.2.2 g d) :=
  caseSum ((matchAt d).seq (Route.Game.P.meet (Route.Game.P.strategy g))) arg.snd.fst (atom .nil)

theorem arena_time (x : Env) (w : List ℕ) (l : Arcs) :
    arena.time (x,w,l) ≤ 205*l.length+500 := by
  have := Route.Game.P.rounds_time x
  have := links_time l
  have hh := enum_time (W := ℝ) (Pricing.links l)
  rw [show (Pricing.links l).length = l.length from List.length_map _] at hh
  unfold arena depth slope; scalar_time; simp only [nat_time]; omega

theorem played_time (h : Low x w l) (hp : Play x g) (hs : w.length ≤ Pricing.quota x (d+1)) :
    (played g d).time (x,w,l) ≤ playRate x g d*w.length := by
  have ha := arena_time x w l
  have ht := (h.finished hp hs).2.trans (h.event_time hs g)
  have hc := (chunks_spec h.site hs).2.2.2
  have := h.length
  have := Nat.mul_le_mul_left (300*(Route.Game.width x+groups x+d+1)) h.pos
  have := h.pos
  unfold played playRate; rw [time_caseSum,time_seq]
  generalize meet _ _ = o
  unfold matchAt; scalar_time
  ring_nf at *
  cases o <;> simp only [Sum.elim] <;> omega

end P
end
end WM.Pricing
