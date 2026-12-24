import WeightedMatching.Round.Increment

/-! Cost of dyadic coefficient quantization. The precision is determined by L,
independently of the bit lengths or relative separation of input weights. -/
namespace WM.Round.P
open Machine Machine.Code
variable {W : Type} [Field W] [LinearOrder W]

def quarter {Γ : Type} : Code W (fun _ : Γ => (1/4:W)) :=
  ((atom .one).binary (constant 4) (.quotient div_zero)).castFun (by intro x; norm_num)

def eight {Γ : Type} : Code W (fun _ : Γ => (8:W)) :=
  (constant 8).castFun (by intro x; norm_num)

def coefficient : Code W (fun x : ℕ × W => Round.coefficient x.1 x.2) :=
  (((atom .one).binary (branch (arg.snd.binary quarter .le) quarter arg.snd) (.quotient div_zero)).pair
    (eight.pair ((nat 3).binary ((nat 30).binary arg.fst .mulI) .plusI))).seq floorGrid

theorem coefficient_time (L : ℕ) (s : W) :
    coefficient.time (L,s) ≤ 2760*L+540 := by
  unfold coefficient
  rw [time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (grid_time _ _ _) _) _)
  simp only [quarter,eight,time_castFun,constant_time,nat_time,
    arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,time_branch]
  split <;> omega

end WM.Round.P
