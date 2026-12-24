import WeightedMatching.Ruler.Plan
namespace WM.Ruler
open Sizing Machine Machine.Code
noncomputable section

def scale (L N : ℕ) := ((2:ℝ)^L)^5/N
def params (D : ℕ) (a : Size) (N : ℕ) : Tower.Params :=
  ((law D a,root D a.2),a.1,digits a.1,scale a.2 N)
def factor (c : Pricing.Config) := c.2.2 / c.1 + 2
def lossAt (c : Pricing.Config) : ℕ → ℕ
  | 0 => 0
  | h+1 => c.2.2+lossAt c h * factor c
def loss (D : ℕ) (a : Size) := lossAt (family D a) (depth D)

namespace P
def params (D : ℕ) : Code ℝ (fun x : Size × ℕ => Ruler.params D x.1 x.2) :=
  let p := arg.fst.seq (Sizing.P.law D)
  let s := ((arg.fst.snd.seq powTwo).seq (powW 5)).binary (arg.snd.seq toWeight) (.quotient (div_zero (G₀ := ℝ)))
  (p.pair p.snd.snd.snd).pair (arg.fst.fst.pair ((arg.fst.fst.binary (nat 2) .divI).pair s))
def factor : Code ℝ Ruler.factor :=
  (arg.snd.snd.binary arg.fst .divI).binary (nat 2) .plusI
def lossAt : (h : ℕ) → Code ℝ (fun c => Ruler.lossAt c h)
  | 0 => atom .zeroI
  | h+1 => arg.snd.snd.binary ((lossAt h).binary factor .mulI) .plusI
def loss (D : ℕ) : Code ℝ (Ruler.loss D) :=
  (Sizing.P.family D).seq (lossAt (depth D))

theorem params_time (D : ℕ) (a : Size) (N : ℕ) :
    (params D).time (a,N) ≤ 800*D+150*a.2+14*N+323000 := by
  have := Sizing.P.law_time D a
  have := powTwo_time (W:=ℝ) a.2
  have := toWeight_time (W:=ℝ) N
  unfold params; scalar_time; simp only [nat_time,powW_time]; omega
theorem lossAt_time (h : ℕ) (c : Pricing.Config) :
    (lossAt h).time c ≤ 50*h+1 := by
  induction h with
  | zero => simp [lossAt]
  | succ h ih =>
    rw [lossAt]; unfold factor; scalar_time; rw [nat_time]; omega
theorem loss_time (D : ℕ) (a : Size) :
    (loss D).time a ≤ 1400*D+66*a.2+162010 := by
  have := Sizing.P.family_time D a
  have := lossAt_time (depth D) (Sizing.family D a)
  rw [loss,time_seq]; unfold depth at *; omega
end P

variable {D n L N : ℕ} {B : Layer.Base}
theorem params_eq (h : Wide D n L) (b : Limits B n L N) :
    Tower.params (bottom h b)=params D (n,L) N := by
  change ((law D (n,L),root D L),n,digits n,τ D L N 0)=_
  simp [params,τ,scale,size]
theorem lossAt_eq (h : Wide D n L) (k : ℕ) :
    Tower.loss h.setup k=lossAt (family D (n,L)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Tower.loss,ih]; rfl
theorem loss_eq (h : Wide D n L) (b : Limits B n L N) :
    Tower.loss (bottom h b).a (depth D)=loss D (n,L) := lossAt_eq h _

end
end WM.Ruler
