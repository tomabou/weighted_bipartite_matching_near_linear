import WeightedMatching.Sizing.Loss

/-! Full static robust pricing including its numerical setup. -/
namespace WM.Sizing
open Machine Machine.Code Protect
noncomputable section
abbrev Task := (Size × ℕ × ℕ) × VS × Arcs
def schedule (D : ℕ) (a : Size × ℕ × ℕ) : Schedule :=
  (a.1.1,a.1.2,a.2.1,a.2.2,loss D a.1)
def job (D : ℕ) (a : Task) : Job := (schedule D a.1,a.2)
def solve (D : ℕ) (a : Task) :=
  Protect.solve (Pricing.unit (family D) (height D) (height D) (layers D)) (job D a)
def fee (D : ℕ) (a : Size) :=
  1710000*(a.2+1)^2*(a.1+time D a+1)+200000*(D+1)^2+66*a.2+100

namespace P
def schedule (D : ℕ) : Code ℝ (Sizing.schedule D) :=
  arg.fst.fst.pair (arg.fst.snd.pair (arg.snd.fst.pair (arg.snd.snd.pair
    (arg.fst.seq (loss D)))))
def job (D : ℕ) : Code ℝ (Sizing.job D) := (arg.fst.seq (schedule D)).pair arg.snd
def solve (D : ℕ) : Code ℝ (Sizing.solve D) := (job D).seq (Protect.P.solve (unit D))
theorem job_time (D : ℕ) (a : Task) :
    (job D).time a ≤ 200000*(D+1)^2+66*a.1.1.2+80 := by
  have := loss_time D a.1.1
  unfold job schedule; scalar_time; omega
end P

variable {ι : Type} [DecidableEq ι] {G : Lift.Net ι ℕ}
  {l : List ι} {vs : VS} {D n L N k : ℕ}

def input (G : Lift.Net ι ℕ) (l : List ι) (vs : VS) (key : ι → ℕ) (n L N k : ℕ) : Task :=
  (((n,L),N,k),vs,l.map (encode G key))

theorem robust (h : Range D (n,L)) (hl : 2 ≤ L)
    (hd : Data G l vs n L N k) (key : ι → ℕ) :
    let z := (P.solve D).run (input G l vs key n L N k)
    Valid G key k (loss D (n,L)) L n z.val ∧ z.time*k ≤ fee D (n,L)*N^2 := by
  have hu := Protect.protect hd key (unit_price h hl) (loss_pos D (n,L))
  dsimp only at hu ⊢
  rw [Code.value] at hu ⊢
  refine ⟨hu.1,?_⟩
  have ht : (Protect.P.solve (P.unit D)).time (job D (input G l vs key n L N k))*k ≤
      1710000*(L+1)^2*(n+time D (n,L)+1)*N^2 := hu.2
  have hs := hd.small.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) N)
  have hb := Nat.mul_le_mul_left (200000*(D+1)^2+66*L+100) hs
  have hj := Nat.mul_le_mul_right k (P.job_time D (input G l vs key n L N k))
  change (P.solve D).time (input G l vs key n L N k)*k ≤ _
  rw [P.solve,time_seq]; unfold fee; dsimp only [input] at *
  ring_nf at *; omega

end
end WM.Sizing
