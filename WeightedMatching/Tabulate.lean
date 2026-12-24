import WeightedMatching.Sequence

/-! Short heterogeneous and homogeneous lists are accessed by walking
the prefix. Tabulating a family charges the sum of the entry times. -/
namespace WM.Machine
variable {Γ A W : Type} [Field W] [LinearOrder W]
def slot (i : ℕ) (a : List A) (d : A) := (a[i]?).getD d
def tab (n : ℕ) (f : ℕ → A) := (List.range n).map f
theorem tab_slot {i n : ℕ} (h : i<n) (f : ℕ → A) (d : A) : slot i (tab n f) d=f i := by
  simp [slot,tab,List.getElem?_range h]
@[simp] theorem tab_length (n : ℕ) (f : ℕ → A) : (tab n f).length=n := by simp [tab]
theorem slot_last {i : ℕ} {a : List A} (d : A) (h : a.length ≤ i) : slot i a d=d := by
  simp [slot,List.getElem?_eq_none h]
theorem tab_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (tab n f).sum=∑ i ∈ Finset.range n, f i := by
  rw [tab,← List.sum_toFinset f List.nodup_range]
  exact congrArg (fun s : Finset ℕ => s.sum f) (by ext; simp)

namespace Code
def nth : Code W (fun x : ℕ × List A × A => slot x.1 x.2.1 x.2.2) :=
  ((((arg.fst.times arg.snd.fst (arg.snd.unary .tail)).unary .head?).binary arg.snd.snd .getD)).castFun
    (by
      intro a
      have he (n : ℕ) (l : List A) : List.tail^[n] l=l.drop n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ_apply',ih,← List.drop_one,List.drop_drop]
      simp only [he,List.head?_drop,slot])
theorem nth_time (n : ℕ) (l : List A) (d : A) :
    nth.time (W:=W) (n,l,d) ≤ 15*n+40 := by
  have := times_le (W:=W) (Γ:=ℕ × List A × A) arg.fst arg.snd.fst
    (arg.snd.unary .tail) (n,l,d) 8 (by intros; scalar_time; omega)
  rw [nth,time_castFun]; simp only [binary,unary,arg,fst,snd,time_seq,time_pair,time_atom,WM.Machine.Op.steps] at *; omega

variable {n : Γ → ℕ} {f : Γ × ℕ → A}
def tabulate (m : Code W n) (p : Code W f) : Code W (fun x => tab (n x) (fun i => f (x,i))) :=
  (m.seq range).map p
theorem tabulate_time (m : Code W n) (p : Code W f) (x : Γ) :
    (tabulate m p).time x ≤ m.time x + (∑ i ∈ Finset.range (n x), p.time (x,i)) + 80*n x + 30 := by
  rw [← tab_sum]
  have := range_time (W:=W) (n x)
  apply le_trans (map_pay _ _ _ (fun i => p.time (x,i)) (fun _ _ => le_rfl))
  rw [time_seq,List.length_range,tab]; omega
theorem tabulate_le (m : Code W n) (p : Code W f) (x : Γ) (k : ℕ)
    (ht : ∀ i < n x, p.time (x,i) ≤ k) :
    (tabulate m p).time x ≤ m.time x+(80+k)*n x+30 := by
  have hh := Finset.sum_le_sum (s:=Finset.range (n x)) fun i hi => ht i (Finset.mem_range.mp hi)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hh
  have := m.tabulate_time p x
  rw [add_mul,mul_comm k]; omega

end Code
end WM.Machine
