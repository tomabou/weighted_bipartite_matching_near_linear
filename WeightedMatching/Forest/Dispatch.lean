import WeightedMatching.Wire.Time
import WeightedMatching.Wiring.Log

/-! Dynamic choice of a height in a fixed-height forest. The dispatcher
does not visit or construct the list of descendants of the pivot. -/
namespace WM.Wire
open Machine
noncomputable section

def go (n d : ℕ) : (h : ℕ) → Bank ℝ h → ℕ → Action ℝ → Raw ℝ → Bank ℝ h
  | 0, t, _, _, _ => t
  | h+1, t, i, x, r =>
    if decide (d=0) then edit n t i x r
    else (t.1,go n (d-1) h t.2 i x (values n t.1 i))

variable {n h i j d : ℕ} {t : Bank ℝ h} {R : Values ℝ} {x : Action ℝ}

theorem go_eq (k d : ℕ) (t : Bank ℝ (k+1+d)) (i : ℕ) (a : Action ℝ) (r : Raw ℝ) :
    go n d (k+1+d) t i a r=touch n k d t i a r := by
  induction d generalizing r with
  | zero => simp only [Nat.add_zero,go,decide_true,if_true,touch]
  | succ d ih =>
    change Layer ℝ × Bank ℝ (k+1+d) at t
    obtain ⟨l,u⟩ := t
    change go n (d+1) ((k+1+d)+1) (l,u) i a r = _
    rw [go,touch]
    simp only [decide_eq_true_eq,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,ih]

theorem level (hd : d<h) : ∃ k, h=k+1+d := ⟨h-(d+1),by omega⟩

theorem Rep.go (ht : Rep n t R) (hi : i<2^n) (hd : d<h) (hx : ValidAction n x)
    (r : Raw ℝ) : Rep n (Wire.go n d h t i x r) (if d=0 then patch R i r else R) := by
  obtain ⟨k,rfl⟩ := level hd
  rw [go_eq]; exact ht.touch hi hx _

theorem Rep.preserve (ht : Rep n t R) (hi : i<2^n) (hd : d<h) (hx : ValidAction n x) :
    Rep n (Wire.go n d h t i x (R i)) R := by
  apply (ht.go hi hd hx _).congr
  intro j _; by_cases he : j=i <;> by_cases hz : d=0 <;> simp [he,hz,patch]

theorem ports_go (t : Bank ℝ h) (hi : i<2^n) (hd : d<h) (x : Action ℝ) (r : Raw ℝ)
    (k : ℕ) (hj : j<2^n) : ports n (go n d h t i x r) k j =
      if k=d ∧ j=i then update x (ports n t k j) else ports n t k j := by
  obtain ⟨a,rfl⟩ := level hd
  rw [go_eq]; exact ports_touch _ hi _ _ _ hj

theorem Rep.rewire (ht : Rep n t R) (hi : i<2^n) (hd : d<h) (hj : j<2^n)
    (p : ℕ × ℝ) (r : Raw ℝ) :
    atNode n (Wire.go n d h t i (.inr (some p)) r) j = atNode n t j := by
  obtain ⟨k,rfl⟩ := level hd
  rw [go_eq]; exact at_rewire ht hi hj _ _

theorem Rep.receive (ht : Rep n t R) (hi : i<2^n) (hd : d<h) (hj : j<2^n)
    (a : ℝ) (r : Raw ℝ) :
    atNode n (Wire.go n d h t i (.inl a) r) j =
      if (route (ports n t) d j).1=i then bump (atNode n t j) ((route (ports n t) d j).2*a)
      else atNode n t j := by
  obtain ⟨k,rfl⟩ := level hd
  rw [go_eq]; exact at_touch ht hi hj _ _

theorem Rep.routes (ht : Rep n t R) (hj : j<2^n) (hd : d≤h) {C : Config ℝ}
    (hc : ∀ k<d, ∀ v<2^n, ports n t k v=C k v) :
    route (ports n t) d j=route C d j := by
  induction d generalizing h j R C with
  | zero => rfl
  | succ d ih =>
    cases h with
    | zero => omega
    | succ h =>
      change Layer ℝ × Bank ℝ h at t
      obtain ⟨l,u⟩ := t
      rw [Rep] at ht
      have hv := (ht.1.ok _ hj).1
      have he := hc 0 (Nat.succ_pos d) j hj
      rw [route,route,← he]
      have hz := ih ht.2 hv (Nat.le_of_succ_le_succ hd) (C:=fun k => C (k+1))
        (fun k hk v hh => hc (k+1) (Nat.succ_lt_succ hk) v hh)
      simp only [ports,hz]

namespace P
open Machine.Code

def go : (h : ℕ) → Code ℝ (fun x : ℕ × Job ℝ h =>
    Wire.go x.2.1 x.1 h x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
  | 0 => arg.snd.snd.fst
  | h+1 =>
    branch (arg.fst.binary (atom .zeroI) .eqI) (arg.snd.seq (edit h))
      (arg.snd.snd.fst.fst.pair
        (((arg.fst.binary (atom .oneI) .minusI).pair
          (arg.snd.fst.pair (arg.snd.snd.fst.snd.pair (arg.snd.snd.snd.fst.pair
            (arg.snd.snd.snd.snd.fst.pair
              ((arg.snd.fst.pair (arg.snd.snd.fst.fst.pair arg.snd.snd.snd.fst)).seq
                values)))))).seq (go h)))

theorem go_time (h n d : ℕ) (t : Bank ℝ h) (i : ℕ) (x : Action ℝ) (r : Raw ℝ) :
    (go h).time (d,n,t,i,x,r) ≤ 3500*h*(n+1)+10 := by
  induction h generalizing d r with
  | zero => rw [go]; scalar_time; omega
  | succ h ih =>
    change Layer ℝ × Bank ℝ h at t
    obtain ⟨l,u⟩ := t
    have := values_time n l i
    have := edit_time h n (l,u) i x r
    have := ih (d-1) u (Wire.values n l i)
    rw [go]
    scalar_time
    simp only [Bank,time_pair,time_seq,time_atom,WM.Machine.Op.steps] 
    split <;> ring_nf at * <;> omega

end P
end
end WM.Wire
