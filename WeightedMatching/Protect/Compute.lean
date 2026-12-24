import WeightedMatching.Protect.Chain

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section
variable {F : UnitPrice} (p : Code ℝ F)

def init : Code ℝ (fun x : Phase => initial (2^x.1.1.2.1) x.2.2) :=
  ((arg.fst.fst.snd.fst.seq powTwo).seq (powW 5)).binary arg.snd.snd .times

def start : Code ℝ (Protect.start F) := init.extend (arg.snd.pair (quoteAt p))

def next : Code ℝ (fun x : Phase × State => Protect.next F x.1 x.2) :=
  (arg.snd.fst.binary two (.quotient (div_zero (G₀ := ℝ)))).extend
    (arg.snd.pair (((arg.fst.fst.pair arg.snd).pair
      (arg.fst.snd.snd.pair ((arg.fst.fst.pair arg.snd).seq (quoteAt p)))).seq jump))

def compute : Code ℝ (Protect.compute F) :=
  (times ((nat 8).binary arg.fst.fst.snd.fst .mulI) (start p) (next p)).snd

theorem init_time (x : Phase) : init.time x ≤ 18*x.1.1.2.1+70 := by
  have := powTwo_time (W := ℝ) x.1.1.2.1
  unfold init; scalar_time; rw [powW_time]; omega

def charge (n C N k : ℕ) := (n+C+1)*(size N k+1)
theorem charge_pos (n C N k : ℕ) : 1 ≤ charge n C N k := by unfold charge; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

variable {ι : Type} [DecidableEq ι] {G : Net ι ℕ} {l : List ι} {vs : VS} {n L N k A C : ℕ}
  {T θ : ℝ} {p}

theorem start_time (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) (θ : ℝ) (hT : 0 < T) :
    (start p).time (job G l vs key n L N k A,θ,T) ≤ 1400*charge n C N k := by
  have ht : 0 < initial (2^L) T := by unfold initial; positivity
  have hq := quote_time h key θ hu hT ht
  have hi := init_time (job G l vs key n L N k A,θ,T)
  have hx := h.bits
  unfold start
  scalar_time
  dsimp only [job] at hi hq ⊢
  unfold charge
  ring_nf at *
  omega

theorem next_time (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) (θ : ℝ) (hT : 0 < T)
    (s : State) (hs : 0 < s.1) :
    (next p).time ((job G l vs key n L N k A,θ,T),s) ≤ 5400*charge n C N k := by
  have hq := quote_time h key θ hu hT (half_pos hs)
  let x := (((job G l vs key n L N k A,θ,T),s.1/2),s.2,
    Protect.quoteAt F ((job G l vs key n L N k A,θ,T),s.1/2))
  have hj := jump_time x (by dsimp only [x,job]; rw [List.length_map]; exact h.edge_len)
  have hl := h.cover.trans (le_size N k)
  have ht := Nat.mul_le_mul_left (n+1) (Nat.add_le_add_right hl 1)
  dsimp only [x,job] at hj
  rw [List.length_map] at hj
  unfold next
  scalar_time
  rw [two_time]
  dsimp only [job] at hq ⊢
  unfold charge
  ring_nf at ht hq hj ⊢
  omega

theorem compute_time (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) (θ : ℝ) (hT : 0 < T) :
    (compute p).time (job G l vs key n L N k A,θ,T) ≤
      (44000*(L+1))*charge n C N k := by
  have ht := start_time h key hu θ hT
  have hs := charge_pos n C N k
  have hl := Nat.mul_le_mul_left L hs
  unfold compute
  rw [snd,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (times_inv _ _ _ _ (fun s => 0 < s.1) (5400*charge n C N k) ?_ ?_) _) _)
  · scalar_time
    rw [nat_time]
    dsimp only [job] at ht ⊢
    ring_nf at ht hl ⊢
    omega
  · change 0 < initial (2^L) T
    unfold initial; positivity
  · intro s hs'
    exact ⟨next_time h key hu θ hT s hs',half_pos hs'⟩

end
end WM.Protect.P
