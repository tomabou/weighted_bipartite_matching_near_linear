import WeightedMatching.Protect.Costs

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section
variable {ι : Type} [DecidableEq ι] {G : Net ι ℕ} {a b l : List ι} {vs : VS}
  {n L N k A C : ℕ} {θ : ℝ} {F : UnitPrice} {p : Code ℝ F} {y : Vec ℕ}

def unitCost (n L N k C : ℕ) := (L+1)*charge n C N k

theorem charge_le (n L N k C : ℕ) : charge n C N k ≤ unitCost n L N k C :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

variable (h : Data G l vs n L N k) (hs : Split G l a b y k A θ)
    (key : ι → ℕ) (hu : UnitBound p n L A C)
    (he : θ = Protect.theta (b.map (label G key y)))
include h hs hu he

theorem launch_time {T : ℝ} (ht : 0 < T) :
    (launch p).time (task G b vs key y n L N k A,T) ≤ 44800*unitCost n L N k C := by
  let x := task G b vs key y n L N k A
  let r := ((x.1,x.2.1,x.2.2.map Protect.liftEdge),Protect.theta x.2.2,T)
  have hd := data_rest h hs
  have hb := build_time x T
  have hc := compute_time hd key hu θ ht
  have ht' : (compute p).time r ≤ 44000*unitCost n L N k C := by
    dsimp only [r,x,task]
    rw [List.map_map,lift_eq G key y a,← he]
    exact hc.trans_eq (Nat.mul_assoc _ _ _)
  have hq := score_time (n,T,x.2.2,Protect.compute F r)
  have hx := params_le hd C
  have hv := charge_le n L N k C
  have hl : b.length ≤ N := by have := hd.cover; omega
  have := charge_pos n C N k
  unfold launch; scalar_time
  simp only [r,x,task,List.length_map] at hb ht' hq ⊢
  rw [Nat.mul_assoc 600] at hq
  omega

theorem runTrial_time (ht : 0 < θ) {i : ℕ} (hi : i ≤ 12*L) :
    (runTrial p).time (task G b vs key y n L N k A,i) ≤ 45300*unitCost n L N k C := by
  let x := task G b vs key y n L N k A
  have hw := width_time x i
  have hl := launch_time h hs key hu he ((safe_trial ht (2^L) (by positivity) i).pos (by positivity))
  rw [he] at hl
  have := charge_pos n C N k
  have := charge_le n L N k C
  have := (params_le h C).2.1
  unfold runTrial; scalar_time
  dsimp only [x,task] at hw hl ⊢
  omega

theorem step_time (ht : 0 < θ) (m : ℕ) (d : Pick) {i : ℕ} (hi : i ≤ 12*L) :
    (oneTrial p).time ((task G b vs key y n L N k A,m),d,i) ≤ 45700*unitCost n L N k C := by
  let x := task G b vs key y n L N k A
  have hr := runTrial_time h hs key hu he ht hi
  have hk := keep_time (Protect.remaining x.1 m) d (Protect.runTrial F x i)
  have hw := remaining_time x.1 m
  have hc := cap_trial F x i
  have := charge_pos n C N k
  have := charge_le n L N k C
  have := (params_le h C).1
  have := (data_rest h hs).cover
  unfold oneTrial; scalar_time
  simp only [x,task,List.length_map] at hk hr hw hc ⊢
  omega

theorem select_time (m : ℕ) :
    (select p).time (task G b vs key y n L N k A,m) ≤
      560000*(L+1)*unitCost n L N k C := by
  let x := task G b vs key y n L N k A
  have hl := loopCount_time (x,m)
  have ht := theta_time x.2.2
  have hb := baseline_time x.2.2
  have hx := charge_pos n C N k
  have hz := charge_le n L N k C
  obtain ⟨hN,hL,_⟩ := params_le h C
  have hv := (data_rest h hs).cover
  have hp := Nat.mul_le_mul_left L (hx.trans hz)
  unfold select
  rw [time_branch]
  split
  · scalar_time
    simp only [x,task,List.length_map] at ht hb ⊢
    ring_nf at hp ⊢
    omega
  · next hne =>
    have hh : 0 < θ := by
      rw [he]; exact lt_of_not_ge fun h' => hne (decide_eq_true h')
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
      (scan_le _ _ _ _ (45700*unitCost n L N k C) ?_) _) _)
    · rw [List.length_range]
      scalar_time
      simp only [x,task,List.length_map] at ht hb hl ⊢
      ring_nf at hp ⊢
      omega
    · intro i hi d
      exact step_time h hs key hu he hh m d (Nat.le_of_lt_succ (List.mem_range.mp hi))

end
end WM.Protect.P
