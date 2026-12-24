import WeightedMatching.Pricing.Low
namespace WM.Pricing
open Machine Machine.Code Trie
open Route.Game (Env Frame Frames bits width rounds blocks)
noncomputable section

def walkRate (x : Env) :=
  150*rounds x + 300*(bits x+1)*(depth x+depth x)*rounds x+150
def joinRate (x : Env) :=
  6000*(bits x+1)*(rounds x+2)+100000*(bits x+1)^2*((width x)^2+1)^4
def mergeRate (x : Env) (g d C : ℕ) :=
  playRate x g d+walkRate x+joinRate x+C+2000*(bits x+1)*(rounds x+width x+2)
def lowRate (x : Env) (g : ℕ) : ℕ → ℕ
  | 0 => baseRate x
  | d+1 => mergeRate x g d (lowRate x g d)

variable {x : Env} {g d : ℕ} {w : List ℕ} {l : Arcs}
  {fs : Frames} {A C : ℕ} {F : Solver} {p : Code ℝ F}

theorem Output.length (h : Output x w l d fs) :
    (fs.flatMap Prod.fst).length = w.length := h.perm.length_eq

theorem Output.answer_time (h : Output x w l d fs) (hp : Works p x d A C) (f : Frame) (hf : f ∈ fs) :
    (P.answer p).time (((x,costs (bits x) l),fs),f) ≤ (walkRate x+C)*f.1.length := by
  have ht := (hp _ _ (h.good _ hf).1 (h.good _ hf).2).2
  have hy := P.routeList_time (f := arg.fst) (by intro; scalar_time; decide)
    (bits x,costs (bits x) l) f.2.2
  have hu := Nat.mul_le_mul_left (300*(bits x+1)) (h.mass _ hf)
  have := h.frame_length _ hf
  have := (h.good _ hf).1.pos
  unfold P.answer P.toTask; scalar_time
  simp only [arg,fst] at hy; unfold toTask; unfold walkRate childList bits at *; ring_nf at *; omega

theorem Output.records_time (h : Output x w l d fs) (hw : Low x w l) (hp : Works p x d A C) :
    (P.records p).time ((x,costs (bits x) l),fs) ≤
      (walkRate x+C+500*(bits x+1)*(width x+2))*w.length := by
  have ht := P.book_time (bits x) (pages F ((x,costs (bits x) l),fs))
  have he : (pages F ((x,costs (bits x) l),fs)).flatMap Prod.fst = fs.flatMap Prod.fst := by
    rw [pages,List.flatMap_map]
  rw [he,h.length,pages,List.length_map] at ht
  rw [P.records,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (map_charge _ _ _ Prod.fst 0
      (walkRate x+C) (fun f hf => (h.answer_time hp f hf).trans (Nat.le_add_left _ _))) _) _) ht) _)
  scalar_time
  rw [h.length]
  have := h.size
  have := Nat.mul_le_mul_left (bits x) h.size
  have := Nat.le_mul_of_pos_right (500*(bits x+1)*(width x+1)) hw.pos
  have := hw.pos
  ring_nf at *; omega

theorem Output.join_time (h : Output x w l d fs) (hw : Low x w l) (hp : Play x g)
    (u : Frame → T ℝ) :
    P.align.time ((bits x,w,l),gather (bits x) fs Prod.fst u) ≤ joinRate x*w.length := by
  have hc := h.cover hw
  have hf : Fits (bits x) (names fs Prod.fst).toFinset
      (reprice (bits x) (gather (bits x) fs Prod.fst u) l) :=
    (hw.fit hp).shrink (hc.toName u) (fun _ hi => hc.indices _ (List.mem_toFinset.mp hi)) _
  have hs : (names fs Prod.fst).toFinset.card ≤ width x :=
    (List.toFinset_card_le _).trans ((List.length_map _).le.trans h.size)
  apply (P.align_time w hf).trans
  unfold joinRate; rw [add_mul]
  apply Nat.add_le_add
  · rw [mul_assoc _ (rounds x+2)]; apply Nat.mul_le_mul_left
    have := hw.length; have := hw.pos; rw [add_mul]; omega
  · apply le_trans _ (Nat.le_mul_of_pos_right _ hw.pos)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.pow_le_pow_left hs 2) 1) 4)

theorem stage_bound (hw : Low x w l) (hp : Play x g) (hs : w.length ≤ quota x (d+1)) :
    (P.stage g d).time (x,w,l) ≤
      (playRate x g d+500*(bits x+1)*(rounds x+1))*w.length := by
  have := P.played_time hw hp hs
  have := P.costs_time (bits x) l
  have := Nat.mul_le_mul_left (450*(bits x+1)) hw.length
  have := Nat.le_mul_of_pos_right (450*(bits x+1)) hw.pos
  have := hw.pos
  unfold P.stage; scalar_time; unfold bits at *; ring_nf at *; omega

theorem merge_works (hp : Play x g) (h : Works p x d A C) :
    Works (P.merge p g d) x (d+1) (combined x A) (mergeRate x g d C) := by
  intro w l hw hs
  have hf := (hw.finished hp hs).1
  refine ⟨merged hp hw hs h,?_⟩
  have hr := hf.records_time hw h
  have hj := hf.join_time hw hp (fun f => F (x,f.1,childList x l f))
  rw [P.merge,time_seq,time_pair,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add (stage_bound hw hp hs) hr) _) _) _) hj) _)
  scalar_time; unfold mergeRate; have := hw.pos; ring_nf at *; omega

theorem low_works (hp : Play x g) (d : ℕ) : Works (P.low g d) x d (lowLoss x d) (lowRate x g d) := by
  induction d with
  | zero => exact base_works hp
  | succ d ih => rw [P.low]; exact merge_works hp ih

theorem expander_price (hp : Play x g) (hw : Low x w l) :
    let q := (P.low g (g+2)).run (x,w,l)
    Centers w.toFinset l (price (bits x) q.val) (lowLoss x (g+2)) ∧
      q.time ≤ lowRate x g (g+2)*w.length := by
  dsimp only; rw [Code.value]
  apply low_works hp (g+2) w l hw
  exact (hw.site.limit.le.trans hp.space).trans (Nat.le_mul_of_pos_left _ (by decide))

end
end WM.Pricing
