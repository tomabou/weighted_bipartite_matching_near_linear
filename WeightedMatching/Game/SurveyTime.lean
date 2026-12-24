import WeightedMatching.Game.OutputTime

namespace WM.Route.Game
open Machine Machine.Code
noncomputable section

def checks {H : Tester} (p : Code ℝ H) (x : Env) (b c : ℕ) : Prop :=
  ∀ a, Common x a → (nodes a).length ≤ b → a.2.2 ≤ (nodes a).length →
    TrialOK x a (H (x,a)) ∧ p.time (x,a) ≤ 2*trialCost x a c

def overhead (x : Env) :=
  141000*(bits x+1)*(radius x+1)*(rounds x+1)*(pieces x+1)*(load x+1)
def runPrice (x : Env) (c : ℕ) :=
  100*(rounds x+1)*(overhead x + c + 10000*(bits x+1))
def findPrice (x : Env) (c : ℕ) :=
  (attempts x+1)*(runPrice x c + 100000*(bits x+1))

variable {H : Tester} {p : Code ℝ H} {x : Env} {w u : List ℕ} {g : Links}
  {i b c : ℕ} {o : Verdict}

theorem Removed.fee (h : Removed x w g i u) (hw : InputOK x w g) :
    Game.fee (place x w g u) (pieces x) ≤ overhead x*w.length := by
  have hc := (h.common hw).congestion_eq
  have hh : (place x w g u).1.2.1.length+(place x w g u).1.2.2.length+1 ≤
      (rounds x+1)*w.length := by
    obtain ⟨j,hj,hh⟩ := hw.history
    have hz := hh.size
    rw [hw.site.card] at hz
    have hl : (place x w g u).1.2.2.length ≤ g.length := by
      change (numbered (inner _ _ g)).length ≤ _
      rw [length_numbered]; exact List.length_filter_le _ _
    have ht := Nat.mul_le_mul_right w.length hj
    rw [Nat.succ_mul] at ht
    have hp := hw.site.pos
    have := h.left hw
    change (nodes _).length+_+1 ≤ _
    rw [add_mul,one_mul]; omega
  change 141000*((bits x+1)*(radius x+1)*(_+_+1)*(pieces x+1))*(congestion _+1) ≤ _
  rw [hc]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))))
  unfold overhead; exact le_of_eq (by ring)

theorem Removed.cost (h : Removed x w g i u) (hw : InputOK x w g) (c : ℕ) :
    2*trialCost x (place x w g u) c + 4000*(bits x+1)*(w.length+g.length)+20000 ≤
      runPrice x c*w.length := by
  have hl : (nodes (place x w g u)).length+1 ≤ 2*w.length := by
    have := h.left hw; have := hw.site.pos; omega
  have hb : budget x (place x w g u) c ≤
      2*(overhead x+c+10000*(bits x+1))*w.length := by
    apply le_trans (Nat.add_le_add (h.fee hw) (Nat.mul_le_mul_left _ hl))
    ring_nf; omega
  have hi := Nat.mul_le_mul_left (6*(rounds x+1)) hb
  have := Nat.mul_le_mul_left (bits x+1) hw.sparse
  have := hw.site.pos
  unfold trialCost runPrice; ring_nf at *; omega

namespace P

theorem result_time (h : Removed x w g i u) (hw : InputOK x w g) (hf : 4*u.length < w.length)
    (ho : TrialOK x (Game.place x w g u) o) :
    result.time ((((x,w,g),u),Game.place x w g u),o) ≤ 1200*(bits x+1)*w.length+200 := by
  let a := Game.place x w g u
  have hl := h.left hw
  have hn := (h.common hw).nodup
  unfold result
  cases o with
  | inl v =>
    change Win x a v at ho
    have hc : v.1.length ≤ (Game.nodes a).length := by
      rw [← List.toFinset_card_of_nodup ho.nodup,← List.toFinset_card_of_nodup hn]
      exact Finset.card_le_card ho.sub
    have hh := (h.size_core hw hf ho).2
    rw [mul_assoc] at hh
    have := Nat.le_mul_of_pos_left v.2.length (hw.setting.one hw.site.log)
    have he : v.1.length + v.2.length ≤ 2*w.length := by unfold a at hc; omega
    have := Nat.mul_le_mul_left (bits x) he
    have := phase_time x w v
    scalar_time; simp only [Sum.elim]; ring_nf at *; omega
  | inr d =>
    change Separated a d at ho
    have hc : d.length ≤ (Game.nodes a).length := by
      rw [← List.toFinset_card_of_nodup ho.nodup,← List.toFinset_card_of_nodup hn]
      exact Finset.card_le_card ho.sub
    have he : (Game.nodes a).length+d.length ≤ 2*w.length := by change (Game.nodes a).length+_=_ at hl; omega
    have := Nat.mul_le_mul_left (bits x) he
    have := lighter_time (bits x) (Game.nodes a) d
    have ha := append_le (W := ℝ) arg.fst.fst.fst.snd
      ((arg.fst.fst.fst.fst.fst.fst.fst.pair
        ((arg.fst.fst.snd.seq nodes).pair arg.snd)).seq lighter) (((((x,w,g),u),a),Sum.inr (α := Certificate) d),d)
    change result.time ((((x,w,g),u),a),.inr d) ≤ _
    simp only [result,nodes] at *
    simp only [arg,fst,snd,time_pair,time_seq,time_caseSum,time_atom,WM.Machine.Op.steps,time_inl,Sum.elim,bits] at *
    ring_nf at *; omega

end P
end
end WM.Route.Game
