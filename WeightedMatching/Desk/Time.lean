import WeightedMatching.Desk.Programs
namespace WM.Desk.P
open Machine Machine.Code Root
noncomputable section
variable {w b h : ℕ} {x : Mem h}

theorem unit_time (b h : ℕ) (k : ℝ) : (unit h).time (b,k) ≤ 14*b^h+4*h+440 := by
  have := toWeight_time (W:=ℝ) (b^h)
  unfold unit Direct.P.eta Direct.P.delta
  simp only [time_castFun,constant_time,powI_time,powW_time,arg,fst,snd,binary,time_seq,time_pair,
    time_atom,WM.Machine.Op.steps]; omega
theorem raw_time (t : ℝ) (i : ℕ) (a : Option Cell) : raw.time (t,i,a)≤70 := by
  rw [raw,time_castFun]; unfold threshold; scalar_time
  cases a <;> simp only [Option.elim] <;> omega

theorem install_time (hx : x.1.2.length=b^h) (w r : ℕ) (t : ℝ) (p : Plan) :
    (install h).time (w,r,t,x,p) ≤ Forest.fee w b h+231*w+360 := by
  let i := Root.loc r p.1
  have := Root.P.loc_time r p.1
  have := raw_time t i p.2
  have := Trie.P.write_time (W:=ℝ) w i x.2 p.2
  have := Forest.P.reset_time hx w i (p.2.map (Desk.threshold t i))
  unfold install; scalar_time; unfold i at *; omega

theorem store_time (hx : x.1.2.length=b^h) (w r : ℕ) (t : ℝ) (l : Plans) :
    (store h).time (w,r,t,x,l) ≤ (Forest.fee w b h+231*w+440)*l.length+30 := by
  unfold store
  apply le_trans (backward_inv _ _ _ _ (Forest.fee w b h+231*w+400)
    (fun _ z => z.1.2.length=b^h) hx ?_)
  · scalar_time; simp only [add_mul]; omega
  · intro p _ _ _ z hz
    have := install_time hz w r t p
    exact ⟨by scalar_time; omega,by simp [Desk.install,Forest.reset,hz]⟩
theorem first_time (l : ListE) : first.time l≤60*l.length+7 := by
  apply le_trans (map_le _ _ _ 17 (by intros; scalar_time; omega))
  scalar_time; omega
theorem start_time (w r b h : ℕ) (t : ℝ) (l : ListE) :
    (start h).time (w,r,b,t,l) ≤ (Forest.fee w b h+231*w+520)*(l.length+1) := by
  have hx : (Desk.empty b h).1.2.length=b^h := (Forest.Rep.empty w b h).length
  have hh := store_time hx w r t (l.map fun e => (e,some (e,1,1)))
  rw [List.length_map] at hh
  have he := Forest.P.empty_time w b h
  have := first_time l
  unfold start; rw [time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left hh _) _)
  scalar_time; simp only [mul_add,add_mul,mul_one]; omega

theorem change_time (hx : x.1.2.length=b^h) (hb : 0<b)
    {l : Wiring.Log} (hl : Wiring.Safe w b 0 h l) :
    (change h).time (w,b,x,l) ≤ Forest.bill w b h*l.length+80 := by
  have := Forest.P.changes_time hx hb hl
  unfold change; scalar_time; omega

theorem send_time (hx : x.1.2.length=b^h)
    {z : ℝ × Cable.Wave} (hl : Cable.Legal w 0 h z.2) :
    (send h).time (w,b,x,z) ≤ Forest.bill w b h*z.2.length+80 := by
  have := Forest.P.send_time hx z.1 hl
  unfold send; scalar_time; simp only [Prod.mk.eta] at *; omega

theorem solution_time (w r : ℕ) (v : File) (l : ListE) :
    solution.time (w,r,v,l)≤(151*w+200)*l.length+15 := by
  unfold solution
  apply le_trans (filter_le _ _ _ (151*w+150) ?_)
  · scalar_time; simp only [add_mul]; omega
  · intro e _
    have := Root.P.loc_time r e
    have := Trie.P.get_time (W:=ℝ) w (Root.loc r e) v
    scalar_time; omega

theorem fetch_time (w : ℕ) (v : File) (i : ℕ) : fetch.time (w,v,i) ≤ 151*w+60 := by
  have := Trie.P.get_time (W:=ℝ) w i v
  unfold fetch dummy; scalar_time; omega
theorem decode_time (w : ℕ) (v : File) (l : List ℕ) :
    decode.time (w,v,l) ≤ (151*w+140)*l.length+12 := by
  unfold decode
  apply le_trans (map_le _ _ _ (151*w+90) ?_)
  · scalar_time; simp only [add_mul]; omega
  · intro i _; have := fetch_time w v i; scalar_time; omega

theorem report_time (w m : ℕ) (x : Mem h) :
    (report h).time (w,m,x) ≤ (Forest.P.collect h).time (w,m,x.1) +
     (151*w+140)*(Desk.report w m x).length+55 := by
  have := decode_time w x.2 (Forest.collect (w,m,x.1))
  unfold report; scalar_time; rw [Desk.report,Desk.decode,List.length_map]; omega

end
end WM.Desk.P
