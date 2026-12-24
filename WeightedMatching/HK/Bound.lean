import WeightedMatching.HK.Correct

namespace WM.HK.P
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {G : Instance W} {s : RAM W} {M : Edges W} {us : List ℕ}

theorem plan_time (i : Input W) (m : ℕ) : plan.time (i,m) ≤ 73*i.1.1+80 := by
  have h := range_time (W := W) i.1.1
  have k := sqrt_time (W := W) i.1.1
  unfold plan
  cell_time
  omega

theorem output_time (E : Edges W) (r : Event W) (s : RAM W) :
    output.time (E,r) s ≤ 110*E.length+45 := by
  have := collect_time E s
  unfold output
  rw [Cmd.time_caseSum]
  cell_time
  cases r with
  | inl c => simp only [Sum.elim]; omega
  | inr u => simp only [Sum.elim]; split <;> omega

theorem attempt_spec (hb : G.l = G.r) (s : RAM W) :
    let d := job G
    let t := HK.setup (List.range G.l) G.edges s
    (∃ us v, HK.attempt d t = (.inr us,v) ∧ Ended G (false,height G.l) us v) ∧
    attempt.time d t ≤ 800*HK.firstLimit d+150 := by
  intro d t
  obtain ⟨hs,hp⟩ := first_start hb s
  obtain ⟨hr,ht⟩ := search_spec ⟨by simp⟩ hs _ hp
  refine ⟨hr,?_⟩
  change search.time (((false,d.1.2.2),d.2.1),HK.firstLimit d,d.2.1,[],[]) t ≤
    800*HK.firstLimit d+17 at ht
  unfold attempt
  rw [Cmd.time_onInput]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left ht _) _)
  unfold firstLimit twiceCredit
  cell_time
  omega

theorem complete_spec (hr : Rows G s) (hs : Stored G s M) (hf : Free G M us)
    (hh : us.length ≤ height G.l) :
    let d := job G
    (∃ vs v, HK.complete d us s = (.inr vs,v) ∧ Ended G (true,1) vs v) ∧
    complete.time (d,us) s ≤ 800*HK.lastLimit d+140*G.l+240 := by
  intro d
  obtain ⟨hph,hp⟩ := last_start hr hs hf hh
  obtain ⟨hr,ht⟩ := search_spec ⟨by simp⟩ hph _ hp
  refine ⟨hr,?_⟩
  change search.time (((true,1),d.2.1),HK.lastLimit d,us,[],[]) (HK.reset d.2.1 us s)
    ≤ 800*HK.lastLimit d+17 at ht
  have hr' := reset_time d.2.1 us s
  rw [show d.2.1.length = G.l from List.length_range] at hr'
  unfold complete
  rw [Cmd.time_before,Cmd.time_onInput,Cmd.time_onInput]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left hr' _) _)
    (Nat.add_le_add_right (Nat.add_le_add_left ht _) _)) _)
  unfold lastLimit twiceCredit
  cell_time
  omega

theorem second_spec (hb : G.l = G.r) (h : Ended G (false,height G.l) us s) :
    let d := job G
    Feasible G (HK.second d (.inr us) s).1 ∧
    second.time (d,.inr us) s ≤ 800*HK.lastLimit d+155*G.l+110*G.m+400 := by
  intro d
  obtain ⟨M,hr,hf,hh⟩ := end_first h
  have hc := hf.count
  have hl : (arg.snd (Γ := Plan W × List ℕ) (W := W)).len.time (d,us) ≤ 15*G.l+6 := by
    apply le_trans (len_le _ _)
    cell_time
    omega
  change Feasible G (HK.checkGap d us s).1 ∧ _
  rw [HK.checkGap]
  unfold second checkGap
  rw [Cmd.time_caseSum]
  cell_time
  simp only [Sum.elim] 
  simp only [arg,snd] at hl
  split
  · rename_i ha
    have hc' := short G.l us.length (of_decide_eq_true ha)
    obtain ⟨⟨v,t,h1,h2⟩,hT⟩ := complete_spec hr.rows hr.stored hf hc'
    constructor
    · change Feasible G (HK.takeLast (job G) us s).1
      rw [HK.takeLast,h1]
      exact end_last h2 hb
    · have ho := output_time d.2.2 (HK.complete d us s).1 (HK.complete d us s).2
      change output.time _ _ ≤ 110*G.m+45 at ho
      change complete.time (d,us) s ≤ 800*HK.lastLimit d+140*G.l+240 at hT
      unfold takeLast
      cell_time
      omega
  · rename_i ha
    exact ⟨fun hx => ha (decide_eq_true (hh hx)),by omega⟩

end WM.HK.P
