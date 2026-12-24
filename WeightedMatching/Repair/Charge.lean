import WeightedMatching.Repair.Review
namespace WM.Route.Repair
open Machine Machine.Code Cut
noncomputable section
variable {s : Scene} {V : Verts} {E : Edges} {m γ : Mass} {p : Rule}
  {g d j i t : ℕ} {a b : Level} {l : Stack} {u : Option Level}

theorem Parent.run (hu : Parent s V E m γ j i u) (h : SceneOK s V E m g d) (hd : j+i = d)
    (l : Stack) :
    (∃ δ, (0 < j → δ = γ) ∧ Result s V E m δ d j (scale s i) (applyFix g i (s,u,l))) ∧
    (P.applyFix g i).time (s,u,l) ≤ rate (law s) g*(scale s i+1)+10*i+150 := by
  rw [P.applyFix,time_caseOpt]
  cases u with
  | none =>
    change j = 0 at hu
    subst j; rw [zero_add] at hd; subst i
    obtain ⟨he,ht⟩ := top_level h
    rw [h.scale_top]
    refine ⟨⟨m,by omega,he⟩,?_⟩
    simp only [Option.elim]; scalar_time; unfold rate; ring_nf at *; omega
  | some a =>
    obtain ⟨k,rfl,ha,hs⟩ := hu
    obtain ⟨he,ht⟩ := lower_level h (show k+1 ≤ d by omega) ha hs
    refine ⟨⟨γ,fun _ => rfl,he⟩,?_⟩
    have := P.scale_time i s
    simp only [Option.elim]; scalar_time; unfold rate; ring_nf at *; omega

theorem decrease (hl : l.length = i) (hb : 8*margin p*count b ≤ t)
    (ht : t ≤ margin p*count a) (hp : 0 < t) :
    credit (repeatLevel i b) < credit (a::l) ∧
    pool p (repeatLevel i b) + 1 + (t+1) ≤ pool p (a::l) := by
  have hv : 1 ≤ 2^i := Nat.one_le_pow i 2 (by decide)
  have hu : 0 < margin p := Nat.pos_of_mul_pos_right (hp.trans_le ht)
  have hw := Nat.mul_le_mul_left (2^i) hb
  have hs := Nat.mul_le_mul_left (2^i) ht
  have hm := Nat.le_mul_of_pos_left t hv
  have he := congrArg (8*margin p*·) (repeat_credit i b)
  have hf : pool p (repeatLevel i b) + 1 + (t+1) ≤ pool p (a::l) := by
    unfold pool; rw [credit,hl]
    dsimp only at he
    have : 0 ≤ margin p*credit l := Nat.zero_le _
    ring_nf at *; omega
  refine ⟨?_,hf⟩
  by_contra! he'
  have hh : pool p (a::l) ≤ pool p (repeatLevel i b) := Nat.mul_le_mul_left _ he'
  omega

theorem choose (h : SceneOK s V E m g d) (hd : j+i = d)
    (hu : Parent s V E m γ j i u) (hl : l.length = i)
    (hn : need i (s,u,a::l)) :
    Progress (law s) V E m γ g d j i (a::l) ((P.review g i).time (s,u,a::l))
      (review g i (s,u,a::l)) := by
  obtain ⟨hx,ht⟩ := P.take_time (g := g) hn
  rw [hx,act]
  have ha := P.act_time g i (s,u,a::l)
  obtain ⟨⟨δ,hδ,he⟩,hb⟩ := hu.run h hd (a::l)
  have hs : scale s i ≤ margin (law s)*count a := of_decide_eq_true hn
  have hp := h.scale_pos i
  cases ho : applyFix g i (s,u,a::l) with
  | inl b =>
    rw [ho] at he
    change Fresh _ _ _ _ _ _ _ b at he
    obtain ⟨hh,hw⟩ := decrease hl he.2 hs hp
    refine .more (StackOK.repeat h.params he.1 i) hδ (by rw [length_repeat,List.length_cons,hl]) hh ?_
    have := Nat.mul_le_mul_left (rate (law s) g) hw
    rw [mul_add] at this
    unfold idle; ring_nf at *; omega
  | inr w =>
    rw [ho] at he
    change Failure _ _ _ _ _ _ w at he
    refine .split he.1 ?_
    have hm := Nat.mul_le_mul_left (rate (law s) g) (Nat.add_le_add he.2 (hp.trans_le he.2))
    unfold idle splitFee; ring_nf at *; omega

theorem Progress.lift {o : Step} {v : ℕ} (h : Progress p V E m γ g d (j+1) i l t o)
    (ha : Good p V E m γ j a) (ht : v ≤ t+10*(i+1)+401) :
    Progress p V E m γ g d j (i+1) (a::l) v (liftStep a o) := by
  have hi : idle i+10*(i+1)+401 ≤ idle (i+1) := by unfold idle; ring_nf; omega
  cases h with
  | stop hx hu => exact .stop hx (by omega)
  | split hf hu => exact .split hf (by omega)
  | @more y δ hy hs hl hd hu =>
    rw [hs (by omega)] at hy
    refine .more (.cons ha hy) (fun _ => rfl) (by rw [List.length_cons,List.length_cons,hl]) ?_ ?_
    · rw [credit,credit,hl]; omega
    · unfold pool at hu ⊢
      rw [credit,credit,hl]
      ring_nf at hu hi ⊢; omega

theorem check (h : SceneOK s V E m g d) (hd : j+i = d) (hu : Parent s V E m γ j i u)
    (hl : l.length = i+1) (hh : StackOK (law s) V E m γ j l) :
    Progress (law s) V E m γ g d j i l ((P.review g i).time (s,u,l)) (review g i (s,u,l)) := by
  induction i generalizing j u l with
  | zero =>
    obtain _|⟨a,l⟩ := l
    · simp at hl
    rw [List.length_cons] at hl
    by_cases hn : need 0 (s,u,a::l)
    · exact choose h hd hu (by omega) hn
    obtain ⟨he,ht⟩ := P.done_time (g := g) (Bool.eq_false_iff.mpr hn)
    have hs : Safe s a 0 := Nat.lt_of_not_ge (fun hc => hn (decide_eq_true hc))
    rw [he]; rw [add_zero] at hd; subst j
    exact .stop (hh.head.stable h.layout.ends (hs.zero h.params)) (by unfold idle; omega)
  | succ i ih =>
    obtain _|⟨a,l⟩ := l
    · simp at hl
    rw [List.length_cons] at hl
    by_cases hn : need (i+1) (s,u,a::l)
    · exact choose h hd hu (by omega) hn
    obtain ⟨he,ht⟩ := P.skip_time (g := g) (Bool.eq_false_iff.mpr hn)
    have hs : Safe s a (i+1) := Nat.lt_of_not_ge (fun hc => hn (decide_eq_true hc))
    have hx := ih (j := j+1) (u := some a) (l := l) (by omega)
      ⟨j,rfl,hh.head,hs⟩ (by omega) hh.tail
    rw [he]; exact hx.lift hh.head ht

end
end WM.Route.Repair
