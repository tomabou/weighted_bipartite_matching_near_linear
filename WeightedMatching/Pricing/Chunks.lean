import WeightedMatching.Pricing.PathCode
namespace WM.Pricing
open Machine Machine.Code
open Route.Game (Env Site Blocks bits lg width groups)
noncomputable section
abbrev Splitter := List ℕ × Blocks
def quota (x : Env) (d : ℕ) := 2*(width x)^d
def grab (k : ℕ) (s : Splitter) : Splitter :=
  if s.1.head?.isSome then (s.1.drop k,(s.1.take k)::s.2) else s
def part (b k : ℕ) (w : List ℕ) := ((grab k)^[b] (w,[])).2
def chunks (x : Env) (d : ℕ) (w : List ℕ) := part (width x) (quota x d) w

structure Step (w : List ℕ) (b k j : ℕ) (s : Splitter) : Prop where
  order : (s.1 ++ s.2.flatten).Perm w
  even : 2*(s.1.length/2) = s.1.length
  left : s.1.length + j*k ≤ b*k ∨ s.1 = []
  count : s.2.length ≤ j
  valid : ∀ u ∈ s.2, 2 ≤ u.length ∧ 2*(u.length/2) = u.length ∧ u.length ≤ k

variable {x : Env} {d b k j : ℕ} {w : List ℕ} {s : Splitter}

theorem Step.next (h : Step w b k j s) (hk : 2*(k/2) = k) (hz : 2 ≤ k) :
    Step w b k (j+1) (grab k s) := by
  have hh := h.even
  have hc := h.count
  by_cases he : s.1=[]
  · rw [grab,if_neg (by simp [he])]
    exact ⟨h.order,hh,Or.inr he,by omega,h.valid⟩
  have hn := List.length_pos_iff.mpr he
  rw [grab,if_pos (by cases ha : s.1 <;> simp_all only [not_true_eq_false,List.head?_cons,Option.isSome_some])]
  refine ⟨?_,?_,?_,by simp; omega,?_⟩
  · rw [List.flatten_cons,← List.append_assoc]
    apply List.Perm.trans ((List.perm_append_comm).append_right _)
    rw [List.take_append_drop]; exact h.order
  · simp only [List.length_drop]; omega
  · have := h.left.resolve_right he
    by_cases hp : s.1.length ≤ k
    · exact Or.inr (List.drop_eq_nil_of_le hp)
    · left; rw [List.length_drop,Nat.succ_mul]; omega
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [List.length_take]; omega
    · exact h.valid _ hu

namespace P
def grab : Code ℝ (fun x : ℕ × Splitter => Pricing.grab x.1 x.2) :=
  branch ((arg.snd.fst.unary .head?).unary .present)
    (((arg.fst.pair arg.snd.fst).seq splitAt).extend
      (arg.snd.snd.pair (arg.snd.fst.binary arg.fst.snd.snd .cons))) arg.snd
def part : Code ℝ (fun x : ℕ × ℕ × List ℕ => Pricing.part x.1 x.2.1 x.2.2) :=
  (times arg.fst (arg.snd.snd.pair (atom .nil)) ((arg.fst.snd.fst.pair arg.snd).seq grab)).snd
def width : Code ℝ Route.Game.width := arg.snd.fst.seq Route.Game.P.width
def quota (d : ℕ) : Code ℝ (fun x => Pricing.quota x d) := (nat 2).binary (width.seq (powI d)) .mulI
def chunks (d : ℕ) : Code ℝ (fun x : Env × List ℕ => Pricing.chunks x.1 d x.2) :=
  ((arg.fst.seq width).pair ((arg.fst.seq (quota d)).pair arg.snd)).seq part

theorem grab_time (k : ℕ) (s : Splitter) :
    grab.time (k,s) ≤ 100*s.1.length+100 := by
  have := splitAt_time (W := ℝ) k s.1
  unfold grab; apply le_trans (branch_sum _ _ _ _); scalar_time; omega

theorem part_spec (hk : 2*(k/2)=k) (hz : 2 ≤ k)
    (hw : 2*(w.length/2)=w.length) (hs : w.length ≤ b*k) :
    let z := Pricing.part b k w
    z.flatten.Perm w ∧ z.length ≤ b ∧
    (∀ u ∈ z, 2 ≤ u.length ∧ 2*(u.length/2) = u.length ∧ u.length ≤ k) ∧
    part.time (b,k,w) ≤ 150*(b+1)*(w.length+1) := by
  obtain ⟨ho,ht⟩ := times_spec (W := ℝ) (Γ := ℕ × ℕ × List ℕ)
    arg.fst (arg.snd.snd.pair (atom .nil)) ((arg.fst.snd.fst.pair arg.snd).seq grab)
    (b,k,w) (Step w b k) (100*w.length+125)
    ⟨by simp,hw,Or.inl (by simpa),le_rfl,by simp⟩ (by
      intro i _ s h
      refine ⟨h.next hk hz,?_⟩
      have hh := h.order.length_eq
      rw [List.length_append] at hh
      have := grab_time k s
      scalar_time; omega)
  change Step w b k b ((Pricing.grab k)^[b] (w,[])) at ho
  have hp := ho.order
  have he : ((Pricing.grab k)^[b] (w,[])).1 = [] := ho.left.elim
    (fun ha => List.length_eq_zero_iff.mp (by omega)) id
  rw [he,List.nil_append] at hp
  refine ⟨hp,ho.count,ho.valid,?_⟩
  rw [part,snd,time_seq,time_atom]; simp only [WM.Machine.Op.steps]
  apply (Nat.add_le_add_right (Nat.add_le_add_right ht _) _).trans
  scalar_time; ring_nf; omega

theorem chunks_spec (hw : Site (Route.Game.bits x) (lg x) w) (hs : w.length ≤ Pricing.quota x (d+1)) :
    let z := Pricing.chunks x d w
    z.flatten.Perm w ∧ z.length ≤ Route.Game.width x ∧
    Route.Game.PartnersOK x (Pricing.quota x d) z ∧
    (chunks d).time (x,w) ≤ 300*(Route.Game.width x+groups x+d+1)*(w.length+1) := by
  have hq : 2 ≤ Pricing.quota x d :=
    Nat.le_mul_of_pos_right _ (pow_pos (by unfold Route.Game.width; positivity) _)
  have he : 2*(Pricing.quota x d/2)=Pricing.quota x d := by simp [Pricing.quota]
  rw [show Pricing.quota x (d+1) = Route.Game.width x*Pricing.quota x d by
    unfold Pricing.quota; rw [pow_succ]; ring] at hs
  obtain ⟨hp,hb,hc,ht⟩ := part_spec he hq hw.even hs
  refine ⟨hp,hb,?_,?_⟩
  · intro u hu
    obtain ⟨ha,he,hk⟩ := hc _ hu
    have hsub : u.Sublist (Pricing.chunks x d w).flatten := List.sublist_flatten_of_mem hu
    have hn := hsub.nodup (hp.nodup_iff.mpr hw.nodup)
    exact ⟨⟨fun v hv => hw.fit _ (hp.mem_iff.mp (hsub.subset hv)),hn,he,ha,
      ((hsub.length_le.trans hp.length_eq.le).trans_lt hw.limit),hw.log⟩,hk⟩
  · have := Route.Game.P.width_time (groups x)
    unfold chunks; rw [time_seq]
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left ht _) _)
    unfold quota width; scalar_time; simp only [nat_time,powI_time]; unfold groups at *; ring_nf at *; omega
end P
end
end WM.Pricing
