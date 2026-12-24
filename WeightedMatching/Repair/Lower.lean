import WeightedMatching.Repair.Supply

namespace WM.Route.Repair
open Machine Machine.Code Cut Tally
noncomputable section
abbrev Local := Scene × Level × ℕ
def send (s : Scene) (a : Level) (u : ℕ) := Cut.repair (job s a u)
def make (s : Scene) (a : Level) (z : Source × Walks) := deposit (width s) a.1 z.1 z.2
def renew (s : Scene) (a : Level) (u : ℕ) : Answer :=
  (send s a u).elim (fun z => .inl (make s a z)) Sum.inr

variable {s : Scene} {V : Verts} {E : Edges} {m γ : Mass} {a : Level}
  {g d j i u : ℕ} {q : Source} {y : Walks}

theorem SceneOK.saved_lower (h : SceneOK s V E m g d) (hj : j+1 ≤ d)
    (ha : Good (law s) V E m γ j a) (hu : Safe s a i)
    (hy : Success (graph s) V E (supply s a) (reserve s) (u/(8*margin (law s))) q y) :
    Fresh s V E m γ (j+1) u (make s a (q,y)) ∧
    q.length+y.length = (supply s a).length ∧ mass y ≤ 2*radius (law s)*(supply s a).length := by
  have hl := hy.supply.length_eq
  rw [List.length_append,List.length_map] at hl
  have hp := hu.small ha
  obtain ⟨r,l,hr,hv,hc,hn⟩ := ha
  obtain ⟨hi,he,_⟩ := source_info (s := s) (a := a) hr
  have hh := lower hc hi he h.slots (h.params.loss_pos j) (by
    have := loss_mono (law s) hj
    rw [loss_succ] at this
    have := h.params.copies; omega) hy
  have hs := hy.routes
  rw [h.cap] at hs hh
  rw [← load_succ,← loss_succ,← degreeAt] at hh
  have hq : Within V q :=
    fun _ ha => hi _ (hy.supply.mem_iff.mp (List.mem_append_left _ ha))
  have hb : a.1.1.1+y.length ≤ limit (law s) (j+1) := by
    have := h.range.bound
    rw [h.size] at hp
    rw [limit_succ]; exact Nat.add_le_add hn (by omega)
  obtain ⟨ho,hx⟩ := saved h hj hv hs (load_succ _ _).symm hb hq hh
  refine ⟨⟨ho,?_⟩,hl,?_⟩
  · change 8*margin _*count (deposit (width s) a.1 q y) ≤ _
    rw [hx]; exact (Nat.mul_le_mul_left _ hy.lost).trans (Nat.mul_div_le _ _)
  · rw [← h.height]; exact hy.size

namespace P
def supply : Code ℝ (fun x : Scene × Level => Repair.supply x.1 x.2) :=
  (((arg.fst.seq width).pair arg.snd.snd).seq Tally.P.list).flatMap
    ((arg.fst.fst.fst.fst.snd.snd.fst.pair arg.snd).seq replicate)
def job : Code ℝ (fun x : Local => Repair.job x.1 x.2.1 x.2.2) :=
  let p := arg.fst.seq law
  let z := arg.snd.snd.binary ((nat 8).binary (p.seq margin) .mulI) .divI
  (arg.fst.fst.snd.fst.pair (((arg.fst.pair arg.snd.fst).seq supply).pair
    arg.fst.fst.snd.snd)).pair (z.pair (p.snd.fst.fst.pair p.snd.fst.snd.fst))
def send : Code ℝ (fun x : Local => Repair.send x.1 x.2.1 x.2.2) := job.seq Cut.P.repair
def make : Code ℝ (fun x : Local × Source × Walks => Repair.make x.1.1 x.1.2.1 x.2) :=
  ((arg.fst.fst.seq width).pair (arg.fst.snd.fst.fst.pair arg.snd)).seq deposit
def renew : Code ℝ (fun x : Local => Repair.renew x.1 x.2.1 x.2.2) :=
  caseSum send make.inl arg.snd.inr

theorem supply_time (hp : Rules (Repair.law s) g d) (ha : Good (Repair.law s) V E m γ j a) :
    supply.time (s,a) ≤ 800*(Repair.width s+1)*((Repair.supply s a).length+1) := by
  obtain ⟨r,l,hr,_⟩ := ha
  have hm := hp.mult_pos
  have he := (source_info (s := s) (a := a) hr).2.2
  have hx : (list (Repair.width s) a.2).length = a.2.1 := hr.toValid.enumerate.1
  unfold supply
  apply le_trans (flatMap_le _ _ _ (18*mult (Repair.law s)+50) (mult (Repair.law s)) ?_)
  · have := Tally.P.list_time (Repair.width s) a.2
    have hh := Nat.mul_le_mul_left (Repair.width s+1) (Nat.le_mul_of_pos_left (count a) hm)
    rw [hx,he]
    unfold width law bitsOf; scalar_time
    unfold Repair.width Repair.law Repair.bitsOf count at *; ring_nf at *; omega
  · intro t _
    have := replicate_time (W := ℝ) (mult (Repair.law s)) t
    constructor
    · scalar_time; unfold mult Repair.law at *; omega
    · exact List.length_replicate.le

theorem job_time (h : SceneOK s V E m g d) (ha : Good (Repair.law s) V E m γ j a) (u : ℕ) :
    job.time (s,a,u) ≤ 1300*(Repair.width s+1)*((Repair.supply s a).length+1) := by
  have := supply_time h.params ha
  have := margin_time (Repair.law s)
  unfold job law; scalar_time; rw [nat_time]
  unfold Repair.law at *; ring_nf at *; omega

theorem send_time (h : SceneOK s V E m g d) (hj : j ≤ d) (ha : Good (Repair.law s) V E m γ j a)
    (hu : Safe s a i) (u : ℕ) :
    send.time (s,a,u) ≤ 50000*(Repair.width s+1)*(2*radius (Repair.law s)+1)*
      ((Repair.supply s a).length+1) := by
  have ht := Cut.P.repair_time (h.ready hj ha hu) (u/(8*Repair.margin (Repair.law s)))
  rw [h.height,← h.index] at ht
  change Cut.P.repair.time (Repair.job s a u) ≤ _ at ht
  have := job_time h ha u
  rw [send,time_seq]; ring_nf at *; omega
end P

def fee (p : Rule) := 55000*(bitsOf p+1)*(2*radius p+1)*(base p+1)

theorem lower_level (h : SceneOK s V E m g d) (hj : j+1 ≤ d)
    (ha : Good (law s) V E m γ j a) (hu : Safe s a (i+1)) :
    Result s V E m γ d (j+1) (scale s i) (renew s a (scale s i)) ∧
      P.renew.time (s,a,scale s i) ≤ fee (law s)*(scale s i+1) := by
  have hj' := Nat.le_of_succ_le hj
  have ht := P.send_time h hj' ha hu (scale s i)
  have he := (h.ready hj' ha hu).correct (scale s i / (8*margin (law s)))
  change Cut.Result _ _ _ _ _ _ _ _ (send s a (scale s i)) at he
  have hb := Nat.mul_le_mul_left (55000*(width s+1)*(2*radius (law s)+1))
    (Nat.add_le_add_right (hu.bound h ha) 1)
  rw [renew,P.renew,time_caseSum]
  cases eq : send s a (scale s i) with
  | inl z =>
    rw [eq] at he
    obtain ⟨ho,hl,hm⟩ := h.saved_lower hj ha hu (q := z.1) (y := z.2) he
    refine ⟨ho,?_⟩
    have hx := Nat.mul_le_mul_left (600*(width s+1)) (Nat.add_le_add_right
      (Nat.add_le_add hm (le_of_eq ((add_comm _ _).trans hl))) 1)
    have hy := P.deposit_time (width s) a.1 z.1 z.2
    change P.deposit.time (width s,a.1,z) ≤ _ at hy
    simp only [Sum.elim_inl,time_inl]
    unfold P.make P.width P.bitsOf P.law
    scalar_time; unfold fee width bitsOf law at *; ring_nf at *; omega
  | inr w =>
    rw [eq] at he
    change _ ∧ _ ∧ _ at he
    refine ⟨h.failure he.1 he.2.1,?_⟩
    simp only [Sum.elim_inr]
    scalar_time; unfold fee width at *; ring_nf at *; omega

end
end WM.Route.Repair
