import WeightedMatching.Repair.Programs
namespace WM.Route.Repair
open Machine Machine.Code Cut
noncomputable section

def launch (g : ℕ) (s : Scene) := Transfer.top (Game.strategy g) ((law s).1,plan s)
def extract (s : Scene) (t : Transfer.Trace) := deposit (width s) Journal.empty t.2.1 t.2.2
def restart (g : ℕ) (s : Scene) : Answer := (launch g s).elim (fun t => .inl (extract s t)) Sum.inr

def topFee (p : Rule) (g : ℕ) := (turns p+1)*
  (300000*(bitsOf p+1)*(2*radius p+1)+2*Game.price p.1 (Game.complexity g p.1))
namespace P
def launch (g : ℕ) : Code ℝ (Repair.launch g) :=
  (law.fst.pair plan).seq (Transfer.P.top (Game.P.strategy g))
def extract : Code ℝ (fun y : Scene × Transfer.Trace => Repair.extract y.1 y.2) :=
  ((arg.fst.seq width).pair (Journal.P.empty.pair arg.snd.snd)).seq deposit
def restart (g : ℕ) : Code ℝ (Repair.restart g) := caseSum (launch g) extract.inl arg.snd.inr
end P

variable {s : Scene} {V : Verts} {E : Edges} {m : Mass} {g d : ℕ} {t : Transfer.Trace}

theorem SceneOK.fresh (h : SceneOK s V E m g d)
    (ht : Transfer.result (law s).1 (plan s) E m (.inl t)) :
    Fresh s V E m m 0 (Repair.size s) (extract s t) ∧
    mass t.2.2 ≤ turns (law s)*(2*radius (law s)*Repair.size s) ∧
    t.2.2.length ≤ turns (law s)*Repair.size s ∧ t.2.1.length ≤ Repair.size s := by
  have hr := (h.top.success ht).1
  have hq : Within V t.2.1 := by
    rw [← h.points]
    exact fun _ ha => h.top.roll.sub _ (hr.inside _ (List.mem_append_left _ ha))
  have hy := hr.routes
  have hh := Repair.top h.top ht
  have hu := hr.length
  have hw := hr.mass
  rw [h.points] at hh hu hw
  change Routes E _ (turns (law s)*capacity (graph s)) at hy
  change _ ≤ turns (law s)*(Route.height (graph s)*volume m V) at hw
  rw [h.height,← h.size] at hw
  rw [← h.size] at hu
  rw [h.cap] at hy
  have hc : Certificate V E m m (degreeAt (law s) 0) (lossAt (law s) 0)
      (loadAt (law s) 0) (freq t.2.1) (Journal.paths [] ++ t.2.2) := by
    simp only [lossAt,pow_zero,one_mul,loadAt,add_zero]
    unfold Transfer.config at hh
    change Certificate V E m m _ _ (_*capacity (graph s)) _ _ at hh
    rw [h.cap] at hh; exact hh
  have hn : Journal.empty.1.1+t.2.2.length ≤ limit (law s) 0 := by
    rw [limit,add_zero,show Journal.empty.1.1 = 0 from rfl,zero_add]
    exact hu.trans (Nat.mul_le_mul_left _ (h.size.le.trans h.range.bound.le))
  obtain ⟨ho,he⟩ := saved h (Nat.zero_le d) (Journal.valid_empty _ _ 0) hy (by
    rw [loadAt,zero_add,add_zero]) hn hq hc
  have hl : 8*margin (law s)*t.2.1.length ≤ Repair.size s := by
    apply (Nat.mul_le_mul_left _ hr.lost).trans
    change 8*margin (law s)*(turns (law s)*(2*(Repair.size s/(16*turns (law s)*margin (law s))))) ≤ _
    rw [← mul_assoc,← mul_assoc,show 8*margin (law s)*turns (law s)*2 =
      16*turns (law s)*margin (law s) by ring]
    exact Nat.mul_div_le _ _
  have := h.params.margin_pos
  exact ⟨⟨ho,by rw [extract,he]; exact hl⟩,hw,hu,(Nat.le_mul_of_pos_left _ (by omega)).trans hl⟩

theorem P.extract_time (h : SceneOK s V E m g d)
    (ht : Transfer.result (Repair.law s).1 (Repair.plan s) E m (.inl t)) :
    Fresh s V E m m 0 (Repair.size s) (Repair.extract s t) ∧
    extract.time (s,t) ≤ 2000*(Repair.width s+1)*(Repair.turns (Repair.law s)+1)*
      (2*radius (Repair.law s)+1)*(Repair.size s+1) := by
  obtain ⟨ho,hm,hl,hq⟩ := h.fresh ht
  refine ⟨ho,?_⟩
  have he := Nat.mul_le_mul_left (600*(Repair.width s+1))
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hm hl) hq) 1)
  have ht := deposit_time (Repair.width s) Journal.empty t.2.1 t.2.2
  change deposit.time (Repair.width s,Journal.empty,t.2) ≤ _ at ht
  unfold extract width bitsOf law Journal.P.empty; scalar_time
  unfold Repair.width Repair.bitsOf Repair.law at *
  ring_nf at *; omega

theorem P.launch_spec (h : SceneOK s V E m g d) :
    Transfer.result (Repair.law s).1 (Repair.plan s) E m (Repair.launch g s) ∧
    (launch g).time s ≤ (Repair.turns (Repair.law s)+1)*
      (270000*(Repair.width s+1)*(2*radius (Repair.law s)+1)+
        2*Game.price (Repair.law s).1 (Game.complexity g (Repair.law s).1))*(Repair.size s+1) := by
  have he := Transfer.top_repair h.top
  dsimp only at he
  rw [Code.value] at he
  refine ⟨he.1,?_⟩
  have ht := he.2
  change (Transfer.P.top (Game.P.strategy g)).time _ ≤ _ at ht
  rw [h.points,← h.size,Transfer.price,Transfer.perRound,Transfer.effort] at ht
  have ha : Transfer.config (Repair.plan s) = graph s := rfl
  rw [ha,h.height,← h.index] at ht
  have hp := plan_time h
  rw [launch,time_seq,time_pair]
  have hx : law.fst.time s ≤ 10 := by unfold law; scalar_time; omega
  unfold Repair.width Repair.bitsOf Repair.turns at *; ring_nf at *; omega

theorem top_level (h : SceneOK s V E m g d) :
    Result s V E m m d 0 (size s) (restart g s) ∧
    (P.restart g).time s ≤ topFee (law s) g*(size s+1) := by
  obtain ⟨he,ht⟩ := P.launch_spec h
  rw [restart,P.restart,time_caseSum]
  cases eq : launch g s with
  | inl t =>
    rw [eq] at he
    obtain ⟨ho,hu⟩ := P.extract_time h he
    refine ⟨ho,?_⟩
    simp only [Sum.elim_inl,time_inl]
    unfold topFee width at *; ring_nf at *; omega
  | inr w =>
    rw [eq] at he
    change Transfer.Failure _ _ _ w at he
    have hf := he.1
    rw [h.points] at hf
    refine ⟨⟨hf,large h.params he.2⟩,?_⟩
    simp only [Sum.elim_inr]
    scalar_time; unfold topFee width at *; ring_nf at *; omega

end
end WM.Route.Repair
