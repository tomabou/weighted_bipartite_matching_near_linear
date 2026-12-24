import WeightedMatching.Protect.Round

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section

def params : Code ℝ Protect.params := arg.fst.fst.fst.fst.fst.pair (arg.fst.snd.pair arg.snd)

abbrev Input := Params × ℕ
def fp : Code ℝ (fun x : Input => (price x.1.1 x.1.2.2.2 x.2,price x.1.1 x.1.2.2.1 x.2)) :=
  ((arg.fst.fst.pair (arg.fst.snd.snd.snd.pair arg.snd)).seq Trie.P.price).pair
    ((arg.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd)).seq Trie.P.price)

abbrev Axis := ℕ × ℝ × ℝ × ℝ
def axis : Code ℝ (fun x : Input =>
    let p := price x.1.1 x.1.2.2.1 x.2
    let f := price x.1.1 x.1.2.2.2 x.2
    (x.1.1,2*x.1.2.1,p-f,f)) :=
  fp.extend (arg.fst.fst.fst.pair ((two.binary arg.fst.fst.snd.fst .times).pair
    ((arg.snd.snd.binary arg.snd.fst .minus).pair arg.snd.fst)))

def offsets : Code ℝ (fun x : Axis =>
    let y := origin x.1 x.2.1 x.2.2.1
    (x.2.2.2+y,mark x.2.1 x.2.2.1 y)) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq Robust.P.origin).extend
    ((arg.fst.snd.snd.snd.binary arg.snd .plus).pair
      ((arg.snd.binary arg.fst.snd.fst .plus).binary arg.fst.snd.snd.fst .minus))

def base : Code ℝ (fun x : Input => Protect.base x.1 x.2) := axis.seq offsets

abbrev Segment := (Params × ℝ) × Arc ℝ
def profile : Code ℝ (fun x : Segment => Protect.profile x.1.1 x.1.2 x.2) :=
  let y : Code ℝ (fun x : Segment =>
      (Protect.base x.1.1 (src x.2.1),Protect.base x.1.1 (dst x.2.1))) :=
    ((arg.fst.fst.pair arg.snd.fst.snd.fst).seq base).pair
      ((arg.fst.fst.pair arg.snd.fst.snd.snd.fst).seq base)
  y.extend ((((arg.fst.snd.snd.binary arg.fst.fst.snd (.quotient (div_zero (G₀ := ℝ)))).pair arg.fst.fst.fst.snd.fst).seq
    Robust.P.slope).pair ((arg.fst.snd.fst.snd.snd.snd.binary
      (arg.snd.fst.fst.binary arg.snd.snd.fst .minus) .minus).pair
        (arg.snd.fst.snd.pair arg.snd.snd.snd)))

def rows : Code ℝ (fun x : Jump => x.1.1.1.2.2.map
    (Protect.profile (Protect.params x) x.1.1.2.2)) :=
  arg.fst.fst.fst.snd.snd.map
    ((((arg.fst.seq params).pair arg.fst.fst.fst.snd.snd).pair arg.snd).seq profile)

def whenAt : Code ℝ Protect.whenAt :=
  (arg.fst.fst.fst.fst.fst.pair ((two.binary arg.fst.snd .times).pair rows)).seq Events.P.choose

def shifted : Code ℝ (fun x : (Params × ℝ) × ℕ => Protect.shifted x.1.1 x.1.2 x.2) :=
  (((arg.fst.fst.pair arg.snd).seq base).extend
    (branch (arg.snd.snd.binary arg.fst.fst.snd .le)
      (arg.snd.fst.binary (two.binary arg.fst.fst.fst.snd.fst .times) .plus)
      arg.snd.fst)).castFun (by intro x; simp only [Protect.shifted,decide_eq_true_eq])

def values : Code ℝ (fun x : Jump × ℝ => x.1.1.1.1.2.1.map
    (fun i => (i,Protect.shifted (Protect.params x.1) x.2 i))) :=
  arg.fst.fst.fst.fst.snd.fst.map
    (arg.snd.pair ((((arg.fst.fst.seq params).pair arg.fst.snd).pair arg.snd).seq shifted))

def jump : Code ℝ Protect.jump :=
  whenAt.extend ((arg.fst.fst.fst.fst.fst.fst.pair values).seq Trie.P.table)

theorem params_time (x : Jump) : params.time x ≤ 22 := by unfold params; scalar_time; omega

theorem axis_time (x : Input) : axis.time x ≤ 302*x.1.1 + 201 := by
  have := Trie.P.price_time x.1.1 x.1.2.2.1 x.2
  have := Trie.P.price_time x.1.1 x.1.2.2.2 x.2
  unfold axis fp; scalar_time; rw [two_time]; omega

theorem offsets_time (x : Axis) : offsets.time x ≤ 110*x.1+280 := by
  have := Robust.P.origin_time x.1 x.2.1 x.2.2.1
  unfold offsets; scalar_time; omega

theorem base_time (d : Params) (i : ℕ) : base.time (d,i) ≤ 412*d.1+482 := by
  have ha := axis_time (d,i)
  rw [base,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add ha (offsets_time _)) _)
  dsimp only; omega

theorem profile_time (d : Params) (T : ℝ) (e : Arc ℝ) :
    profile.time ((d,T),e) ≤ 824*d.1+1120 := by
  have := base_time d (src e.1)
  have := base_time d (dst e.1)
  have := Robust.P.slope_time (e.2/T) d.2.1
  unfold src dst at *
  unfold profile; scalar_time; omega

theorem shifted_time (d : Params) (ξ : ℝ) (i : ℕ) :
    shifted.time ((d,ξ),i) ≤ 412*d.1+555 := by
  have := base_time d i
  unfold shifted; rw [time_castFun]; scalar_time; rw [two_time]; split <;> omega

theorem rows_time (x : Jump) :
    rows.time x ≤ 1230*(x.1.1.1.1.1+1)*(x.1.1.1.2.2.length+1) := by
  unfold rows
  apply le_trans (map_le _ _ _ (824*x.1.1.1.1.1+1175) ?_)
  · scalar_time; ring_nf; omega
  · intro e _
    have := params_time x
    have hh := profile_time (Protect.params x) x.1.1.2.2 e
    scalar_time
    simp only [Protect.params] at hh ⊢
    omega

theorem values_time (x : Jump) (ξ : ℝ) :
    values.time (x,ξ) ≤ 660*(x.1.1.1.1.1+1)*(x.1.1.1.2.1.length+1) := by
  unfold values
  apply le_trans (map_le _ _ _ (412*x.1.1.1.1.1+610) ?_)
  · scalar_time; ring_nf; omega
  · intro i _
    have := params_time x
    have hh := shifted_time (Protect.params x) ξ i
    scalar_time
    simp only [Protect.params] at hh ⊢
    omega

theorem when_time (x : Jump) (h : 2*x.1.1.1.2.2.length ≤ 2^x.1.1.1.1.1) :
    whenAt.time x ≤ 2900*(x.1.1.1.1.1+1)*(x.1.1.1.2.2.length+1) := by
  have hr := rows_time x
  unfold whenAt
  rw [time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Events.P.choose_time _ _ _ (by rwa [List.length_map])) _) _)
  scalar_time
  rw [two_time,List.length_map]
  ring_nf at hr ⊢; omega

theorem jump_time (x : Jump) (h : 2*x.1.1.1.2.2.length ≤ 2^x.1.1.1.1.1) :
    jump.time x ≤ 3900*(x.1.1.1.1.1+1)*(x.1.1.1.2.1.length+x.1.1.1.2.2.length+1) := by
  have hw := when_time x h
  have hv := values_time x (Protect.whenAt x)
  rw [jump,extend,time_seq,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (Trie.P.table_time _ _) _) _) _) _)
  scalar_time
  rw [List.length_map]
  ring_nf at hw hv ⊢; omega

end
end WM.Protect.P
