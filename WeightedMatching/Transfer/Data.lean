import WeightedMatching.Transfer.Proof

namespace WM.Route.Transfer.P
open Machine Machine.Code Trie
noncomputable section

def token : Code ℝ (fun y : Book × ℕ => Transfer.token y.1 y.2) :=
  (((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq Trie.P.get).binary (atom .zeroI) .getD).pair arg.snd

def assign : Code ℝ (fun y : Book × List ℕ => Transfer.assign y.1 y.2) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq token)

def rep : Code ℝ (fun y : ℕ × T ℕ × ℕ => Transfer.rep y.1 y.2.1 y.2.2) :=
  (nat 2).binary (Trie.P.get.binary (atom .oneI) .getD) .mulI

def raw : Code ℝ (fun y : ℕ × T ℕ × List ℕ => Transfer.raw y.1 y.2.1 y.2.2) :=
  arg.snd.snd.flatMap
    ((((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq rep).pair arg.snd).seq replicate)

def record : Code ℝ (fun y : ℕ × List ℕ => Transfer.record y.1 y.2) :=
  (arg.fst.pair ((arg.fst.pair (arg.snd.seq enum)).seq Trie.P.table)).pair (arg.snd.len.seq range)

def copies : Code ℝ (fun y : ℕ × T ℕ × List ℕ => Transfer.copies y.1 y.2.1 y.2.2) :=
  (arg.fst.pair raw).seq record

abbrev Fill := (Settings × Source) × Slots × Token
def insert : Code ℝ (fun y : Fill => includeSlot y.1.1 y.2.2 y.2.1) :=
  let dest := arg.snd.snd.fst
  let old := (arg.fst.fst.pair (arg.snd.fst.pair dest)).seq Route.P.slots
  (arg.fst.fst.fst.fst.pair (arg.snd.fst.pair (dest.pair
    ((arg.snd.snd.snd.binary old .cons).unary .some)))).seq Trie.P.write
def arrange : Code ℝ (fun y : Settings × Source => Transfer.arrange y.1 y.2) :=
  backward arg.snd (atom .empty) insert

def lift : Code ℝ (fun y : ℕ × List ℕ => Transfer.lift y.1 y.2) :=
  arg.snd.map (arg.fst.fst.pair arg.snd)
def collect : Code ℝ (fun y : Settings × Slots × List ℕ => Transfer.collect y.1 y.2.1 y.2.2) :=
  arg.snd.snd.flatMap
    ((arg.snd.pair ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Route.P.slots)).seq lift)

theorem token_time (d : Book) (i : ℕ) : token.time (d,i) ≤ 151*d.1+70 := by
  have := Trie.P.get_time (W := ℝ) d.1 i d.2
  unfold token; scalar_time; omega

theorem assign_time (d : Book) (l : List ℕ) :
    assign.time (d,l) ≤ (151*d.1+128)*l.length+9 := by
  apply le_trans (map_le _ _ _ (151*d.1+85) ?_)
  · scalar_time; ring_nf; omega
  · intro i _
    have := token_time d i
    scalar_time; omega

theorem rep_time (n : ℕ) (t : T ℕ) (i : ℕ) :
    rep.time (n,t,i) ≤ 151*n+67 := by
  have := Trie.P.get_time (W := ℝ) n i t
  unfold rep; simp only [binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,nat_time]; omega

theorem raw_time (n : ℕ) (w : T ℕ) (v : List ℕ) :
    raw.time (n,w,v) ≤ (151*n+170)*v.length + 56*(Transfer.raw n w v).length+11 := by
  apply le_trans (flatMap_pay _ _ _ (151*n+120) 18 ?_)
  · scalar_time; unfold Transfer.raw; ring_nf; omega
  · intro i _
    have := rep_time n w i
    have := replicate_time (W := ℝ) (Transfer.rep n w i) i
    scalar_time; rw [List.length_replicate]; omega

theorem record_time (n : ℕ) (v : List ℕ) :
    record.time (n,v) ≤ (231*n+310)*v.length+100 := by
  have := enum_time (W := ℝ) v
  have := range_time (W := ℝ) v.length
  have := len_le (W := ℝ) arg.snd (n,v)
  have ht := Trie.P.table_time (W := ℝ) n ((List.range v.length).zip v)
  rw [List.length_zip,List.length_range,min_self] at ht
  unfold record; simp only [arg,snd,fst,time_seq,time_atom,WM.Machine.Op.steps,time_pair] at *; ring_nf at *; omega

theorem copies_time (n : ℕ) (w : T ℕ) (v : List ℕ) :
    copies.time (n,w,v) ≤ 400*(n+1)*(v.length+(Transfer.raw n w v).length+1) := by
  have := raw_time n w v
  have := record_time n (Transfer.raw n w v)
  unfold copies; scalar_time; ring_nf at *; omega

theorem insert_time (x : Settings) (l : Source) (t : Slots) (a : Token) :
    insert.time ((x,l),t,a) ≤ 382*bits x+220 := by
  have := Route.P.slots_time x t a.1
  have := Trie.P.write_time (W := ℝ) (bits x) a.1 t (some (a.2::slots x t a.1))
  unfold insert; scalar_time; unfold bits at *; omega

theorem arrange_time (x : Settings) (l : Source) :
    arrange.time (x,l) ≤ (382*bits x+245)*l.length+10 := by
  apply le_trans (backward_le _ _ _ _ _ (fun a _ t => insert_time x l t a))
  scalar_time; ring_nf; omega

theorem lift_time (v : ℕ) (l : List ℕ) : lift.time (v,l) ≤ 54*l.length+9 := by
  apply le_trans (map_le _ _ _ 11 (by intros; scalar_time; omega))
  scalar_time; omega

theorem collect_time (x : Settings) (t : Slots) (v : List ℕ) :
    collect.time (x,t,v) ≤ (151*bits x+170)*v.length+92*(Transfer.collect x t v).length+11 := by
  apply le_trans (flatMap_pay _ _ _ (151*bits x+120) 54 ?_)
  · scalar_time; unfold Transfer.collect; ring_nf; omega
  · intro i _
    have := Route.P.slots_time x t i
    have := lift_time i (slots x t i)
    scalar_time; unfold Transfer.lift; rw [List.length_map]; omega

end
end WM.Route.Transfer.P
