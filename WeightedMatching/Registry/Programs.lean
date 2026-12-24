import WeightedMatching.Registry.Read
namespace WM.Registry.P
open Layer (Arc key)
open Oracle (Arcs)
open Machine Machine.Code
noncomputable section

abbrev Request := ℕ × Book × Arc
def add : Code ℝ (fun a : ℕ × Book × Arc × Bool =>
    Registry.add a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let i := arg.snd.snd.fst.fst.fst
  let s := arg.snd.fst
  (i.binary s.fst .cons).pair ((arg.fst.pair (s.snd.pair (i.pair arg.snd.snd))).seq Trie.P.store)
def remove : Code ℝ (fun a : Request => Registry.remove a.1 a.2.1 a.2.2) :=
  let k := arg.snd.snd.fst.fst
  arg.snd.fst.fst.pair ((arg.fst.pair (arg.snd.fst.snd.pair (k.pair (atom .none)))).seq Trie.P.write)
def build : Code ℝ (fun a : ℕ × Arcs => Registry.build a.1 a.2) :=
  backward arg.snd ((atom .nil).pair (atom .empty))
    ((arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair (atom (.flag true))))).seq add)
def ordinary : Code ℝ (fun a : Request => Registry.ordinary a.1 a.2.1 a.2.2) :=
  let k := arg.snd.snd.fst.fst
  caseOpt ((arg.fst.pair (arg.snd.fst.snd.pair k)).seq Trie.P.get)
    (atom (.flag false)) arg.snd.snd
def item : Code ℝ (fun a : ℕ × Book × ℕ => Registry.item a.1 a.2.1 a.2.2) :=
  caseOpt ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.get)
    (atom .nil) (arg.snd.fst.binary (atom .nil) .cons)
def read : Code ℝ (fun a : ℕ × Book => Registry.read a.1 a.2) :=
  let ids := (arg.fst.pair arg.snd.fst).seq (Trie.P.unique arg)
  ids.flatMap ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq item)
theorem add_time (n : ℕ) (t : Book) (e : Arc) (b : Bool) :
    add.time (n,t,e,b) ≤ 231*n+175 := by
  have := Trie.P.store_time n t.2 e.1.1 (e,b); unfold add; scalar_time; omega
theorem remove_time (n : ℕ) (t : Book) (e : Arc) :
    remove.time (n,t,e) ≤ 231*n+125 := by
  have := Trie.P.write_time (W:=ℝ) n e.1.1 t.2 none; unfold remove; scalar_time; omega
theorem build_time (n : ℕ) (l : Arcs) :
    build.time (n,l) ≤ 245*(n+1)*l.length+15 := by
  unfold build; apply le_trans (backward_le _ _ _ _ (231*n+210) ?_)
  · scalar_time; ring_nf; omega
  · intro e _ t; have := add_time n t e true; scalar_time; omega
theorem ordinary_time (n : ℕ) (t : Book) (e : Arc) :
    ordinary.time (n,t,e) ≤ 151*n+90 := by
  have := Trie.P.get_time (W:=ℝ) n e.1.1 t.2
  unfold ordinary; scalar_time; cases Trie.get n t.2 e.1.1 <;> simp only [Option.elim] <;> omega
theorem item_time (n : ℕ) (t : Book) (i : ℕ) :
    item.time (n,t,i) ≤ 151*n+90 := by
  have := Trie.P.get_time (W:=ℝ) n i t.2
  unfold item; scalar_time; cases Trie.get n t.2 i <;> simp only [Option.elim] <;> omega
theorem read_time (n : ℕ) (t : Book) (hf : Trie.Fits n t.1) :
    read.time (n,t) ≤ 600*(n+1)*t.1.length+40 := by
  have hu := Trie.P.unique_time (arg (Γ:=ℕ)) (c:=1) (fun _ => le_rfl) n t.1
  have hb : Trie.Bounded n id t.1 := hf
  have hh := Nat.mul_le_mul_left (50+(151*n+120)+38*1) (Trie.unique_sub hb).length_le
  unfold read; apply le_trans (flatMap_le _ _ _ (151*n+120) 1 ?_)
  · scalar_time; unfold arg at hu; unfold id at hh; ring_nf at *; omega
  · intro i _; have := item_time n t i
    refine ⟨by scalar_time; omega,?_⟩
    simp only [Registry.item]; cases Trie.get n t.2 i <;> simp

end
end WM.Registry.P
