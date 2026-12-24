import WeightedMatching.Greedy.One

namespace WM.Route.Greedy.P
open Machine Machine.Code Trie
noncomputable section

def darts : Code ℝ Greedy.darts :=
  arg.flatMap ((arg.snd.pair (atom (.flag true))).binary
    ((arg.snd.pair (atom (.flag false))).binary (atom .nil) .cons) .cons)

def entries : Code ℝ Greedy.entries := arg.map (arg.snd.fst.pair arg.snd)

def make : Code ℝ (fun a : (ℕ × ℕ × ℕ × Bool) × List Edge =>
    Greedy.make a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) :=
  arg.fst.pair (((arg.fst.fst.pair (arg.snd.seq darts)).seq (Trie.P.group Route.P.tail)).pair
    ((arg.fst.fst.pair (arg.snd.seq entries)).seq Trie.P.table))

def settings : Code ℝ Greedy.settings :=
  ((arg.fst.fst.pair (arg.fst.snd.fst.pair ((atom .oneI).pair (atom (.flag true))))).pair arg.snd).seq make

def goals : Code ℝ (fun a : ℕ × List ℕ => Greedy.goals a.1 a.2) := Trie.P.group arg

def tokens : Code ℝ Greedy.tokens := arg.map (arg.snd.pair arg.snd)
def unused : Code ℝ (fun a : (Settings × State) × List ℕ => Greedy.unused a.1.1 a.1.2 a.2) :=
  arg.snd.filter (((((arg.fst.fst.fst.pair
    ((arg.fst.fst.snd.seq Route.P.room).pair arg.snd)).seq Route.P.slots).unary .head?).unary .present))

theorem darts_time (l : List Edge) : darts.time l ≤ 150*l.length+7 := by
  apply le_trans (flatMap_le _ _ _ 24 2 ?_)
  · scalar_time; omega
  · intro e _
    exact ⟨by scalar_time; omega,le_rfl⟩

theorem entries_time (l : List Edge) : entries.time l ≤ 52*l.length+7 := by
  apply le_trans (map_le _ _ _ 9 (by intros; scalar_time; omega))
  scalar_time; omega

theorem make_time (n H C : ℕ) (b : Bool) (l : List Edge) :
    make.time ((n,H,C,b),l) ≤ (995*n+756)*l.length+61 := by
  have hh : ∀ d, Route.P.tail.time d ≤ 12 := by
    intro d; unfold Route.P.tail; scalar_time; split <;> omega
  have := darts_time l
  have := entries_time l
  have hg := Trie.P.group_time Route.P.tail hh n (Greedy.darts l)
  have ht := Trie.P.table_time (W := ℝ) n (Greedy.entries l)
  rw [length_darts] at hg
  rw [show (Greedy.entries l).length = l.length by simp [Greedy.entries]] at ht
  unfold make; scalar_time; ring_nf at *; omega

theorem settings_time (n H z : ℕ) (l : List Edge) :
    settings.time ((n,H,z),l) ≤ (995*n+756)*l.length+90 := by
  have := make_time n H 1 true l
  unfold settings; scalar_time; omega

theorem goals_time (n : ℕ) (a : List ℕ) :
    goals.time (n,a) ≤ (382*n+211)*a.length+9 := by
  have := Trie.P.group_time arg (c := 1) (by intro; exact le_rfl) n a
  unfold goals
  rw [show 382*n+211 = 382*n+210+1 by omega]
  exact this

theorem tokens_time (a : List ℕ) : tokens.time a ≤ 50*a.length+7 := by
  apply le_trans (map_le _ _ _ 7 (by intros; scalar_time; omega))
  scalar_time; omega

theorem unused_time (x : Settings) (s : State) (a : List ℕ) :
    unused.time ((x,s),a) ≤ (151*bits x+147)*a.length+9 := by
  apply le_trans (filter_le _ _ _ (151*bits x+98) ?_)
  · scalar_time; ring_nf; omega
  · intro i _
    have := Route.P.slots_time x (room s) i
    unfold Route.P.room; scalar_time; unfold room at *; omega

end
end WM.Route.Greedy.P
