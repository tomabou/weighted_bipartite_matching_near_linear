import WeightedMatching.Forest.Programs
namespace WM.Forest
open Machine Machine.Code
open Cable (Tap)
noncomputable section
def fee (n b h : ℕ) := 6000*(h+1)*(n+b+1)*(b^h+1)

namespace P
variable {b h n : ℕ}
theorem span_time (b d : ℕ) : span.time (b,d) ≤ 20*d+15 := by
  rw [span,time_castFun]
  apply le_trans (times_le _ _ _ _ 12 (by intros; scalar_time; omega))
  scalar_time; omega
theorem digit_time (b c d : ℕ) : digit.time (b,c,d) ≤ 20*d+70 := by
  have := span_time b d
  unfold digit; scalar_time; rw [time_castFun]; scalar_time; omega

theorem connect_time (hb : 0<b) (c : ℕ) (p : Wiring.Write) :
    connect.time (b,c,p) ≤ 20*p.1+15*b+145 := by
  have := digit_time b c p.1
  have := nth_time (W:=ℝ) (Forest.digit b c p.1) p.2.2 Cable.idle
  have : Forest.digit b c p.1<b := Nat.mod_lt _ hb
  unfold connect Cable.P.idle; scalar_time; omega

theorem rewire_time (hb : 0<b) (n : ℕ) (u : Item h) (r : Raw) (p : Wiring.Write) (hd : p.1≤h) :
    (rewire h).time (n,b,u,r,p) ≤ 3800*(h+1)*(n+b+1) := by
  have := connect_time hb u.1 p
  have := Wire.P.go_time (h+1) n p.1 u.2 p.2.1
    (.inr (some (Cable.port p.2.2 (Forest.digit b u.1 p.1)))) r
  unfold rewire; scalar_time; ring_nf at *; omega

theorem receive_time (n b : ℕ) (u : Item h) (r : Raw) (a : ℝ) (p : Tap) (hd : p.1≤h) :
    (receive h).time (n,b,u,r,a,p) ≤ 3800*(h+1)*(n+b+1) := by
  have := span_time b p.1
  have := Wire.P.go_time (h+1) n p.1 u.2 p.2.1 (.inl (a*p.2.2)) r
  unfold receive; scalar_time; split <;> ring_nf at * <;> omega

theorem clear_time (n : ℕ) (t : Tree h) (i : ℕ) (r : Raw) :
    (clear h).time (n,t,i,r) ≤ 3700*(h+1)*(n+1) := by
  have := Wire.P.edit_time h n t i (.inr none) r
  unfold clear; scalar_time; ring_nf at *; omega

theorem empty_time (n b h : ℕ) : (empty h).time b ≤ fee n b h := by
  rw [empty,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (tabulate_le _ _ _ (4*h+10) ?_) _) _)
  · rw [time_atom,powI_time]; simp only [WM.Machine.Op.steps]; unfold fee; ring_nf; omega
  · intro c _
    have := Wire.P.blank_time (W:=ℝ) (h+1) (b,c)
    scalar_time; omega

theorem write_time (hb : 0<b) {x : SetUp h} (hx : x.2.length=b^h) (n : ℕ)
    {p : Wiring.Write} (hd : p.1≤h) : (write h).time (n,b,x,p) ≤ fee n b h := by
  have := Trie.P.get_time (W:=ℝ) n p.2.1 x.1
  unfold write; scalar_time
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (map_le _ _ _ (3800*(h+1)*(n+b+1)+90) ?_) _) _) _) _)
  · scalar_time; rw [hx]; unfold fee; ring_nf at *; omega
  · intro u _
    have := rewire_time hb n u (Trie.get n x.1 p.2.1) p hd
    scalar_time; omega

theorem inject_time {x : SetUp h} (hx : x.2.length=b^h) (n : ℕ)
    (a : ℝ) {p : Tap} (hd : p.1≤h) : (inject h).time (n,b,x,a,p) ≤ fee n b h := by
  have := Trie.P.get_time (W:=ℝ) n p.2.1 x.1
  unfold inject; scalar_time
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (map_le _ _ _ (3800*(h+1)*(n+b+1)+90) ?_) _) _) _) _)
  · scalar_time; rw [hx]; unfold fee; ring_nf at *; omega
  · intro u _
    have := receive_time n b u (Trie.get n x.1 p.2.1) a p hd
    scalar_time; omega

theorem reset_time {x : SetUp h} (hx : x.2.length=b^h) (n i : ℕ) (r : Raw) :
    (reset h).time (n,x,i,r) ≤ fee n b h := by
  have := Trie.P.write_time (W:=ℝ) n i x.1 r
  rw [reset,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (map_le _ _ _ (3700*(h+1)*(n+1)+60) ?_) _) _)
  · scalar_time; rw [hx]; unfold fee; ring_nf at *; omega
  · intro u _
    have := clear_time n u.2 i r
    scalar_time; omega

theorem read_time {x : SetUp h} (hx : x.2.length=b^h) (n i : ℕ) :
    (read h).time (n,x,i) ≤ fee n b h := by
  rw [read,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (map_le _ _ _ ((151*n+220)*(h+1)+60) ?_) (sumW_time _)) _)
  · scalar_time; rw [List.length_map,hx]; unfold fee; ring_nf; omega
  · intro u _
    have := Wire.P.atNode_time (h+1) n u.2 i
    scalar_time; omega

theorem peek_time {x : SetUp h} (hx : x.2.length=b^h) (n : ℕ) :
    (peek h).time x ≤ fee n b h := by
  rw [peek]
  apply le_trans (backward_le _ _ _ _ (4*h+72) ?_)
  · scalar_time; rw [hx]; unfold fee; ring_nf; omega
  · intro u _ v
    have := Wire.P.peek_time (h+1) u.2
    scalar_time; cases Wire.peek u.2 <;> simp only [Option.elim] <;> omega
end P
end
end WM.Forest
