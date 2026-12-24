import WeightedMatching.Fast.Assembly
namespace WM.Fast
open Machine Machine.Code Chain
open Route.Game.P (width width_time)
noncomputable section

def setupFee (J L : ℕ) :=
  (levels+1)*(230000*(depth J+1)^2+400*(L+J*levels+10)) +
    10000*(depth J+ports J+ports J^levels+L+K J L+2^L+levels+1)

namespace P
def n : Code ℝ Chain.n := (nat 128).binary arg .mulI
def bits : Code ℝ Chain.bits :=
  (((nat 4).seq (powI (levels+1))).binary n .mulI).binary (nat 3) .plusI
def K (J : ℕ) : Code ℝ (Chain.K J) := (Chain.P.root (depth J)).seq (powI 34)

def cfg (J : ℕ) : Code ℝ (fun a : ℕ × ℕ => Fast.cfg J a.1 a.2) :=
  let l := arg.fst
  let b := nat (ports J)
  let k := l.seq (K J)
  let m := l.seq width
  let t := (b.pair (k.seq toWeight)).seq (Desk.P.unit levels)
  ((l.seq n).pair (l.seq bits)).pair ((b.pair arg.snd).pair
    ((l.pair m).pair ((k.pair (m.seq toWeight)).pair ((k.seq toWeight).pair t))))
def data (J : ℕ) : Code ℝ (Chain.data J) :=
  ((n.pair arg).pair (width.pair (atom .zeroI))).seq (Chain.P.params (depth J) J levels)
def run (J : ℕ) : Code ℝ (Fast.run J) :=
  (((arg.fst.pair arg.snd.fst).seq (cfg J)).pair ((arg.fst.seq (data J)).pair arg.snd.snd)).seq
    (Engine.P.execute levels (system J))

theorem n_time (L : ℕ) : n.time L≤520 := by unfold n; scalar_time; rw [nat_time]; omega
theorem bits_time (L : ℕ) : bits.time L≤4*levels+580 := by
  have := n_time L
  unfold bits; scalar_time; simp only [nat_time,powI_time]; omega
theorem K_time (J L : ℕ) : (K J).time L≤40*(depth J+L+10) := by
  have := Chain.P.root_time (depth J) L
  unfold K; scalar_time; rw [powI_time]; omega

theorem cfg_time (J L r : ℕ) :
    (cfg J).time (L,r) ≤
    5000*(depth J+ports J+ports J^levels+L+Chain.K J L+2^L+levels+1) := by
  have := n_time L; have := bits_time L; have := K_time J L; have := width_time L
  have := toWeight_time (W:=ℝ) (Chain.K J L)
  have := toWeight_time (W:=ℝ) (2^L)
  have := Desk.P.unit_time (ports J) levels (Chain.K J L)
  unfold cfg; scalar_time; simp only [nat_time]; omega

theorem data_time (J L : ℕ) :
    (data J).time L≤(levels+1)*(230000*(depth J+1)^2+400*(L+J*levels+10)) + 22*L+550 := by
  have hh := Chain.P.params_time (depth J) J levels ((Chain.n L,L),2^L,0)
  have := width_time L; have := n_time L
  unfold data; scalar_time; dsimp only at hh; omega

theorem run_time (J L r : ℕ) (m l : Root.ListE) :
    (run J).time (L,r,m,l) ≤ (Engine.P.execute levels (system J)).time
      (Fast.cfg J L r,Chain.data J L,m,l)+setupFee J L := by
  have := data_time J L; have := cfg_time J L r
  unfold run setupFee; scalar_time
  generalize (2:ℕ)^L = M at *
  omega
end P

theorem run_spec {J L : ℕ} {G : Root.Graph} {m : Root.ListE} (h : Good J L)
    (hg : G.m+G.n≤2^L) (hs : Simple G) (hp : Perfect G m) :
    Reduced G (run J (L,G.r,m,G.edges)) ∧
      (P.run J).time (L,G.r,m,G.edges) ≤ cost J L+setupFee J L := by
  obtain ⟨hr,ht⟩ := complete h hg hs hp
  exact ⟨hr,(P.run_time ..).trans (Nat.add_le_add_right ht _)⟩
end
end WM.Fast
