import WeightedMatching.Pricing.PlayCode
namespace WM.Pricing
open Machine Machine.Code Trie
open Route.Game (Env Frame Frames bits width rounds)
noncomputable section

abbrev Solver := Task → T ℝ
abbrev RoundIn := (Env × T ℝ) × Frames
def normalize (n : ℕ) (w : List ℕ) (q : T ℝ) := tabulate n w (price (n+n) q)
def base : Solver := fun a => normalize (bits a.1) a.2.1 (small (bits a.1) a.2.2)
def toTask (x : Env) (q : T ℝ) (f : Frame) : Task :=
  (x,f.1,routeList Prod.fst (bits x) q f.2.2)
def pages (F : Solver) (a : RoundIn) : List Page :=
  a.2.map fun f => (f.1,F (toTask a.1.1 a.1.2 f))
def records (F : Solver) (a : RoundIn) := book (bits a.1.1) (pages F a)
def stage (g d : ℕ) (a : Task) : RoundIn :=
  ((a.1,costs (bits a.1) a.2.2),played a.1 a.2.1 a.2.2 g d)
def merge (F : Solver) (g d : ℕ) : Solver := fun a =>
  align (bits a.1) a.2.1 a.2.2 (records F (stage g d a))
def low (g : ℕ) : ℕ → Solver
  | 0 => base
  | d+1 => merge (low g d) g d
def lowLoss (x : Env) : ℕ → ℕ
  | 0 => 8*scale x
  | d+1 => combined x (lowLoss x d)

namespace P
variable {F : Solver}
def normalize : Code ℝ (fun a : ℕ × List ℕ × T ℝ => Pricing.normalize a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.fst.map (arg.snd.pair
    (((arg.fst.fst.seq bits).pair (arg.fst.snd.snd.pair arg.snd)).seq Trie.P.price)))).seq Trie.P.table
def base : Code ℝ Pricing.base :=
  (arg.fst.fst.fst.pair (arg.snd.fst.pair ((arg.fst.fst.fst.pair arg.snd.snd).seq small))).seq normalize
def toTask : Code ℝ (fun a : (Env × T ℝ) × Frame => Pricing.toTask a.1.1 a.1.2 a.2) :=
  arg.fst.fst.pair (arg.snd.fst.pair
    (((arg.fst.fst.fst.fst.pair arg.fst.snd).pair arg.snd.snd.snd).seq (routeList arg.fst)))
def answer (p : Code ℝ F) : Code ℝ (fun a : RoundIn × Frame =>
    (a.2.1,F (Pricing.toTask a.1.1.1 a.1.1.2 a.2))) :=
  arg.snd.fst.pair (((arg.fst.fst.pair arg.snd).seq toTask).seq p)
def pages (p : Code ℝ F) : Code ℝ (Pricing.pages F) := arg.snd.map (answer p)
def records (p : Code ℝ F) : Code ℝ (Pricing.records F) :=
  (arg.fst.fst.fst.fst.pair (pages p)).seq book
def stage (g d : ℕ) : Code ℝ (Pricing.stage g d) :=
  (arg.fst.pair ((arg.fst.fst.fst.pair arg.snd.snd).seq costs)).pair (played g d)
def merge (p : Code ℝ F) (g d : ℕ) : Code ℝ (Pricing.merge F g d) :=
  ((arg.fst.fst.fst.pair arg.snd).pair ((stage g d).seq (records p))).seq align
def low (g : ℕ) : (d : ℕ) → Code ℝ (Pricing.low g d)
  | 0 => base
  | d+1 => merge (low g d) g d
end P

variable {x : Env} {g d : ℕ} {w : List ℕ} {l : Arcs}
  {fs : Frames} {A C : ℕ} {F : Solver} {p : Code ℝ F}

def Works (p : Code ℝ F) (x : Env) (d A C : ℕ) :=
  ∀ w l, Low x w l → w.length ≤ quota x d →
    Centers w.toFinset l (price (bits x) (F (x,w,l))) A ∧ p.time (x,w,l) ≤ C*w.length

theorem merged (hp : Play x g) (hw : Low x w l) (hs : w.length ≤ quota x (d+1))
    (h : Works p x d A C) :
    Centers w.toFinset l (price (bits x) (merge F g d (x,w,l))) (combined x A) := by
  have hf := (hw.finished hp hs).1
  exact hf.align hw hp (fun f => F (x,f.1,childList x l f))
    (fun f hu => (h _ _ (hf.good _ hu).1 (hf.good _ hu).2).1)

theorem P.normalize_time (n : ℕ) (w : List ℕ) (q : T ℝ) :
    P.normalize.time (n,w,q) ≤ 600*(n+1)*w.length+30 := by
  rw [P.normalize,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (map_le _ _ _ (302*n+100) ?_) _) _)
    (Trie.P.table_time _ _)) _)
  · rw [List.length_map]; scalar_time; ring_nf; omega
  · intro v _; have := Trie.P.price_time (n+n) q v; unfold P.bits; scalar_time; omega

def baseRate (x : Env) := 70000000*(bits x+1)^2+4000*(bits x+1)*(rounds x+2)

theorem base_works (hp : Play x g) : Works P.base x 0 (lowLoss x 0) (baseRate x) := by
  intro w l hw hs
  have hf := hw.fit hp
  have hq : w.toFinset.card ≤ 2 := hw.site.card.le.trans (by simpa [quota] using hs)
  constructor
  · intro y t ht
    obtain ⟨a,ha⟩ := base_price hf hw.expands hp.pos y t ht
    refine ⟨a,le_trans (le_of_eq ?_) ha⟩
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [base,normalize,price_eq hw.site.fit _ (List.mem_toFinset.mp hv)]; rfl
  · have ht := P.small_time hf
    have hu := Nat.mul_le_mul_left (100000*(bits x+1)^2)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left hq 2) 1) 4)
    have := Nat.le_mul_of_pos_right (100000*(bits x+1)^2*(2^2+1)^4) hw.pos
    have := Nat.mul_le_mul_left (4000*(bits x+1)) hw.length
    have := Nat.le_mul_of_pos_right (4000*(bits x+1)) hw.pos
    have := hw.pos
    rw [P.base,time_seq]; apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
      (P.normalize_time _ _ _) _) _)
    unfold baseRate; scalar_time; unfold bits at *; ring_nf at *; omega

end
end WM.Pricing
