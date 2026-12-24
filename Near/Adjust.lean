import Near.Leaf
import WeightedMatching.EntryTime
import WeightedMatching.Answers

/-! Reduction of the minimum-cost perfect objective to a free-size
maximum. The bonus is computed by a scan, once per input. -/
namespace WM.Near
open Machine Machine.Code
noncomputable section

def flipCost (b : ℝ) (e : EdgeR) : EdgeR := (number e,src e,dst e,b-wt e)
def invert (b : ℝ) (l : EList) := l.map (flipCost b)
def negated (b : ℝ) (i : Input ℝ) : Input ℝ := (i.1,invert b i.2)
def check (d : ℕ × ℕ) (m : EList) :=
  if decide (m.length=d.1) && decide (m.length=d.2) then some m else none

def shifted (G : Instance ℝ) : Instance ℝ where
  l := G.l
  r := G.r
  edges := invert (Algo.bonus G.edges) G.edges
  numbered := by rw [invert,List.map_map]; exact G.numbered
  bounds e he := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact G.bounds a ha

variable {G : Instance ℝ} {l m : EList} {b : ℝ}

@[simp] theorem invert_twice (b : ℝ) (l : EList) : invert b (invert b l) = l := by
  rw [invert,invert,List.map_map,show flipCost b ∘ flipCost b = id by
    funext x
    simp [Function.comp,flipCost,number,src,dst,wt],List.map_id]

theorem invert_matching (b : ℝ) (h : Matching l m) :
    Matching (invert b l) (invert b m) := by
  refine ⟨List.map_subset _ h.sub,?_,?_⟩
  · rw [invert,List.map_map]; exact h.left
  · rw [invert,List.map_map]; exact h.right

theorem weight_invert (b : ℝ) (m : EList) :
    total wt (invert b m) = total (Algo.adjusted b) m := by
  rw [total,invert,List.map_map]; rfl

theorem shifted_size (G : Instance ℝ) : (shifted G).m = G.m := List.length_map _

theorem adjusted_best (h : Best (invert b l) wt m) :
    Best l (Algo.adjusted b) (invert b m) := by
  have hm := invert_matching b h.1
  rw [invert_twice] at hm
  refine ⟨hm,fun r hr => ?_⟩
  have hx := h.2 _ (invert_matching b hr)
  rw [← weight_invert,← weight_invert,invert_twice]
  exact hx

theorem checked (h : Best G.edges (Algo.adjusted (Algo.bonus G.edges)) m) :
    PerfectAnswer G (check (G.l,G.r) m) := by
  unfold check
  split
  · next hp =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,← h.1.perfect_iff] at hp
    exact ⟨⟨by simp,fun hn => (hn ⟨_,hp⟩).elim⟩,fun _ he =>
      Option.some.inj he ▸ Algo.bonus_cheapest h hp⟩
  · next hn =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,← h.1.perfect_iff] at hn
    exact ⟨⟨fun _ ⟨_,hp⟩ => hn (Algo.bonus_perfect zero_lt_one h hp),fun _ => rfl⟩,by simp⟩

theorem correct_shift (h : Best (shifted G).edges wt m) :
    PerfectAnswer G (check (G.l,G.r) (invert (Algo.bonus G.edges) m)) :=
  checked (adjusted_best h)

namespace P
def flipCost : Code ℝ (fun x : ℝ × EdgeR => Near.flipCost x.1 x.2) :=
  arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.fst.pair
    (arg.fst.binary arg.snd.snd.snd.snd .minus)))
def invert : Code ℝ (fun x : ℝ × EList => Near.invert x.1 x.2) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq flipCost)
def negated : Code ℝ (fun x : Input ℝ × ℝ => Near.negated x.2 x.1) :=
  arg.fst.fst.pair ((arg.snd.pair arg.fst.snd).seq invert)
def check : Code ℝ (fun x : (ℕ × ℕ) × EList => Near.check x.1 x.2) :=
  arg.snd.len.extend
    (branch ((arg.snd.binary arg.fst.fst.fst .eqI).binary
      (arg.snd.binary arg.fst.fst.snd .eqI) .andB) (arg.fst.snd.unary .some) (atom .none))

theorem invert_time (b : ℝ) (l : EList) : invert.time (b,l) ≤ 130*l.length+9 := by
  unfold invert
  apply le_trans (map_le _ _ _ 80 ?_)
  · scalar_time; omega
  · intros; unfold flipCost; scalar_time; omega

theorem negated_time (i : Input ℝ) (b : ℝ) : negated.time (i,b) ≤ 130*i.2.length+32 := by
  have := invert_time b i.2
  unfold negated; scalar_time; omega

theorem check_time (d : ℕ × ℕ) (m : EList) : check.time (d,m) ≤ 15*m.length+74 := by
  have := len_le (W:=ℝ) (Γ:=(ℕ × ℕ) × EList) arg.snd (d,m)
  unfold check; scalar_time
  simp only [arg,snd,time_seq,time_atom,Op.steps] at this; split <;> omega

end P
end
end WM.Near
