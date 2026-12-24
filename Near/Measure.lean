import Near.Cost
import Near.Leaf
import WeightedMatching.Direct.Parameters
import WeightedMatching.Driver.Rate

namespace WM.Near
open Machine Machine.Code
noncomputable section

abbrev Solver := Input ℝ → EList

def Reduces {f : Solver} (a : Code ℝ f) (p C : ℕ) :=
  ∀ G : Instance ℝ, Simple G → (∃ m, Perfect G m) →
    Reduced G (f G.input) ∧ Cost p C G.m (a.time G.input)
def Minimizes {f : Solver} (a : Code ℝ f) (p C : ℕ) :=
  ∀ G : Instance ℝ, Simple G → (∃ m, Perfect G m) →
    Cheapest G (f G.input) ∧ Cost p C G.m (a.time G.input)

def level (i : Input ℝ) := (Direct.params ℝ (i.2.length + (i.1.1 + i.1.2))).1
namespace P
def level : Code ℝ Near.level :=
  ((arg.snd.len.binary (arg.fst.fst.binary arg.fst.snd .plusI) .plusI).seq Direct.P.params).fst

theorem level_time (i : Input ℝ) :
    level.time i ≤ 290*(i.2.length+(i.1.1+i.1.2))+310 := by
  have := Direct.P.params_time (W:=ℝ) (i.2.length+(i.1.1+i.1.2))
  have hl := len_le (arg.snd (Γ:=Input ℝ) (W:=ℝ)) i
  unfold level; scalar_time
  simp only [arg,snd,time_seq,time_atom,Op.steps] at hl; omega
end P

theorem parameters {G : Instance ℝ} (hp : ∃ E, Perfect G E) :
    let L := level G.input
    G.m+G.n≤2^L ∧ 2^L≤196608*(G.m+1) := by
  obtain ⟨_,hm⟩ := hp
  obtain ⟨hs,hg⟩ := Direct.params_spec ℝ (G.m+G.n)
  change G.m+G.n ≤ 2^(Direct.params ℝ (G.m+G.n)).1 ∧
    2^(Direct.params ℝ (G.m+G.n)).1 ≤ 196608*(G.m+1)
  rw [← hs.size]
  have := Driver.vertex_count hm
  have := hs.cap
  exact ⟨hg,by omega⟩

end
end WM.Near
