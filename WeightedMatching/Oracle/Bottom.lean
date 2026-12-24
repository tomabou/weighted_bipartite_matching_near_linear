import WeightedMatching.Oracle.Sites
import WeightedMatching.Tree.Time
namespace WM.Oracle
open Scale Finset Lift
open Layer (Arc SetE L R)
open Atlas (net)
open Flow (gain)
open Save (Gains)
noncomputable section

abbrev Output := Tree.KernelOut ℝ
def encoding : Tree.Encoding Arc := ⟨Layer.key,Atlas.ends,Atlas.cost,Prod.snd⟩
def charges (n : ℕ) (g : Gains) (vs : List ℕ) : Tree.Charges ℝ :=
  vs.map (fun v => (v,Gain.price n g v))
def bottom (n : ℕ) (g : Gains) (l : Arcs) :=
  Tree.K.solve (l,charges n g (sites n l))
def report (o : Output) : Answer := (o.2.1,o.2.2.2.1,o.2.2.2.2,none)

variable {l : Arcs} {E : SetE} {n k m : ℕ} {vs : List ℕ} {g : Gains} {e : Arc}
theorem charged (hs : Scope n E vs) (hg : Asked E n g) :
    Tree.charge (charges n g vs)=gain n g := by
  funext q
  let z : Vec ℕ := fun v => if v ∈ vs then q v else 0
  have he : gain n g q=gain n g z := by
    obtain ⟨a,ha⟩ := hg
    rw [ha,ha,dot,dot]; refine sum_congr rfl fun e hm => ?_
    obtain ⟨hu,hv⟩ := hs.cover _ hm
    have ht : Atlas.ends.tail e ∈ vs := List.mem_toFinset.mp hu
    have hh : Atlas.ends.head e ∈ vs := List.mem_toFinset.mp hv
    simp [Tree.Ends.B,z,ht,hh]
  have hf : vs.toFinset ⊆ range (2^n) := fun _ hv => mem_range.mpr (hs.fit _ hv)
  rw [he,Tree.charge,charges,List.map_map,← List.sum_toFinset _ hs.unique,gain,dot,← sum_subset hf]
  · refine sum_congr rfl fun v hv => ?_
    simp [z,List.mem_toFinset.mp hv,mul_comm]
  · intro v _ hv; simp [z,mt List.mem_toFinset.mpr hv]

theorem input_eq (l : Arcs) (a : Tree.Charges ℝ) : encoding.input l a=(l,a) := by
  have hh : encoding.arc=id := rfl
  simp [Tree.Encoding.input,hh]

theorem bottom_correct (h : Atlas.Regular n k E) (hl : Lists E l) (hg : Asked E n g)
    (hm : E.card≤m) :
    Reply E n g m (Net.bottom (bottom n g l)) (report (bottom n g l)) := by
  have ht : encoding.UniqueKeys l :=
    fun _ he _ hf => h.keys _ (hl.mem.mp he) _ (hl.mem.mp hf)
  have hp : ∀ e ∈ l, 0<encoding.w e := fun _ he => h.pos _ (hl.mem.mp he)
  have hc := charged (scope h hl) hg
  have hr : Tree.Represented encoding.ends l.toFinset (Tree.charge (charges n g (sites n l))) := by
    rw [hc,hl.exact]; exact hg
  have hh := Tree.solve_guarantee hl.unique ht hp hr
  rw [input_eq,hl.exact,hl.length] at hh
  have ho := Net.bottom_spec hh; have ha := hh.numerator
  rw [hc] at ho ha
  refine ⟨ho.weaken h.pos (Nat.cast_le.mpr hm),?_⟩
  unfold bottom
  exact Prod.ext rfl (Prod.ext ha.symm rfl)
end
end WM.Oracle
