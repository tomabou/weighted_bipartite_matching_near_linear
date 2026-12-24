import WeightedMatching.Cable.Bounds

/-! A row has four slots per height. A pair is cancelled before any
signal is sent, including in the unsigned accounting. -/
namespace WM.Cable
open Atlas (Chart high low)
open Layer (Arc L R)
open Scale (Vec)
open Finset Batch
noncomputable section

def diff (a b j : ℕ) : ℝ := (if a=j then 1 else 0)-(if b=j then 1 else 0)
def main (C : Chart) (e : Arc) := C.atNode (fun i => diff (C.here i (L e)) (C.here i (R e)))
def old (C : Chart) (e : Arc) :=
  C.atNode (fun i => diff (Track.location (C.p i) (L e)) (Track.location (C.p i) (R e)))

variable {C : Chart} {a b i j u : ℕ} {e : Arc} {z : Data}
theorem pair_sum (hz : z 0=0) {f : ℕ → ℕ} (hf : Function.Injective f)
    {s : Finset ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    pull z (pair (f a) (f b))=∑ j ∈ s, Tick.mul (diff a b j) (z (f j)) := by
  rw [pull_pair hz]; by_cases he : a=b
  · subst b; simp [diff]
  have hu (j : ℕ) : Tick.mul (diff a b j) (z (f j)) =
      (if a=j then z (f j) else 0)+(if b=j then Tick.mul (-1) (z (f j)) else 0) := by
    by_cases hx : a=j
    · subst j; simp [diff,Ne.symm he]
    · by_cases hy : b=j
      · subst j; simp [diff,he]
      · simp [diff,hx,hy]
  simp only [hu,sum_add_distrib,sum_ite_eq,if_pos ha,if_pos hb,if_neg (hf.ne he)]

theorem key_inj (C : Chart) (i : ℕ) : Function.Injective (C.key i) :=
  fun _ _ he => Nat.add_left_cancel he
theorem pull_block (h : C.Sound) (he : e ∈ C.a.H) (hi : i<C.h) (hz : z 0=0) :
    pull z (block C e i)=∑ j ∈ range (2^C.n),
      (Tick.mul (main C e (C.key i j)) (z (cur (C.key i j)))+
       Tick.mul (old C e (C.key i j)) (z (held (C.key i j)))) := by
  obtain ⟨hl,hr⟩ := C.B.ends _ (h.sub he)
  have hc : Function.Injective (fun j => cur (C.key i j)) :=
    fun _ _ he => key_inj C i (cur_eq.mp he)
  have hp : Function.Injective (fun j => held (C.key i j)) :=
    fun _ _ he => key_inj C i (held_eq.mp he)
  rw [block,group,pull_append,now,now,past,past,
    pair_sum hz hc (mem_range.mpr (h.fit hi hl)) (mem_range.mpr (h.fit hi hr)),
    pair_sum hz hp (mem_range.mpr (loc_fit h hi hl)) (mem_range.mpr (loc_fit h hi hr)),
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [main,old,Chart.at_key (mem_range.mp hj),Chart.at_key (mem_range.mp hj)]

theorem pull_line (h : C.Sound) (he : e ∈ C.a.H) (b : Vec ℕ) (hz : z 0=0) :
    pull z (line C b e)=Tick.mul (Atlas.cost e-(b (L e)-b (R e))) (z fixed) +
      ((∑ u ∈ C.nodes, Tick.mul (main C e u) (z (cur u)))+
       ∑ u ∈ C.nodes, Tick.mul (old C e u) (z (held u))) := by
  rw [line,pull_cons,input_pin hz,pull_flat,← sum_add_distrib,Chart.nodes,Atlas.grid_sum]
  exact congrArg (_+·) (sum_congr rfl fun _ hi => pull_block h he (mem_range.mp hi) hz)

theorem main_eq (h : C.Sound) (he : e ∈ C.a.H) (_hu : u ∈ C.nodes)
    (F : Layer.SetE) (b : Vec ℕ) (r : ℝ) :
    main C e u=Atlas.ends.B ((C.diagram F b r).cur u) e := by
  obtain ⟨hl,hr⟩ := C.B.ends _ (h.sub he)
  simp only [main,diff,Chart.atNode,Tree.Ends.B,Chart.diagram,Atlas.ends,Scale.indicator,
    Chart.live_mem h hl,Chart.live_mem h hr]

theorem old_eq (h : C.Sound) (he : e ∈ C.a.H) (hu : u ∈ C.nodes) (ha : C.lit u)
    (F : Layer.SetE) (b : Vec ℕ) (r : ℝ) :
    old C e u=Atlas.ends.B ((C.diagram F b r).saved u) e := by
  obtain ⟨hl,hr⟩ := C.B.ends _ (h.sub he)
  have hi := Atlas.in_grid.mp hu
  have hx : C.active (high C.n u) (low C.n u) := ha
  rw [Tree.Ends.B]
  change _=Scale.indicator (C.saved (high C.n u) (low C.n u)) (L e)-
    Scale.indicator (C.saved (high C.n u) (low C.n u)) (R e)
  rw [h.saved_eq hl,h.saved_eq hr]
  simp only [Scale.indicator,loc_mem h hi hl,loc_mem h hi hr,hx,true_and,old,Chart.atNode,diff]
end
end WM.Cable
