import WeightedMatching.Panel.Programs
namespace WM.Route.Panel
open Machine Machine.Code Cut Repair Trie
noncomputable section

def edit (p : Rule) (d : ℕ) := 12000*(bitsOf p+1)*(loadAt p d+1)*(d+1)
def changeFee (p : Rule) (g d : ℕ) := edit p d+2*extra p g d+lostFee p g d+100

namespace P
variable {p : Rule} {V : Verts} {E : Edges} {m : Mass} {v i d g : ℕ}
  {x : Part} {e : Edge} {s : Scene}

theorem init_time (p : Rule) (d : ℕ) : (init d).time p ≤ 22*d+200 := by
  have := Repair.P.new_time d Tally.zero
  unfold init initScene start Tally.P.zero Repair.P.bitsOf; scalar_time; rw [nat_time]; omega

theorem fresh_time (s : Scene) (v : ℕ) :
    fresh.time (s,v) ≤ 1000*width s+231*bits (Repair.graph s)+1400 := by
  have := create_time (Repair.graph s) v
  have := write_time s v 1 1 [0]
  unfold fresh setGraph graph; scalar_time; unfold Repair.graph at *; omega

abbrev Boost := Scene × ℕ × ℕ
def extension : Code ℝ (fun a : Boost => List.replicate a.2.2 0 ++
    slots (Repair.graph a.1) (reserve a.1) a.2.1) :=
  ((arg.snd.snd.pair (atom .zeroI)).seq replicate).append
    (((arg.fst.seq graph).pair (arg.fst.fst.snd.snd.fst.pair arg.snd.fst)).seq Route.P.slots)
theorem extension_time (s : Scene) (v i : ℕ) :
    extension.time (s,v,i) ≤ 56*i+151*bits (Repair.graph s)+140 := by
  have := Route.P.slots_time (Repair.graph s) (reserve s) v
  have := replicate_time (W := ℝ) i (0 : ℕ)
  apply le_trans (append_le _ _ _)
  unfold graph; scalar_time; rw [List.length_replicate]
  unfold Repair.graph reserve at *; omega
theorem boost_time (s : Scene) (v i : ℕ) :
    boost.time (s,v,i) ≤ 56*i+1151*width s+151*bits (Repair.graph s)+1500 := by
  have := Tally.P.val_time (width s) s.2 v
  have := write_time s v i (Tally.val (width s) s.2 v+i)
    (List.replicate i 0++slots (Repair.graph s) (reserve s) v)
  have he := extension_time s v i
  unfold boost Repair.P.width Repair.P.bitsOf Repair.P.law extension graph at *
  simp only [arg,fst,snd] at he; scalar_time; unfold width law bitsOf Repair.graph reserve at *; omega

theorem spawn_time (h : Valid p d V E m x) (v : ℕ) : spawn.time (x,v) ≤ edit p d := by
  have hr := Repair.P.raise_time (width x.1) x.2 v 1
  have hf := fresh_time x.1 v
  rw [h.2.1,h.1.width] at hr
  rw [h.1.width,h.1.index] at hf
  unfold spawn edit
  have ht : Repair.P.width.time x.1 ≤ 20 := by
    unfold Repair.P.width Repair.P.bitsOf Repair.P.law; scalar_time; omega
  scalar_time; rw [h.1.width]; ring_nf at *; omega

theorem grow_time (h : Valid p d V E m x) (v i : ℕ) :
    grow.time (x,v,i) ≤ 3000*(bitsOf p+1)*(d+1)+56*i := by
  have hr := Repair.P.raise_time (width x.1) x.2 v i
  have hf := boost_time x.1 v i
  rw [h.2.1,h.1.width] at hr
  rw [h.1.width,h.1.index] at hf
  have ht : Repair.P.width.time x.1 ≤ 20 := by
    unfold Repair.P.width Repair.P.bitsOf Repair.P.law; scalar_time; omega
  unfold grow; scalar_time; rw [h.1.width]; ring_nf at *; omega

theorem delete_time (hp : Rules p g d) (h : Valid p d V E m x) (he : e ∈ E) :
    delete.time (x,e) ≤ edit p d := by
  have hr := Repair.P.remove_time hp h.2 he
  have hf := remove_time (Repair.graph x.1) e
  rw [h.1.index] at hf
  have ht : Repair.P.width.time x.1 ≤ 20 := by
    unfold Repair.P.width Repair.P.bitsOf Repair.P.law; scalar_time; omega
  unfold delete edit setGraph graph; scalar_time; rw [h.1.width]
  ring_nf at *; omega

theorem connect_time (h : Valid p d V E m x) (e : Edge) :
    connect.time (x,e) ≤ 2000*(bitsOf p+1)*(d+1) := by
  have hr := Repair.P.insert_time (width x.1) x.2 e
  have hf := inject_time (Repair.graph x.1) e
  rw [h.2.1,h.1.width] at hr
  rw [h.1.index] at hf
  have ht : Repair.P.width.time x.1 ≤ 20 := by
    unfold Repair.P.width Repair.P.bitsOf Repair.P.law; scalar_time; omega
  unfold connect setGraph graph; scalar_time; rw [h.1.width]
  ring_nf at *; omega

theorem link_time (hp : Rules p g d) (h : Valid p d V E m x) (hv : e.2.1 ∈ V) (hu : e.2.2 ∈ V) :
    link.time (x,e) ≤ edit p d := by
  have ha := (h.grow hp hv 1).1
  have hb := (ha.grow hp hu 1).1
  have := grow_time h e.2.1 1
  have := grow_time ha e.2.2 1
  have := connect_time hb e
  unfold link edit; scalar_time; ring_nf at *; omega
end P

end
end WM.Route.Panel
