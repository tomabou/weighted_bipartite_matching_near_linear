import WeightedMatching.Panel.Border
namespace WM.Route.Panel
open Machine Machine.Code Cut Repair Trie Finset
noncomputable section

def halve (x : Part) (w : List ℕ) : Part × Part :=
  let b := Tally.partition (width x.1) x.1.2 w
  let a := cutStack (width x.1) x.2 w
  (((x.1.1,b.1),a.1),(x.1.1,b.2),a.2)
def separate (x : Part) (w : List ℕ) : Part × Part :=
  halve (withdraw x (boundary x.1 w)) w

namespace P
def halve : Code ℝ (fun a : Part × List ℕ => Panel.halve a.1 a.2) :=
  let n := arg.fst.fst.seq Repair.P.width
  let b := (n.pair (arg.fst.fst.snd.pair arg.snd)).seq Tally.P.partition
  let c := (n.pair (arg.fst.snd.pair arg.snd)).seq Repair.P.cutStack
  let first := arg.fst.fst.fst.fst
  (b.pair c).extend (((first.pair arg.snd.fst.fst).pair arg.snd.snd.fst).pair
    ((first.pair arg.snd.fst.snd).pair arg.snd.snd.snd))
def separate : Code ℝ (fun a : Part × List ℕ => Panel.separate a.1 a.2) :=
  (((arg.fst.pair ((arg.fst.fst.pair arg.snd).seq boundary)).seq withdraw).pair arg.snd).seq halve
end P

variable {p : Rule} {V U : Verts} {E F : Edges} {m : Mass} {g d : ℕ} {e : Edge}
  {x : Part} {s : Scene} {w : List ℕ} {l : List Edge}

theorem withdraw_spec (hp : Rules p g d) (h : Valid p d V E m x) (hn : l.Nodup)
    (hs : l.toFinset ⊆ E) :
    Valid p d V (E \ l.toFinset) m (withdraw x l) ∧
    P.withdraw.time (x,l)+balance p g d (withdraw x l) ≤
      balance p g d x + changeFee p g d*l.length+10 := by
  let F := E \ l.toFinset
  let I := fun (r : List Edge) (t : Part) => r.Nodup ∧ Disjoint F r.toFinset ∧
    Valid p d V (F ∪ r.toFinset) m t
  have hz : I l x := by
    refine ⟨hn,sdiff_disjoint,?_⟩
    rw [show F ∪ l.toFinset = E from sdiff_union_of_subset hs]; exact h
  have he : ∀ a r, List.IsSuffix (a::r) l → ∀ t, I (a::r) t →
      I r (delete t a) ∧
      (arg.snd.seq P.delete).time ((x,l),t,a) + balance p g d (delete t a) ≤
        balance p g d t+(edit p d+lostFee p g d+10) := by
    intro a r _ t ht
    obtain ⟨hn,hd,hv⟩ := ht
    rw [List.nodup_cons] at hn
    rw [List.toFinset_cons] at hd hv
    have ha : a ∈ F ∪ insert a r.toFinset := mem_union_right _ (mem_insert_self _ _)
    obtain ⟨hu,hb⟩ := hv.delete hp ha
    have hi := P.delete_time hp hv ha
    have h1 : a ∉ F := fun h' => disjoint_left.mp hd h' (mem_insert_self _ _)
    have h2 : a ∉ r.toFinset := by simpa using hn.1
    rw [union_insert,erase_insert (by simp [h1,h2])] at hu
    exact ⟨⟨hn.2,disjoint_of_subset_right (subset_insert _ _) hd,hu⟩,by scalar_time; omega⟩
  obtain ⟨hv,ht⟩ := scan_rate arg.snd arg.fst (arg.snd.seq P.delete) (x,l)
    I (balance p g d) (edit p d+lostFee p g d+10) hz he
  refine ⟨?_,?_⟩
  · have := hv.2.2; rw [List.toFinset_nil,union_empty] at this; exact this
  · apply ht.trans
    dsimp only; scalar_time; unfold changeFee; ring_nf; omega

theorem Core.restrict (h : Core p V E m s) (hs : U ⊆ V) (hi : Intact E U)
    {a : Tally.Bag} (hr : Tally.Rep (bitsOf p) a U m) :
    Core p U (induced E U) m (s.1,a) :=
  ⟨h.law,hr,h.graph.restrict hs hi,h.setup,fun _ hv => h.positive _ (hs hv),
    fun _ hv => h.rows _ (hs hv),fun _ hv => h.measure _ (hs hv),fun _ hv => h.slots _ (hs hv)⟩

theorem halve_spec (h : Valid p d V E m x) (hn : w.Nodup) (hs : w.toFinset ⊆ V)
    (hl : Intact E (V \ w.toFinset)) (hr : Intact E w.toFinset) (g : ℕ) :
    let y := halve x w
    Valid p d (V \ w.toFinset) (induced E (V \ w.toFinset)) m y.1 ∧
    Valid p d w.toFinset (induced E w.toFinset) m y.2 ∧
    balance p g d y.1+balance p g d y.2 = balance p g d x ∧
    P.halve.time (x,w) ≤ 3500*(bitsOf p+1)*(d+1)*(w.length+1) := by
  obtain ⟨ha,hb⟩ := h.1.table.partition hn hs
  obtain ⟨h1,h2,h3⟩ := h.2.divide hn hs hl hr
  dsimp only [halve]
  rw [h.1.width]
  refine ⟨⟨h.1.restrict sdiff_subset hl ha,h1⟩,⟨h.1.restrict hs hr hb,h2⟩,?_,?_⟩
  · unfold balance pay; dsimp only; rw [← mul_add,h3]
  · have hm := Tally.P.partition_time (bitsOf p) x.1.2 w
    have ht := Repair.P.cut_time (bitsOf p) x.2 w
    rw [h.2.1] at ht
    have hi : Repair.P.width.time x.1 ≤ 20 := by
      unfold Repair.P.width Repair.P.bitsOf Repair.P.law; scalar_time; omega
    unfold P.halve; scalar_time; rw [h.1.width]; ring_nf at *; omega

def splitWork (p : Rule) (g d : ℕ) := 2*changeFee p g d

theorem separate_spec (hp : Rules p g d) (h : Valid p d V E m x)
    (hf : Scan.Found V E m (ratio p) w) :
    let y := separate x w
    Valid p d (V \ w.toFinset) (induced E (V \ w.toFinset)) m y.1 ∧
    Valid p d w.toFinset (induced E w.toFinset) m y.2 ∧
    P.separate.time (x,w)+balance p g d y.1+balance p g d y.2 ≤
      balance p g d x + splitWork p g d*(volume m w.toFinset+1) := by
  obtain ⟨hn,he⟩ := h.1.boundary hf.sub
  have hw : (boundary x.1 w).toFinset ⊆ E := he ▸ filter_subset _ _
  obtain ⟨ho,ht⟩ := withdraw_spec hp h hn hw
  rw [he,← interior] at ho
  obtain ⟨hr,hl⟩ := intact h.1.graph.ends w.toFinset
  obtain ⟨ha,hb,hc,hu⟩ := halve_spec ho hf.nodup hf.sub hl hr g
  rw [(internal E V w.toFinset).2] at ha
  rw [(internal E V w.toFinset).1] at hb
  refine ⟨ha,hb,?_⟩
  have hv := (h.1.local_size hf.nodup hf.sub).1
  have he' : (boundary x.1 w).length ≤ volume m w.toFinset := by
    rw [← List.toFinset_card_of_nodup hn,he]
    exact (Nat.le_mul_of_pos_left _ hp.ratio).trans hf.sparse
  have := Nat.mul_le_mul_left (changeFee p g d) he'
  have := Nat.mul_le_mul_left (3500*(bitsOf p+1)*(d+1)) (Nat.add_le_add_right hv 1)
  have := P.boundary_time h.1 hf.nodup hf.sub
  dsimp only [separate]; rw [add_assoc,hc]
  unfold P.separate; scalar_time
  unfold splitWork changeFee edit at *; ring_nf at *; omega

end
end WM.Route.Panel
