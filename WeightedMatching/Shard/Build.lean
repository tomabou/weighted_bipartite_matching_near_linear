import WeightedMatching.Shard.Queue
namespace WM.Route.Shard
open Cut Repair Panel Finset Machine Machine.Code
noncomputable section

abbrev Instance := Rule × List ℕ × List Edge
def baseMass (E : Edges) : Mass := fun v => 1+degree E v
def initialVol (V : Verts) (J : Edges) := V.card+2*J.card
def create (d : ℕ) (a : Rule × List ℕ) := a.2.foldl Panel.spawn (Panel.init d a.1)
def load (x : Piece) (l : List Edge) := l.foldl Panel.link x
def build (d : ℕ) (a : Instance) := load (create d (a.1,a.2.1)) a.2.2

structure Data (p : Rule) (w : List ℕ) (l : List Edge) : Prop where
  points : w.Nodup
  edges : l.Nodup
  fit : Tally.Fit (bitsOf p) w.toFinset
  keys : Journal.Fit (bitsOf p) l.toFinset
  closed : Closed w.toFinset l.toFinset
  size : 2*initialVol w.toFinset l.toFinset < 2^logOf p

namespace P
def create (d : ℕ) : Code ℝ (Shard.create d) :=
  scan arg.snd (arg.fst.seq (Panel.P.init d)) (arg.snd.seq Panel.P.spawn)
def load : Code ℝ (fun a : Piece × List Edge => Shard.load a.1 a.2) :=
  scan arg.snd arg.fst (arg.snd.seq Panel.P.link)
def build (d : ℕ) : Code ℝ (Shard.build d) :=
  (((arg.fst.pair arg.snd.fst).seq (create d)).pair arg.snd.snd).seq load
end P

variable {p : Rule} {V : Verts} {J E : Edges} {g d θ : ℕ} {w : List ℕ}
  {x : Piece} {e : Edge} {l : List Edge}

theorem base_volume (h : Closed V J) : volume (baseMass J) V = initialVol V J :=
  (volume_add unit (degree J) V).trans (by rw [volume_unit,degree_all h]; rfl)

theorem base_empty (v : ℕ) : baseMass ∅ v = 1 := by simp [baseMass,Cut.degree]

theorem base_insert (he : e ∉ E) : baseMass (insert e E) = endpoints (baseMass E) e := by
  funext v
  rw [endpoints,increase,increase,baseMass,baseMass,degree_eq,sum_insert he,degree_eq]
  simp only [eq_comm (a := v) (b := e.2.1),eq_comm (a := v) (b := e.2.2)]; omega

theorem create_spec (hp : Repair.Rules p g d)
    (hn : w.Nodup) (hf : Tally.Fit (bitsOf p) w.toFinset) :
    Panel.Valid p d w.toFinset ∅ (baseMass ∅) (create d (p,w)) ∧
    (P.create d).time (p,w)+balance p g d (create d (p,w)) ≤
      changeFee p g d*w.length+22*d+220 := by
  let I := fun r : List ℕ => fun a : Piece =>
    Panel.Valid p d (w.toFinset \ r.toFinset) ∅ (baseMass ∅) a
  have hb := Panel.valid_init hp (baseMass ∅)
  have hz : I w (Panel.init d p) := by unfold I; rw [sdiff_self]; exact hb.1
  obtain ⟨ho,ht⟩ := scan_rate arg.snd (arg.fst.seq (Panel.P.init d)) (arg.snd.seq Panel.P.spawn)
    (p,w) I (balance p g d) (edit p d + extra p g d+10) hz (by
      intro v r hs a ha
      have hv : v ∈ w.toFinset := List.mem_toFinset.mpr (hs.subset List.mem_cons_self)
      have hn : v ∉ r.toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.mp (hs.sublist.nodup hn)).1
      have hx : v ∉ w.toFinset \ (v::r).toFinset := by simp
      obtain ⟨hh,hc⟩ := Panel.Valid.spawn ha hp (hf _ hv) hx
      have he : insert v (w.toFinset \ (v::r).toFinset) = w.toFinset \ r.toFinset := by
        ext u; by_cases h : u=v <;> simp [h,hv,hn]
      rw [he] at hh
      have := Panel.P.spawn_time ha v
      exact ⟨hh.ext (by intros; simp [addOne,base_empty]),by scalar_time; omega⟩)
  simp only [I,List.toFinset_nil,sdiff_empty] at ho
  refine ⟨ho,ht.trans ?_⟩
  have := Panel.P.init_time p d
  scalar_time; rw [hb.2]; unfold changeFee; ring_nf; omega

theorem load_spec (hp : Repair.Rules p g d)
    (h : Panel.Valid p d V ∅ (baseMass ∅) x) (hl : l.Nodup)
    (hk : Journal.Fit (bitsOf p) l.toFinset) (hc : Closed V l.toFinset) :
    Panel.Valid p d V l.toFinset (baseMass l.toFinset) (load x l) ∧
    P.load.time (x,l)+balance p g d (load x l) ≤
      balance p g d x+changeFee p g d*l.length+10 := by
  let F := fun r : List Edge => l.toFinset \ r.toFinset
  let I := fun r a => Panel.Valid p d V (F r) (baseMass (F r)) a
  have hz : I l x := by simp only [I,F,sdiff_self]; exact h
  obtain ⟨ho,ht⟩ := scan_rate arg.snd arg.fst (arg.snd.seq Panel.P.link) (x,l) I
    (balance p g d) (edit p d+2*extra p g d+10) hz (by
      intro e r hs a ha
      have he : e ∈ l.toFinset := List.mem_toFinset.mpr (hs.subset List.mem_cons_self)
      have hn : e ∉ r.toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.mp (hs.sublist.nodup hl)).1
      have hx : e ∉ F (e::r) := by simp [F]
      have hu : insert e (F (e::r)) = F r := by
        ext u; by_cases h : u=e <;> simp [F,h,he,hn]
      have hf : Journal.Fit (bitsOf p) (insert e (F (e::r))) := by
        rw [hu]
        exact ⟨fun _ he => hk.1 _ (mem_sdiff.mp he).1,fun _ he _ hf =>
          hk.2 _ (mem_sdiff.mp he).1 _ (mem_sdiff.mp hf).1⟩
      obtain ⟨hv,hw⟩ := hc _ he
      obtain ⟨hh,hb⟩ := Panel.Valid.link ha hp hv hw hx hf
      have := Panel.P.link_time hp ha hv hw
      exact ⟨by unfold I; rw [← hu,base_insert hx]; exact hh,by scalar_time; omega⟩)
  simp only [I,F,List.toFinset_nil,sdiff_empty] at ho
  exact ⟨ho,ht.trans (by scalar_time; unfold changeFee; ring_nf; omega)⟩

theorem build_spec (hp : Rules p g d θ) (h : Data p w l) (hw : w ≠ []) :
    Ready p d θ l.toFinset w.toFinset (baseMass l.toFinset) (build d (p,w,l)) ∧
    (P.build d).time (p,w,l)+balance p g d (build d (p,w,l)) ≤
      changeFee p g d*(w.length+l.length)+22*d+250 := by
  obtain ⟨hx,ht⟩ := create_spec hp.toRules h.points h.fit
  obtain ⟨hy,hu⟩ := load_spec hp.toRules hx h.edges h.keys h.closed
  refine ⟨⟨by rw [induced_eq h.closed]; exact hy,?_,?_,?_⟩,?_⟩
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil w hw; exact ⟨v,List.mem_toFinset.mpr hv⟩
  · rw [base_volume h.closed]; exact h.size
  · intro v _; simp [full,external,induced_eq h.closed,baseMass]
  · unfold P.build build; scalar_time; rw [mul_add]; omega

end
end WM.Route.Shard
