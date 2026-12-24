import WeightedMatching.Tally.Take
namespace WM.Route.Tally
open Trie Cut Repair Finset
def move (n : ℕ) (s : Bag × Bag) (i : ℕ) :=
  (change n s.1 i 0,change n s.2 i (val n s.1 i))
def partition (n : ℕ) (a : Bag) (l : List ℕ) := l.foldl (move n) (a,zero)
def accumulate (n : ℕ) (a : Bag) (l : Source) := l.foldr (fun t b => bump n b t.1 1) a

variable {n i j : ℕ} {V U : Verts} {a b : Bag} {m : Mass} {l : Source} {w : List ℕ}

theorem Rep.ext (h : Rep n a V m) {m' : Mass} (he : ∀ v ∈ V, m' v = m v) :
    Rep n a V m' := by
  refine ⟨h.toValid,h.fit,fun i hi => (h.eq _ hi).trans ?_⟩
  unfold trim; split <;> simp_all only

theorem Rep.larger (h : Rep n a V m) (hu : V ⊆ U) (hf : Fit n U) :
    Rep n a U (trim V m) := by
  refine ⟨h.toValid,hf,fun i hi => (h.eq _ hi).trans ?_⟩
  by_cases hv : i ∈ V
  · simp [trim,hv,hu hv]
  · simp [trim,hv]

theorem Rep.bump (h : Rep n a V m) (hi : i ∈ V) (d : ℕ) :
    Rep n (Tally.bump n a i d) V (fun v => m v + if v = i then d else 0) := by
  refine ⟨(h.toValid.bump (h.fit _ hi) _).1,h.fit,?_⟩
  intro v hv
  rw [val_bump (h.fit _ hi) hv,h.eq _ hv]
  by_cases hx : v = i
  · simp [trim,hx,hi]
  · simp [trim,hx]

theorem Rep.accumulate (h : Rep n a V m) (hl : Within V l) :
    Rep n (Tally.accumulate n a l) V (combined m (freq l)) := by
  induction l with
  | nil => exact h.ext (by intros; simp [combined,freq,segment])
  | cons t l ih =>
    apply ((ih (fun _ ht => hl _ (List.mem_cons_of_mem _ ht))).bump (hl _ List.mem_cons_self) 1).ext
    intro v _
    simp only [combined,freq_cons,add_assoc,eq_comm (a := t.1)]

theorem Rep.accumulate_size (h : Rep n a V m) (hl : Within V l) :
    (Tally.accumulate n a l).1 = a.1 + l.length := by
  rw [(h.accumulate hl).size,volume_add,h.size,freq_total hl]

theorem Rep.move (ha : Rep n a V m) (hb : Rep n b U m) (hi : i ∈ V) :
    Rep n (change n a i 0) (V.erase i) m ∧ Rep n (change n b i (val n a i)) (insert i U) m := by
  have hf := ha.fit _ hi
  constructor
  · refine ⟨ha.toValid.set hf _,fun _ hv => ha.fit _ (mem_erase.mp hv).2,?_⟩
    intro v hv
    by_cases he : v = i
    · subst v; simp [trim]
    · rw [val_ne hf hv he,ha.eq _ hv]; simp [trim,he]
  · refine ⟨hb.toValid.set hf _,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hf
      · exact hb.fit _ hv
    · intro v hv
      by_cases he : v = i
      · subst v; rw [val_change,ha.get hi]; simp [trim]
      · rw [val_ne hf hv he,hb.eq _ hv]; simp [trim,he]

theorem Rep.partition (h : Rep n a V m) (hn : w.Nodup) (hs : w.toFinset ⊆ V) :
    Rep n (Tally.partition n a w).1 (V \ w.toFinset) m ∧
      Rep n (Tally.partition n a w).2 w.toFinset m := by
  induction w using List.reverseRecOn with
  | nil =>
    have hz : Rep n zero ∅ m := ⟨valid_zero _,by simp [Fit],by simp [trim]⟩
    simpa only [Tally.partition,List.toFinset_nil,sdiff_empty,List.foldl_nil] using And.intro h hz
  | append_singleton w i ih =>
    obtain ⟨hw,_,hd⟩ := List.nodup_append.mp hn
    have he : i ∈ V \ w.toFinset := by
      refine mem_sdiff.mpr ⟨hs (by simp),?_⟩
      exact fun hm => hd _ (List.mem_toFinset.mp hm) i List.mem_cons_self rfl
    obtain ⟨ha,hb⟩ := ih hw (fun y hy => hs (by simp only [List.toFinset_append]; exact mem_union_left _ hy))
    have ht := ha.move hb he
    rw [Tally.partition,List.foldl_append,List.foldl_cons,List.foldl_nil,← Tally.partition,
      List.toFinset_append,List.toFinset_cons,List.toFinset_nil,union_comm,insert_union,empty_union]
    rw [show V \ insert i w.toFinset = (V \ w.toFinset).erase i by ext; simp; tauto]
    exact ht

end WM.Route.Tally
