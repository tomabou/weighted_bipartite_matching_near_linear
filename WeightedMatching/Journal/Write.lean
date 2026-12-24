import WeightedMatching.Journal.Index
namespace WM.Route.Journal
open Repair Trie

def attach (n : ℕ) (b : Bags Tag) (t : Tag) (p : Path) :=
  p.foldr (fun d q => Trie.add n q d.1.1 t) b
def assign (j : Log) (s : Shipment) : PathId := (j.1.1,s)
def push (n : ℕ) (j : Log) (s : Shipment) : Log :=
  ((j.1.1+1,j.1.2),attach n j.2 (stamp (assign j s)) (steps s))
def store (n : ℕ) (j : Log) (y : Walks) := y.foldl (push n) j

variable {n c a : ℕ} {E : Edges} {e : Edge} {j : Log} {l : Paths}
  {t : Tag} {p : PathId} {s : Shipment} {y : Walks}

theorem attached (h : Fit n E) (he : e ∈ E) (b : Bags Tag) (t : Tag)
    (p : Path) (hp : ∀ d ∈ p, d.1 ∈ E) :
    bucket n (attach n b t p) e.1 =
      List.replicate (crossing p e) t ++ bucket n b e.1 := by
  induction p with
  | nil => simp [attach,crossing]
  | cons d p ih =>
    have hd := hp d List.mem_cons_self
    specialize ih (fun d hd => hp d (List.mem_cons_of_mem _ hd))
    change bucket n (Trie.add n (attach n b t p) d.1.1 t) e.1 = _
    rw [Trie.add,bucket_put _ _ (h.1 _ hd) (h.1 _ he),ih]
    by_cases hh : d.1 = e
    · simp [hh,ih,crossing,List.replicate_succ]
    · have hn : d.1.1 ≠ e.1 := fun hx => hh (h.2 _ hd _ he hx)
      simp [hn,hh,crossing]

theorem positive_cross (s : Shipment) (e : Edge) :
    crossing (steps s) e ≠ 0 ↔ uses e s := by
  rw [crossing,uses_iff,← Nat.pos_iff_ne_zero,List.length_pos_iff_exists_mem]
  simp only [List.mem_filter,decide_eq_true_eq]

theorem pushed (h : Fit n E) (he : e ∈ E)
    (hw : Walk E (startOf s).1 (steps s) (endOf s).1) :
    row n (push n j s) e =
      List.replicate (crossing (steps s) e) (stamp (assign j s)) ++ row n j e :=
  attached h he _ _ _ hw.mem

theorem Valid.push (h : Valid n E c j l) (hf : Fit n E) (hn : j.1.1 < 2^n)
    (hw : Walk E (startOf s).1 (steps s) (endOf s).1)
    (hs : ∀ e ∈ E, (row n (Journal.push n j s) e).length ≤ a) :
    Valid n E a (Journal.push n j s) (assign j s :: l) := by
  have ht : fresh n j (stamp (assign j s)) := by
    change (!(get n j.1.2 j.1.1).isSome) = true
    rw [h.future _ le_rfl hn]; rfl
  refine ⟨?_,?_,fun i hi hb => h.future i (Nat.le_of_succ_le hi) hb,hs,?_,?_⟩
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,h.keys⟩
    intro hm
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    exact (h.live _ hq).1.ne he
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨Nat.lt_succ_self _,ht⟩
    · exact ⟨Nat.lt_succ_of_lt (h.live _ hq).1,(h.live _ hq).2⟩
  · intro e he t hm
    rw [pushed hf he hw] at hm
    rcases List.mem_append.mp hm with ha|ha
    · rw [(List.mem_replicate.mp ha).2]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.small _ he _ ha)
  · intro e he t
    rw [active,pushed hf he hw,List.filter_append,List.mem_append]
    change _ ∨ t ∈ active n j e ↔ _
    rw [h.ref e he,List.mem_filter,List.mem_replicate,positive_cross]
    constructor
    · rintro (⟨⟨hu,hh⟩,_⟩|⟨p,hp,hu,hh⟩)
      · exact ⟨_,List.mem_cons_self,hu,hh.symm⟩
      · exact ⟨_,List.mem_cons_of_mem _ hp,hu,hh⟩
    · rintro ⟨q,hq,hu,hh⟩
      rcases List.mem_cons.mp hq with rfl|hq
      · exact .inl ⟨⟨hu,hh.symm⟩,hh ▸ ht⟩
      · exact .inr ⟨_,hq,hu,hh⟩

@[simp] theorem store_count (n : ℕ) (j : Log) (y : Walks) :
    (store n j y).1.1 = j.1.1+y.length := by
  induction y generalizing j with
  | nil => rfl
  | cons s y ih =>
    rw [store,List.foldl_cons,← store,ih,List.length_cons]
    simp only [push]; omega

theorem Valid.store (h : Valid n E c j l) (hf : Fit n E)
    (hn : j.1.1+y.length ≤ 2^n) (hy : Routes E y a) :
    ∃ l', Valid n E (c+a) (Journal.store n j y) l' ∧ paths l' = y.reverse++paths l := by
  suffices ∀ y : Walks, ∀ j l, Valid n E (c+a) j l → j.1.1+y.length ≤ 2^n →
    (∀ s ∈ y, Walk E (startOf s).1 (steps s) (endOf s).1) →
    (∀ e ∈ E, (row n j e).length + crossing (joined y) e ≤ c+a) →
    ∃ l', Valid n E (c+a) (Journal.store n j y) l' ∧ paths l' = y.reverse++paths l by
    exact this y j l (h.weaken (Nat.le_add_right _ _)) hn hy.walk (fun e he =>
      Nat.add_le_add (h.size e he) (hy.load e))
  clear h hn hy
  intro y
  induction y with
  | nil => exact fun j l h _ _ _ => ⟨l,h,rfl⟩
  | cons s y ih =>
    intro j l h hn hw hh
    rw [List.length_cons] at hn
    have ht : ∀ e ∈ E, (row n (Journal.push n j s) e).length + crossing (joined y) e ≤ c+a := by
      intro e he
      specialize hh e he
      rw [joined,List.flatMap_cons,crossing_append,← joined] at hh
      rw [pushed hf he (hw _ List.mem_cons_self),List.length_append,List.length_replicate]
      omega
    have hp := h.push hf (by omega) (hw _ List.mem_cons_self) (a := c+a)
      (fun e he => (Nat.le_add_right _ _).trans (ht e he))
    obtain ⟨l',hl',he⟩ := ih _ _ hp (by dsimp only [Journal.push]; omega)
      (fun _ hm => hw _ (List.mem_cons_of_mem _ hm)) ht
    refine ⟨l',hl',?_⟩
    rw [he,List.reverse_cons,List.append_assoc]; rfl

end WM.Route.Journal
