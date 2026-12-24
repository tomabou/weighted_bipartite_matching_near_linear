import WeightedMatching.Repair.Finish
namespace WM.Route.Panel
open Cut Trie Finset

def start (p : Repair.Rule) : Settings :=
  ((Repair.bitsOf p,2*Repair.radius p,Repair.cap p,false),.empty,.empty)
def create (x : Settings) (v : ℕ) : Settings :=
  (x.1,put (bits x) x.2.1 (v,[]),x.2.2)
def remove (x : Settings) (e : Edge) : Settings :=
  (x.1,x.2.1,set first (bits x) x.2.2 e.1 none)
def inject (x : Settings) (e : Edge) : Settings :=
  (x.1,add (bits x) (add (bits x) x.2.1 e.2.1 (e,true)) e.2.2 (e,false),
    put (bits x) x.2.2 (e.1,e))

structure Graph (x : Settings) (V : Verts) (E : Edges) : Prop extends Layout x V E where
  address : ∀ v ∈ V, ∀ d ∈ row x v, d.1.1 < 2^bits x ∧ tail d = v

variable {x : Settings} {V S : Verts} {E : Edges} {e : Edge} {d : Dart} {v u : ℕ}
  {p : Repair.Rule}

theorem Graph.degrees (h : Graph x V E) {m : Mass} (hm : ∀ v ∈ V, (row x v).length ≤ m v) :
    Degrees V E m 1 := by
  intro v hv
  let l := E.filter fun e => e.2.1 = v
  let r := E.filter fun e => e.2.2 = v
  let L := l.image fun e => (e,true)
  let R := r.image fun e => (e,false)
  have h1 : L.card = l.card :=
    card_image_of_injective _ fun _ _ he => congrArg Prod.fst he
  have h2 : R.card = r.card :=
    card_image_of_injective _ fun _ _ he => congrArg Prod.fst he
  have h3 : Disjoint L R := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    obtain ⟨f,_,hh⟩ := mem_image.mp hb
    simp at hh
  have h4 : L ∪ R ⊆ (row x v).toFinset := by
    intro a ha
    apply List.mem_toFinset.mpr
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨he,hs⟩ := mem_filter.mp he
      rw [← hs]; exact (h.present (e,true) he).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨he,hs⟩ := mem_filter.mp he
      rw [← hs]; exact (h.present (e,false) he).1
  rw [one_mul]
  change l.card+r.card ≤ _
  rw [← h1,← h2,← card_union_of_disjoint h3]
  exact (card_le_card h4).trans ((List.toFinset_card_le _).trans (hm v hv))

theorem start_ok (hp : 0 < Repair.cap p) : Graph (start p) ∅ ∅ :=
  ⟨⟨hp,by simp,by simp,by simp,by simp,by simp,by simp⟩,by simp⟩

theorem Graph.create (h : Graph x V E) (hv : v < 2^bits x) (hn : v ∉ V) :
    Graph (Panel.create x v) (insert v V) E ∧
    row (Panel.create x v) v = [] ∧ ∀ u ∈ V, row (Panel.create x v) u = row x u := by
  have h0 : row (Panel.create x v) v = [] := by
    rw [row,Panel.create]
    exact (bucket_put _ _ hv hv).trans (if_pos rfl)
  have hh : ∀ u ∈ V, row (Panel.create x v) u = row x u := by
    intro u hu
    exact (bucket_put _ _ hv (h.vertex _ hu)).trans
      (if_neg (show v ≠ u from fun hc => hn (hc ▸ hu)))
  refine ⟨⟨⟨h.pos,?_,h.edge,h.unique,fun _ he => mem_insert_of_mem (h.src _ he),?_,?_⟩,?_⟩,h0,hh⟩
  · intro u hu; rcases mem_insert.mp hu with rfl|hu
    · exact hv
    · exact h.vertex u hu
  · intro d he; rw [hh _ (h.src d he)]; exact h.present d he
  · intro u hu d hd hl; rcases mem_insert.mp hu with rfl|hu
    · rw [h0] at hd; contradiction
    · rw [hh _ hu] at hd; exact h.incident _ hu d hd hl
  · intro u hu d hd; rcases mem_insert.mp hu with rfl|hu
    · rw [h0] at hd; contradiction
    · rw [hh _ hu] at hd; exact h.address _ hu d hd

theorem remove_live (he : e.1 < 2^bits x) (hd : d.1.1 < 2^bits x) :
    live (remove x e) d ↔ d.1.1 ≠ e.1 ∧ live x d := by
  change (get (bits x) (set first (bits x) x.2.2 e.1 none) d.1.1).elim false (same d.1) = true ↔ _
  rw [get_set _ _ _ he hd]; split <;> simp_all [live]

theorem Graph.remove (h : Graph x V E) (he : e ∈ E) : Graph (Panel.remove x e) V (E.erase e) := by
  have hl : ∀ d : Dart, d.1 ∈ E.erase e → d.1 ∈ E := fun _ hd => (mem_erase.mp hd).2
  refine ⟨⟨h.pos,fun _ => h.vertex _,fun _ ha => h.edge _ (mem_erase.mp ha).2,
    fun _ ha _ hb => h.unique _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2,
    fun _ ha => h.src _ (hl _ ha),?_,?_⟩,h.address⟩
  · intro d hd
    obtain ⟨hh,hs⟩ := h.present d (hl d hd)
    exact ⟨hh,(remove_live (h.edge _ he) (h.edge _ (hl d hd))).mpr
      ⟨fun ht => (mem_erase.mp hd).1 (h.unique _ (hl d hd) _ he ht),hs⟩⟩
  · intro v hv d hd hu
    obtain ⟨hn,ht⟩ := (remove_live (h.edge _ he) (h.address _ hv _ hd).1).mp hu
    obtain ⟨hh,hv⟩ := h.incident _ hv d hd ht
    exact ⟨mem_erase.mpr ⟨fun he => hn (congrArg Prod.fst he),hh⟩,hv⟩

theorem inject_row (he : e.2.1 < 2^bits x) (hf : e.2.2 < 2^bits x) (hv : v < 2^bits x) :
    row (inject x e) v =
      (if e.2.2 = v then [(e,false)] else []) ++
      (if e.2.1 = v then [(e,true)] else []) ++ row x v := by
  change bucket (bits x) (add _ (add _ _ _ _) _ _) _ = _
  simp only [add,bucket_put _ _ he hf,bucket_put _ _ he hv,bucket_put _ _ hf hv]
  by_cases h1 : e.2.1 = v <;> by_cases h2 : e.2.2 = v <;> subst_vars <;>
    simp_all [bucket,row,lookup]

theorem inject_live (he : e.1 < 2^bits x) (hd : d.1.1 < 2^bits x) :
    live (inject x e) d ↔ d.1 = e ∨ d.1.1 ≠ e.1 ∧ live x d := by
  change (get (bits x) (set first (bits x) x.2.2 e.1 (some e)) d.1.1).elim false (same d.1) = true ↔ _
  rw [get_set _ _ _ he hd]
  by_cases hs : d.1.1 = e.1
  · simp [hs,same,Prod.ext_iff]
  · simp [hs,show d.1 ≠ e from fun h => hs (congrArg Prod.fst h),live]

end WM.Route.Panel
