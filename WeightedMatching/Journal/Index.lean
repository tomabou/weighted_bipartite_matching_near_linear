import WeightedMatching.Repair.Grow

/-! A persistent index of path occurrences. When parts separate or
a level inherits a witness, its root is copied. First invalidation is
tested by a second trie. Long walks need never be scanned on removal. -/
namespace WM.Route.Journal
open Repair Trie Finset
abbrev Tag := ℕ × Token × Token
abbrev PathId := ℕ × Shipment
abbrev Paths := List PathId
abbrev Log := (ℕ × T Bool) × Bags Tag

def stamp (p : PathId) : Tag := (p.1,startOf p.2,endOf p.2)
def paths (l : Paths) := l.map Prod.snd
def row (n : ℕ) (j : Log) (e : Edge) := bucket n j.2 e.1
def fresh (n : ℕ) (j : Log) (t : Tag) := !(get n j.1.2 t.1).isSome
def active (n : ℕ) (j : Log) (e : Edge) := (row n j e).filter (fresh n j)
def empty : Log := ((0,.empty),.empty)
def prep (n : ℕ) (j : Log) (e : Edge) : Log := (j.1, put n j.2 (e.1,[]))

def Uses (l : Paths) (e : Edge) (t : Tag) := ∃ a ∈ l, uses e a.2 ∧ stamp a = t

structure Valid (n : ℕ) (E : Edges) (c : ℕ) (j : Log) (l : Paths) : Prop where
  keys : (l.map Prod.fst).Nodup
  live : ∀ p ∈ l, p.1 < j.1.1 ∧ fresh n j (stamp p)
  future : ∀ i, j.1.1 ≤ i → i < 2^n → get n j.1.2 i = none
  size : ∀ e ∈ E, (row n j e).length ≤ c
  small : ∀ e ∈ E, ∀ t ∈ row n j e, t.1 < j.1.1
  ref : ∀ e ∈ E, ∀ t, t ∈ active n j e ↔ Uses l e t

def Fit (n : ℕ) (E : Edges) :=
  (∀ e ∈ E, e.1 < 2^n) ∧ ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → e = f

variable {n c a : ℕ} {E F : Edges} {e f : Edge} {j : Log} {l : Paths}
  {t : Tag} {p : PathId}

theorem valid_empty (n : ℕ) (E : Edges) (c : ℕ) : Valid n E c empty [] := by
  refine ⟨by simp,by simp,?_,?_,?_,?_⟩ <;> simp [active,row,bucket,lookup,empty,Uses]

theorem stamp_inj (h : Valid n E c j l) {p q : PathId} (hp : p ∈ l) (hq : q ∈ l)
    (he : (stamp p).1 = (stamp q).1) : p = q :=
  List.inj_on_of_nodup_map h.keys hp hq he

theorem Valid.active_bounded (h : Valid n E c j l) (hn : j.1.1 ≤ 2^n) (he : e ∈ E) :
    Bounded n Prod.fst (active n j e) :=
  fun _ ha => (h.small _ he _ (List.mem_filter.mp ha).1).trans_le hn

theorem Valid.active_keyed (h : Valid n E c j l) (he : e ∈ E) :
    Keyed Prod.fst (active n j e) := by
  intro u hu v hv h'
  obtain ⟨a,ha,_,rfl⟩ := (h.ref _ he _).mp hu
  obtain ⟨b,hb,_,rfl⟩ := (h.ref _ he _).mp hv
  rw [stamp_inj h ha hb h']

theorem Valid.sub (h : Valid n E c j l) (hs : F ⊆ E) : Valid n F c j l :=
  ⟨h.keys,h.live,h.future,fun _ he => h.size _ (hs he),
    fun _ he => h.small _ (hs he),fun _ he => h.ref _ (hs he)⟩

theorem Valid.weaken (h : Valid n E c j l) (ha : c ≤ a) : Valid n E a j l :=
  ⟨h.keys,h.live,h.future,fun _ he => (h.size _ he).trans ha,h.small,h.ref⟩

theorem not_uses (h : Walk E (startOf p.2).1 (steps p.2) (endOf p.2).1) (he : e ∉ E) :
    ¬ uses e p.2 := by
  intro ht
  obtain ⟨d,hd,rfl⟩ := (uses_iff _ _).mp ht
  exact he (h.mem _ hd)

theorem Valid.insert (h : Valid n E c j l) (hf : Fit n (insert e E)) (he : e ∉ E)
    (hp : Routes E (paths l) a) : Valid n (insert e E) c (prep n j e) l := by
  have ht := hf.1 _ (mem_insert_self e E)
  have hs : row n (prep n j e) e = [] := by
    rw [row,prep,bucket_put _ _ ht ht,if_pos rfl]
  have hh : ∀ f ∈ E, row n (prep n j e) f = row n j f := by
    intro f hm
    have hu : f ∈ Insert.insert e E := mem_insert_of_mem hm
    have hn : e.1 ≠ f.1 := fun hc => he ((hf.2 e (mem_insert_self _ _) f hu hc).symm ▸ hm)
    rw [row,prep,bucket_put _ _ ht (hf.1 f hu),if_neg hn]; rfl
  refine ⟨h.keys,h.live,h.future,?_,?_,?_⟩
  · intro f hm
    rcases mem_insert.mp hm with rfl|hm
    · simp [hs]
    · rw [hh _ hm]; exact h.size _ hm
  · intro f hm
    rcases mem_insert.mp hm with rfl|hm
    · simp [hs]
    · rw [hh _ hm]; exact h.small _ hm
  · intro f hm t
    rcases mem_insert.mp hm with rfl|hm
    · rw [active,hs]
      refine ⟨by simp,?_⟩
      rintro ⟨q,hq,hy,_⟩
      exact False.elim (not_uses (p := q) (hp.walk _ (List.mem_map_of_mem hq)) he hy)
    · rw [active,hh _ hm]; exact h.ref _ hm _

end WM.Route.Journal
