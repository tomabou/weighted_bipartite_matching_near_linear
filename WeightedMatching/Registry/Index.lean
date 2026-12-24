import WeightedMatching.Oracle.Sites

/-! Current arcs are read from the table. The chronologically ordered
list of keys can have stale entries and is rebuilt at each epoch. -/
namespace WM.Registry
open Finset
open Layer (Arc SetE key)
open Atlas (Regular)
open Oracle (Lists Arcs)
noncomputable section

abbrev Book := List ℕ × Trie.T (Arc × Bool)
def empty : Book := ([],.empty)
def add (n : ℕ) (t : Book) (e : Arc) (b : Bool) : Book :=
  (key e::t.1,Trie.put n t.2 (key e,e,b))
def remove (n : ℕ) (t : Book) (e : Arc) : Book :=
  (t.1,Trie.set Trie.first n t.2 (key e) none)
def build (n : ℕ) (l : Arcs) := l.foldr (fun e t => add n t e true) empty
def ordinary (n : ℕ) (t : Book) (e : Arc) :=
  (Trie.get n t.2 (key e)).elim false Prod.snd
def item (n : ℕ) (t : Book) (i : ℕ) := (Trie.get n t.2 i).elim [] fun z => [z.1]
def read (n : ℕ) (t : Book) := (Trie.unique n id t.1).flatMap (item n t)

structure Valid (n : ℕ) (E H : SetE) (t : Book) : Prop where
  fit : Trie.Fits n t.1
  haveKey : ∀ e ∈ E, key e ∈ t.1
  entry : ∀ e ∈ E, Trie.get n t.2 (key e)=some (e,decide (e ∈ H))
  back : ∀ i < 2^n, ∀ a, Trie.get n t.2 i=some a → a.1 ∈ E ∧ key a.1=i

variable {t : Book} {E H : SetE} {e : Arc} {n k i : ℕ} {l : Arcs} {b : Bool}

theorem initial (n : ℕ) : Valid n ∅ ∅ empty := by
  constructor <;> simp [empty,Trie.Fits]
theorem Valid.ordinary (h : Valid n E H t) (he : e ∈ E) :
    Registry.ordinary n t e ↔ e ∈ H := by simp [Registry.ordinary,h.entry e he]
theorem Valid.add (h : Valid n E H t) (he : e ∉ E) (hh : e ∉ H)
    (hr : Regular n k (insert e E)) (b : Bool) :
    Valid n (insert e E) (if b then insert e H else H) (Registry.add n t e b) := by
  have hi := (hr.data _ (mem_insert_self e E)).short
  refine ⟨?_,?_,?_,?_⟩
  · intro i hm; rcases List.mem_cons.mp hm with rfl|hm
    · exact hi
    · exact h.fit _ hm
  · intro f hf; rcases mem_insert.mp hf with rfl|hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.haveKey _ hf)
  · intro f hf
    have hj := (hr.data _ hf).short
    simp only [Registry.add,Trie.put,Trie.get_set _ _ _ hi hj]
    rcases mem_insert.mp hf with rfl|hf
    · cases b <;> simp [hh]
    · have hn : f≠e := fun he' => he (he' ▸ hf)
      have hne : key f≠key e := fun h' => hn (hr.keys _ (mem_insert_of_mem hf) _ (mem_insert_self ..) h')
      rw [if_neg hne,h.entry f hf]; cases b <;> simp [hn]
  · intro i hi' a ha
    simp only [Registry.add,Trie.put,Trie.get_set _ _ _ hi hi'] at ha
    split at ha
    · next he => cases ha; exact ⟨mem_insert_self ..,he.symm⟩
    · obtain ⟨hm,hk⟩ := h.back _ hi' _ ha
      exact ⟨mem_insert_of_mem hm,hk⟩

theorem Valid.remove (h : Valid n E H t) (he : e ∈ E) (hr : Regular n k E) :
    Valid n (E.erase e) (H.erase e) (Registry.remove n t e) := by
  have hi := (hr.data _ he).short
  refine ⟨h.fit,fun _ hm => h.haveKey _ (mem_of_mem_erase hm),?_,?_⟩
  · intro f hf; obtain ⟨hn,hf⟩ := mem_erase.mp hf
    have hj := (hr.data _ hf).short
    have hk : key f≠key e := fun h' => hn (hr.keys _ hf _ he h')
    simp [Registry.remove,Trie.get_set _ _ _ hi hj,hk,h.entry _ hf,hn]
  · intro i hi' a ha
    simp only [Registry.remove,Trie.get_set _ _ _ hi hi'] at ha
    split at ha
    · contradiction
    · next hn =>
      obtain ⟨hm,hk⟩ := h.back _ hi' _ ha
      exact ⟨mem_erase.mpr ⟨fun e' => hn (hk.symm.trans (congrArg key e')),hm⟩,hk⟩

theorem build_valid (h : Regular n k E) (hl : Lists E l) : Valid n E E (build n l) := by
  obtain ⟨hn,rfl⟩ := hl
  induction l with
  | nil => simp only [List.toFinset_nil]; exact initial n
  | cons e l ih =>
    rw [List.nodup_cons] at hn
    rw [List.toFinset_cons] at h ⊢
    have ht := ih hn.2 (h.sub (subset_insert ..))
    have he := mt List.mem_toFinset.mp hn.1
    exact ht.add he he h true

@[simp] theorem length_build (n : ℕ) (l : Arcs) : (build n l).1.length=l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => change (key e::(build n l).1).length=_; simp [ih]
end
end WM.Registry
