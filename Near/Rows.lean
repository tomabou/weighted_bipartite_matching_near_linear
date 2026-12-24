import Near.Leaf
import WeightedMatching.Trie.Winner

/-! The first radix tree stores the degree and sum of remaining column
indices in each row. The second stores exactly the degree-one rows.
A root summary gives one such row without another scan. -/
namespace WM.Near.Peel
open Machine
noncomputable section
abbrev Rows := Trie.T Ends × Trie.T Ends
def blank : Rows := (.empty,.empty)
def flag (u : ℕ) (a : Ends) : Option Ends :=
  if decide (a.1=1) then some (u,a.2) else none
def read (n : ℕ) (r : Rows) (u : ℕ) := Trie.lookup n r.1 u (0,0)
def write (n : ℕ) (r : Rows) (u : ℕ) (a : Ends) : Rows :=
  (Trie.put n r.1 (u,a),Trie.set Trie.first n r.2 u (flag u a))
def change (add : Bool) (a : Ends) (v : ℕ) : Ends :=
  if add then (a.1+1,a.2+v) else (a.1-1,a.2-v)
def edit (add : Bool) (n : ℕ) (r : Rows) (e : EdgeR) :=
  write n r (src e) (change add (read n r (src e)) (dst e))
def load (n : ℕ) (l : EList) := l.foldr (fun e r => edit true n r e) blank
def clearCol (n : ℕ) (r : Rows) (l : EList) := l.foldl (edit false n) r
def count (u : ℕ) (l : EList) : Ends :=
  ((row u l).length,((row u l).map dst).sum)

structure Rep (n : ℕ) (r : Rows) (l : EList) : Prop where
  built : Trie.Built Trie.first n r.2
  data : ∀ u < 2^n, read n r u = count u l
  marks : ∀ u < 2^n, Trie.get n r.2 u = flag u (count u l)

variable {n u v : ℕ} {r : Rows} {l m a : EList} {e : EdgeR}

theorem count_perm (h : l.Perm m) (u : ℕ) : count u l = count u m := by
  have h₁ : (row u l).Perm (row u m) := h.filter _
  exact Prod.ext h₁.length_eq (h₁.map dst).sum_eq

theorem count_ne (h : u ≠ src e) : count u (e::l) = count u l := by
  simp only [count,row,Trie.segment,List.filter_cons,decide_eq_true_eq,if_neg (Ne.symm h)]

theorem count_add (e : EdgeR) (l : EList) :
    change true (count (src e) l) (dst e) = count (src e) (e::l) := by
  simp [count,row,Trie.segment,change,add_comm]

theorem count_remove (e : EdgeR) (l : EList) :
    change false (count (src e) (e::l)) (dst e) = count (src e) l := by
  rw [← count_add]; simp [change]

theorem Rep.writeAt (h : Rep n r l) (hu : u < 2^n)
    (ho : ∀ v, v ≠ u → count v l = count v m) :
    Rep n (write n r u (count u m)) m := by
  refine ⟨h.built.set _ _,?_,?_⟩
  · intro v hv
    by_cases he : v=u
    · subst v; simp [read,write,Trie.lookup,Trie.put]
    · simp only [read,write,Trie.lookup,Trie.put,Trie.get_set_ne _ _ _ hu hv he]
      exact (h.data v hv).trans (ho v he)
  · intro v hv
    simp only [write,Trie.get_set _ _ _ hu hv]
    split
    · subst v; rfl
    · next hne => rw [h.marks v hv,ho v hne]

theorem Rep.add (h : Rep n r l) (he : src e < 2^n) :
    Rep n (edit true n r e) (e::l) := by
  rw [edit,h.data _ he,count_add]
  exact h.writeAt he (fun _ hn => (count_ne hn).symm)

theorem Rep.remove (h : Rep n r (e::l)) (he : src e < 2^n) :
    Rep n (edit false n r e) l := by
  rw [edit,h.data _ he,count_remove]
  exact h.writeAt he (fun _ hn => count_ne hn)

theorem Rep.perm (h : Rep n r l) (hp : l.Perm m) : Rep n r m :=
  ⟨h.built,fun u hu => (h.data u hu).trans (count_perm hp u),
    fun u hu => (h.marks u hu).trans (congrArg (flag u) (count_perm hp u))⟩

theorem loaded (h : Trie.Bounded n src l) : Rep n (load n l) l := by
  induction l with
  | nil =>
    refine ⟨Trie.built_empty (f:=Trie.first) rfl n,?_,?_⟩
    · intro u _; simp [load,read,blank,Trie.lookup,count,row,Trie.segment]
    · intro u _; simp [load,blank,flag,count,row,Trie.segment]
  | cons e l ih =>
    exact (ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))).add (h e List.mem_cons_self)

theorem cleared (h : Rep n r (a++l)) (ha : Trie.Bounded n src a) :
    Rep n (clearCol n r a) l := by
  induction a generalizing r with
  | nil => exact h
  | cons e a ih =>
    rw [List.cons_append] at h
    exact ih (h.remove (ha e List.mem_cons_self))
      (fun _ ha' => ha _ (List.mem_cons_of_mem _ ha'))

theorem no_mark {t : Trie.T Ends} (h : Trie.Built Trie.first n t)
    (hh : Trie.summary t = none) (u : ℕ) : Trie.get n t u = none := by
  induction n generalizing t u with
  | zero => exact hh
  | succ n ih =>
    rw [Trie.Built] at h
    rw [h.1,Trie.first] at hh
    cases he : Trie.summary (Trie.left t) with
    | none =>
      rw [he] at hh
      rw [Trie.get]; split
      · exact ih h.2.1 he _
      · exact ih h.2.2 hh _
    | some a => simp [he] at hh

theorem Rep.finished (h : Rep n r l) (hs : Trie.Bounded n src l)
    (ha : Alone l m) (he : Trie.summary r.2 = none) : m = [] := by
  by_contra hn
  obtain ⟨e,hm,hf⟩ := ha.leaf hn
  have ht := h.marks _ (hs e (ha.sub hm))
  rw [no_mark h.built he] at ht
  simp [flag,count,ha.row_eq hm hf] at ht

theorem Rep.forced (h : Rep n r l) (ha : Alone l m) {p : Ends}
    (he : Trie.summary r.2 = some p) : ∃ e ∈ m, single l e ∧ ends e = p := by
  obtain ⟨u,hu,hh⟩ := h.built.mem
    (fun x y => by cases x <;> simp [Trie.first]) he
  rw [h.marks u hu,flag] at hh
  split at hh
  · next hx =>
    obtain ⟨e,he⟩ := List.length_eq_one_iff.mp
      (of_decide_eq_true hx : (row u l).length = 1)
    obtain ⟨hm,hf⟩ := ha.forced he
    have hu' := (mem_row.mp (show e ∈ row u l by simp [he])).2
    refine ⟨e,hm,hf,?_⟩
    rw [← Option.some.inj hh]
    simp [ends,count,he,hu']
  · contradiction

end
end WM.Near.Peel
