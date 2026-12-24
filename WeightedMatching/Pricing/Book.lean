import WeightedMatching.Pricing.Quotient
namespace WM.Pricing
open Scale Expansion Trie
noncomputable section
abbrev Page := List ℕ × T ℝ
abbrev Book := T (ℕ × T ℝ)
def label (w : List ℕ) := w.head?.getD 0
def index (q : Page) := q.1.map fun v => (v,label q.1,q.2)
def book (n : ℕ) (l : List Page) := table n (l.flatMap index)
def fetch (n : ℕ) (b : Book) (v : ℕ) := lookup n b v (0,.empty)
def tag (n : ℕ) (b : Book) (v : ℕ) := (fetch n b v).1
def quoteAt (n : ℕ) (b : Book) (v : ℕ) := price n (fetch n b v).2 v

variable {A : Type} {u : List A} {f : A → List ℕ} {a b : A}
  {n v : ℕ} {w : List ℕ} {p : A → T ℝ} {s : Book}

def names (u : List A) (f : A → List ℕ) := u.map fun a => label (f a)
def gather (n : ℕ) (u : List A) (f : A → List ℕ) (p : A → T ℝ) :=
  book n (u.map fun a => (f a,p a))
structure Cover (n : ℕ) (w : List ℕ) (u : List A) (f : A → List ℕ) : Prop where
  fit : Trie.Fits n w
  nodup : w.Nodup
  perm : (u.flatMap f).Perm w
  nonempty : ∀ a ∈ u, f a ≠ []

theorem unique_block (h : (u.flatMap f).Nodup) (ha : a ∈ u) (hb : b ∈ u)
    (hva : v ∈ f a) (hvb : v ∈ f b) : a=b := by
  induction u with
  | nil => contradiction
  | cons c u ih =>
    rw [List.flatMap_cons,List.nodup_append] at h
    rcases List.mem_cons.mp ha with rfl | hta <;> rcases List.mem_cons.mp hb with rfl | htb
    · rfl
    · exact (h.2.2 v hva v (List.mem_flatMap.mpr ⟨_,htb,hvb⟩) rfl).elim
    · exact (h.2.2 v hvb v (List.mem_flatMap.mpr ⟨_,hta,hva⟩) rfl).elim
    · exact ih h.2.1 hta htb

namespace Cover
variable (h : Cover n w u f)
include h
theorem nodup_all : (u.flatMap f).Nodup := h.perm.nodup_iff.mpr h.nodup
theorem part (ha : a ∈ u) : (f a).Nodup := (List.nodup_flatMap.mp h.nodup_all).1 _ ha
theorem sub (ha : a ∈ u) : f a ⊆ w := fun _ hv => h.perm.mem_iff.mp (List.mem_flatMap.mpr ⟨a,ha,hv⟩)
theorem block (hv : v ∈ w) : ∃ a ∈ u, v ∈ f a := List.mem_flatMap.mp (h.perm.mem_iff.mpr hv)
theorem rep (ha : a ∈ u) : label (f a) ∈ f a := by
  obtain ⟨i,t,he⟩ := List.exists_cons_of_ne_nil (h.nonempty _ ha)
  simp [label,he]
theorem same (ha : a ∈ u) (hb : b ∈ u) (he : label (f a) = label (f b)) : a=b :=
  unique_block h.nodup_all ha hb (h.rep ha) (he.symm ▸ h.rep hb)
theorem shifts (P : A → ℝ → Prop) (hp : ∀ a ∈ u, ∃ q, P a q) :
    ∃ z : Vec ℕ, ∀ a ∈ u, P a (z (label (f a))) := by
  have hh : ∀ i, ∃ q, ∀ a ∈ u, label (f a) = i → P a q := by
    intro i
    by_cases he : ∃ a ∈ u, label (f a) = i
    · obtain ⟨a,ha,rfl⟩ := he
      obtain ⟨q,hq⟩ := hp _ ha
      exact ⟨q,fun b hb hb' => by rw [h.same hb ha hb']; exact hq⟩
    · exact ⟨0,fun a ha h' => (he ⟨a,ha,h'⟩).elim⟩
  exact ⟨fun i => Classical.choose (hh i),fun a ha => Classical.choose_spec (hh _) a ha rfl⟩

theorem sum (g : Vec ℕ) :
    ∑ v ∈ w.toFinset, g v = (u.map fun a => ∑ v ∈ (f a).toFinset, g v).sum := by
  rw [List.sum_toFinset _ h.nodup,← (h.perm.map g).sum_eq,sum_flatMap]
  exact congrArg List.sum (List.map_congr_left fun _ ha => (List.sum_toFinset _ (h.part ha)).symm)

theorem indices : Trie.Fits n (names u f) := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  exact h.fit _ (h.sub ha (h.rep ha))

theorem get (p : A → T ℝ) (ha : a ∈ u) (hv : v ∈ f a) :
    fetch n (gather n u f p) v = (label (f a),p a) := by
  unfold fetch lookup gather book
  rw [List.flatMap_map]
  have he : Trie.get n (table n (u.flatMap fun a => index (f a,p a))) v =
      some (label (f a),p a) := by
    refine table_eq ?_ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨v,hv,rfl⟩⟩) ?_
    · intro q hq
      obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp hq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact h.fit i (h.sub hb hi)
    · intro q hq hq'
      obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp hq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      change v=i at hq'; subst i
      rw [unique_block h.nodup_all ha hb hv hi]
  rw [he]; rfl

theorem eq_tag (p : A → T ℝ) (ha : a ∈ u) (hv : v ∈ f a) :
    tag n (gather n u f p) v = label (f a) := congrArg Prod.fst (h.get p ha hv)
theorem eq_price (p : A → T ℝ) (ha : a ∈ u) (hv : v ∈ f a) :
    quoteAt n (gather n u f p) v = price n (p a) v := by rw [quoteAt,h.get p ha hv]

theorem toName (p : A → T ℝ) : ∀ i ∈ w.toFinset, tag n (gather n u f p) i ∈ (names u f).toFinset := by
  intro i hi
  obtain ⟨a,ha,hv⟩ := h.block (List.mem_toFinset.mp hi)
  rw [h.eq_tag p ha hv]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,ha,rfl⟩)

theorem equal (p : A → T ℝ) (ha : a ∈ u) (hv : v ∈ w) :
    tag n (gather n u f p) v = label (f a) ↔ v ∈ f a := by
  obtain ⟨b,hb,hw⟩ := h.block hv
  rw [h.eq_tag p hb hw]
  exact ⟨fun he => h.same hb ha he ▸ hw,fun he => by rw [unique_block h.nodup_all hb ha hw he]⟩
end Cover
end
end WM.Pricing
