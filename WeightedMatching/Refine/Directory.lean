import WeightedMatching.Refine.Assign

namespace WM.Route.Refine
open Cut Finset Trie Machine Machine.Code
noncomputable section

abbrev Directory := T Tally.Bag
def row (n : ℕ) (d : Directory) (i : ℕ) := lookup n d i Tally.zero
def insertRows (n : ℕ) (d : Directory) (e : Notice) (b : Tally.Bag × Tally.Bag) :=
  put n (put n d (e.1,b.1)) (e.2.1,b.2)
def revise (n : ℕ) (d : Directory) (e : Notice) :=
  insertRows n d e (Tally.partition n (row n d e.1) e.2.2)
def members (n : ℕ) (d : Directory) (i : ℕ) := Tally.keys n (row n d i)
def collect (n : ℕ) (d : Directory) (u : List ℕ) := u.flatMap (members n d)
def pre (X : Verts) (r : Owners) (S : Verts) := X.filter (fun v => r v ∈ S)
def single (n i : ℕ) (w : List ℕ) := put n .empty (i,ones n w)
def Index (n : ℕ) (X : Verts) (r : Owners) (d : Directory) :=
  ∀ i ∈ names X r, Tally.Rep n (row n d i) (fiber X r i) unit

variable {X S : Verts} {n v u i j : ℕ} {r s q : Owners} {e : Notice}
  {l w : List ℕ} {d : Directory}

@[simp] theorem mem_pre : v ∈ pre X r S ↔ v ∈ X ∧ r v ∈ S := mem_filter
theorem pre_sum (X : Verts) (r : Owners) (S : Verts) :
    volume (count X r) S = (pre X r S).card := by
  have hm : ∀ v ∈ pre X r S, r v ∈ S := fun _ hv => (mem_pre.mp hv).2
  have h := sum_fiberwise_of_maps_to hm unit
  simp only [unit,sum_const,smul_eq_mul,mul_one] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i hi
  exact congrArg card (show fiber X r i = fiber (pre X r S) r i by
    ext v; simp; grind)
theorem outer_fiber (X : Verts) (r s : Owners) (i : ℕ) :
    fiber X (s ∘ r) i = pre X r (fiber (names X r) s i) := by
  ext v; simp only [mem_fiber,mem_pre,Function.comp_apply]
  exact ⟨fun ⟨h,e⟩ => ⟨h,name _ h,e⟩,fun ⟨h,_,e⟩ => ⟨h,e⟩⟩
theorem outer_names (X : Verts) (r s : Owners) :
    names X (s ∘ r) = names (names X r) s := (image_image ..).symm

theorem index_single (h : Fits n w) (i : ℕ) :
    Index n w.toFinset (fun _ => i) (single n i w) := by
  intro j hj
  obtain ⟨v,hv,he⟩ := mem_names.mp hj
  subst j
  rw [row,single,lookup,put,get_set_self]
  simpa [fiber] using ones_rep h

namespace Index
variable (h : Index n X r d)
include h
theorem revise (hf : Tally.Fit n (names X r)) (hc : Change X n r e q) :
    Index n X q (Refine.revise n d e) := by
  obtain ⟨hs,ht⟩ := (h _ hc.old).partition hc.distinct hc.sub
  intro i hi
  rw [hc.growing] at hi
  have hb : i < 2^n := (mem_insert.mp hi).elim (fun e' => e' ▸ hc.fit) (hf _)
  rw [row,Refine.revise,insertRows,Panel.lookup_put _ _ _ hc.fit hb,Panel.lookup_put _ _ _ (hf _ hc.old) hb]
  by_cases he : i=e.2.1
  · subst i; rw [if_pos rfl,hc.fresh]; exact ht
  rw [if_neg he]
  by_cases he' : i=e.1
  · subst i; rw [if_pos rfl,hc.remain]; exact hs
  rw [if_neg he',hc.other he' he]
  exact h i ((mem_insert.mp hi).resolve_left he)
theorem data (hi : i ∈ names X r) :
    (members n d i).Nodup ∧ (members n d i).toFinset = fiber X r i :=
  (h _ hi).keys (by intros; exact Nat.zero_lt_one)
theorem size (hi : i ∈ names X r) :
    (members n d i).length = (row n d i).1 :=
  (List.toFinset_card_of_nodup (h.data hi).1).symm.trans
    ((congrArg card (h.data hi).2).trans (TallyOne (h _ hi)).symm)
theorem mem (hi : i ∈ names X r) (v : ℕ) :
    v ∈ members n d i ↔ v ∈ X ∧ r v = i := by
  rw [← List.mem_toFinset,(h.data hi).2,mem_fiber]
theorem collect (hn : l.Nodup) (hl : l.toFinset ⊆ names X r) :
    (Refine.collect n d l).Nodup ∧ (Refine.collect n d l).toFinset = pre X r l.toFinset := by
  have hv : ∀ i ∈ l, i ∈ names X r := fun _ hi => hl (List.mem_toFinset.mpr hi)
  constructor
  · refine List.nodup_flatMap.mpr ⟨fun _ hi => (h.data (hv _ hi)).1,hn.imp_of_mem ?_⟩
    intro a b ha hb hne
    refine List.disjoint_left.mpr fun v h1 h2 => ?_
    exact hne (((h.mem (hv _ ha) v).mp h1).2.symm.trans ((h.mem (hv _ hb) v).mp h2).2)
  · ext v; rw [List.mem_toFinset,Refine.collect,List.mem_flatMap,mem_pre,List.mem_toFinset]
    constructor
    · rintro ⟨i,hi,hv'⟩
      obtain ⟨hu,he⟩ := (h.mem (hv _ hi) v).mp hv'
      exact ⟨hu,he.symm ▸ hi⟩
    · rintro ⟨hu,he⟩
      exact ⟨_,he,(h.mem (name r hu) v).mpr ⟨hu,rfl⟩⟩
end Index

end
end WM.Route.Refine
