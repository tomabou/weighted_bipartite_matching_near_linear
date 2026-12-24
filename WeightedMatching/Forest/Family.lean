import WeightedMatching.Forest.Tree

/-! One forest per colour. The separate sparse dictionary stores a
copy of the threshold at each eligible output. This permits rewiring
even at the first level with no access to the caller's edge table. -/
namespace WM.Forest
open Batch Cable Machine
noncomputable section

abbrev Item (h : ℕ) := ℕ × Tree h
abbrev SetUp (h : ℕ) := Trie.T (Wire.Hit ℝ) × List (Item h)
def colors (b h : ℕ) := Finset.range (b^h)
def family (b h : ℕ) (f : ℕ → Tree h) := tab (b^h) fun c => (c,f c)

structure Rep (n b h : ℕ) (s : Scene) (R : Raws) (D : Table) (x : SetUp h) : Prop where
  stored : ∀ j<2^n, Trie.get n x.1 j=R j
  sync : ∃ f, x.2=family b h f ∧ ∀ c<b^h, Sync n b h c s R D (f c)

variable {n b h i : ℕ} {s : Scene} {R : Raws} {D : Table} {x : SetUp h}

def empty (b h : ℕ) : SetUp h := (.empty,family b h fun _ => Wire.blank ℝ (h+1))
def write (n b : ℕ) (x : SetUp h) (p : Wiring.Write) : SetUp h :=
  let r := Trie.get n x.1 p.2.1
  (x.1,x.2.map (fun u => (u.1,rewire n b u.1 u.2 r p)))
def inject (n b : ℕ) (x : SetUp h) (a : ℝ) (p : Tap) : SetUp h :=
  let r := Trie.get n x.1 p.2.1
  (x.1,x.2.map (fun u => (u.1,receive n b u.1 u.2 r a p)))
def reset (n : ℕ) (x : SetUp h) (i : ℕ) (r : Raw) : SetUp h :=
  (Trie.set Trie.first n x.1 i r,x.2.map (fun u => (u.1,clear n u.2 i r)))
def read (n : ℕ) (x : SetUp h) (i : ℕ) :=
  (x.2.map (fun u => (Wire.atNode n u.2 i).1)).sum
def search (l : List (Item h)) : Option ℕ :=
  l.foldr (fun u z => (Wire.peek u.2).elim z some) none
def peek (x : SetUp h) := search x.2
def Eligible (n b h : ℕ) (R : Raws) (D : Table) (k : ℕ) :=
  ∃ i<2^n, ∃ v, R i=some (k,v) ∧ ∃ c ∈ colors b h, 0≤v+(D i c).mass

theorem Rep.length (hx : Rep n b h s R D x) : x.2.length=b^h := by
  obtain ⟨f,he,_⟩ := hx.sync; rw [he,family,tab_length]

theorem Rep.empty (n b h : ℕ) : Rep n b h base (fun _ => none) 0 (empty b h) :=
  ⟨fun j _ => Trie.get_empty n j,_,rfl,fun _ _ => Sync.empty _ _ _ _⟩

theorem family_map (b h : ℕ) (f : ℕ → Tree h) (g : ℕ → Tree h → Tree h) :
    (family b h f).map (fun u => (u.1,g u.1 u.2))=family b h (fun c => g c (f c)) := by
  simp [family,tab,Function.comp_def]

theorem Rep.write (hx : Rep n b h s R D x) {p : Wiring.Write}
    (hd : p.1<h) (hi : p.2.1<2^n) (hr : Fits n b p.2.2) :
    Rep n b h (Wiring.change p s) R D (write n b x p) := by
  obtain ⟨f,he,hf⟩ := hx.sync
  refine ⟨hx.stored,fun c => rewire n b c (f c) (R p.2.1) p,?_,
    fun c hc => (hf _ hc).rewire hd hi hr⟩
  simp only [Forest.write,he,hx.stored _ hi]
  exact family_map _ _ _ (fun c t => rewire n b c t (R p.2.1) p)

theorem Rep.inject (hx : Rep n b h s R D x) {p : Tap}
    (hd : p.1≤h) (hi : p.2.1<2^n) (a : ℝ) :
    Rep n b h s R (D+shift b s a p) (inject n b x a p) := by
  obtain ⟨f,he,hf⟩ := hx.sync
  refine ⟨hx.stored,fun c => receive n b c (f c) (R p.2.1) a p,?_,
    fun c hc => (hf _ hc).receive hd hi a⟩
  simp only [Forest.inject,he,hx.stored _ hi]
  exact family_map _ _ _ (fun c t => receive n b c t (R p.2.1) a p)

theorem Rep.reset (hx : Rep n b h s R D x) (hi : i<2^n) (r : Raw) :
    Rep n b h s (Wire.patch R i r) (clears D i) (reset n x i r) := by
  obtain ⟨f,he,hf⟩ := hx.sync
  refine ⟨?_,fun c => clear n (f c) i r,?_,fun c hc => (hf _ hc).clear hi r⟩
  · intro j hj
    simp only [Forest.reset,Trie.get_set _ _ _ hi hj,hx.stored _ hj,Wire.patch]
  · simp only [Forest.reset,he]; exact family_map _ _ _ (fun _ t => clear n t i r)

theorem Rep.read (hx : Rep n b h s R D x) (hi : i<2^n) :
    read n x i=(Tick.total (colors b h) (D i)).net := by
  obtain ⟨f,he,hf⟩ := hx.sync
  rw [Forest.read,he,family,tab,List.map_map,← tab,tab_sum]
  exact Finset.sum_congr rfl fun c hc =>
    congrArg Prod.fst ((hf c (Finset.mem_range.mp hc)).counts _ hi)

theorem search_some {l : List (Item h)} {k : ℕ} (he : search l=some k) :
    ∃ u ∈ l, Wire.peek u.2=some k := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rw [search,List.foldr_cons,← search] at he
    cases hq : Wire.peek u.2 with
    | none =>
      rw [hq] at he
      obtain ⟨a,ha,hr⟩ := ih he
      exact ⟨a,List.mem_cons_of_mem _ ha,hr⟩
    | some v =>
      rw [hq] at he
      exact ⟨u,List.mem_cons_self,hq.trans he⟩

theorem search_none {l : List (Item h)} (he : search l=none) :
    ∀ u ∈ l, Wire.peek u.2=none := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [search,List.foldr_cons,← search] at he
    cases hq : Wire.peek u.2 with
    | none =>
      rw [hq] at he
      intro a ha; rcases List.mem_cons.mp ha with rfl|ha
      · exact hq
      · exact ih he a ha
    | some v => rw [hq] at he; contradiction

theorem Rep.some (hx : Rep n b h s R D x) {k : ℕ} (he : peek x=some k) :
    Eligible n b h R D k := by
  obtain ⟨f,ht,hf⟩ := hx.sync
  obtain ⟨u,hu,hk⟩ := search_some he
  rw [ht,family,tab] at hu
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
  have hv := hf c (List.mem_range.mp hc)
  obtain ⟨i,hi,v,hr,hz⟩ := hv.valid.exact.1 k hk
  rw [hv.counts _ hi] at hz
  exact ⟨i,hi,v,hr,c,Finset.mem_range.mpr (List.mem_range.mp hc),hz⟩

theorem Rep.none (hx : Rep n b h s R D x) (he : peek x=none) :
    ∀ k, ¬Eligible n b h R D k := by
  obtain ⟨f,ht,hf⟩ := hx.sync
  rintro k ⟨i,hi,v,hr,c,hc,hz⟩
  have hv := hf c (Finset.mem_range.mp hc)
  have hm : (c,f c) ∈ x.2 := by
    rw [ht,family,tab]
    exact List.mem_map.mpr ⟨c,List.mem_range.mpr (Finset.mem_range.mp hc),rfl⟩
  exact hv.valid.exact.2.mp (search_none he _ hm) k
    ⟨i,hi,v,hr,by rw [hv.counts _ hi]; exact hz⟩

end
end WM.Forest
