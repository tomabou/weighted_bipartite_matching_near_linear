import WeightedMatching.Protect.Compute

namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section

theorem perm_map {α β : Type} (f : α → β) (l : List α) (r : List β)
    (hp : r.Perm (l.map f)) : ∃ s : List α, s.Perm l ∧ r = s.map f := by
  induction r generalizing l with
  | nil =>
    have he := hp.length_eq
    simp only [List.length_map,List.length_nil] at he
    rw [List.length_eq_zero_iff.mp he.symm]; exact ⟨[],.nil,rfl⟩
  | cons b r ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp List.mem_cons_self)
    obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
    obtain ⟨s,hs,he⟩ := ih (u++v) ((hp.trans (List.perm_middle.map f)).cons_inv)
    exact ⟨a::s,(hs.cons _).trans List.perm_middle.symm,by rw [he,List.map_cons]⟩

abbrev Label := ℝ × Arc ℝ
abbrev Labels := List Label
abbrev FirstOut := Trie.T ℝ × Labels × Labels

def diff (n : ℕ) (p : Trie.T ℝ) (e : Arc ℝ) := price n p (src e.1) - price n p (dst e.1)
def tag (n : ℕ) (p : Trie.T ℝ) (e : Arc ℝ) : Label := (wt e.1 - diff n p e,e)
def larger (a b : Label) := decide (|b.1| ≤ |a.1|)
def prep (x : Job) (p : Trie.T ℝ) :=
  let j := x.1
  Sorting.sort larger j.1 (x.2.2.map (tag j.1 p))
def takeCount (x : Job) := x.1.2.2.2.2 * (x.1.2.2.2.1+1)
def firstPass (F : UnitPrice) (x : Job) : FirstOut :=
  let p := F (x.1.1,x.1.2.1,x.2.1,x.2.2.map Prod.fst)
  let r := prep x p
  (p,r.take (takeCount x),r.drop (takeCount x))

def theta (l : Labels) := l.head?.elim 0 (fun a => |a.1|)

variable {ι : Type} {G : Net ι ℕ} {l a b : List ι} {vs : VS} {n L N k A C : ℕ}
  {F : UnitPrice} {p : Code ℝ F}

def label (G : Net ι ℕ) (key : ι → ℕ) (y : Vec ℕ) (e : ι) : Label :=
  (G.res y e,encode G key e)

theorem compare_larger : Sorting.Compare larger where
  trans := by simp only [larger,decide_eq_true_eq]; exact fun _ _ _ h k => k.trans h
  total := by simp only [larger,Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _

theorem theta_spec (G : Net ι ℕ) (key : ι → ℕ) (y : Vec ℕ) (a b : List ι)
    (h : (a++b).Pairwise fun i j => |G.res y j| ≤ |G.res y i|) :
    let t := theta (b.map (label G key y))
    0 ≤ t ∧ (∀ e ∈ b, |G.res y e| ≤ t) ∧
      (0 < t → b ≠ [] ∧ ∀ e ∈ a, t ≤ |G.res y e|) := by
  cases b with
  | nil => simp [theta]
  | cons v b =>
    obtain ⟨_,hh,ha⟩ := List.pairwise_append.mp h
    refine ⟨abs_nonneg (G.res y v),?_,fun _ => ⟨List.cons_ne_nil _ _,fun _ he => ha _ he _ List.mem_cons_self⟩⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact le_rfl
    · exact (List.pairwise_cons.mp hh).1 _ he

variable [DecidableEq ι]

structure Split (G : Net ι ℕ) (l a b : List ι) (y : Vec ℕ) (k A : ℕ) (θ : ℝ) : Prop where
  perm : (a++b).Perm l
  nd : (a++b).Nodup
  diff : b.toFinset = G.E \ a.toFinset
  first : First G k A y a.toFinset θ

theorem first_aux (h : Data G l vs n L N k) (key : ι → ℕ) (y : Vec ℕ)
    (hy : approximation (Robust.unit G) A y)
    (hp : (a++b).Perm l) (ha : a.length = min (A*(k+1)) l.length)
    (hs : (a++b).Pairwise fun i j => |G.res y j| ≤ |G.res y i|) :
    Split G l a b y k A (theta (b.map (label G key y))) := by
  obtain ⟨ht,hb,hg⟩ := theta_spec G key y a b hs
  have hn := hp.nodup_iff.mpr h.nodup
  have hx := List.nodup_append.mp hn
  have hc : a.toFinset.card = min (A*(k+1)) l.length :=
    (List.toFinset_card_of_nodup hx.1).trans ha
  have hall (e : ι) : e ∈ G.E ↔ e ∈ a ∨ e ∈ b := by
    rw [← h.edge_iff,← hp.mem_iff,List.mem_append]
  have he : b.toFinset = G.E \ a.toFinset := by
    ext e
    simp only [Finset.mem_sdiff,List.mem_toFinset,hall]
    exact ⟨fun h' => ⟨.inr h',fun hh => hx.2.2 e hh e h' rfl⟩,fun hh => hh.1.resolve_left hh.2⟩
  refine ⟨hp,hn,he,hy,fun e hm => (hall _).mpr (.inl (List.mem_toFinset.mp hm)),
    hc.trans_le (min_le_left _ _),ht,?_,?_⟩
  · intro e hm; exact hb e (List.mem_toFinset.mp (he.symm ▸ hm))
  · intro hm
    obtain ⟨hh,hu⟩ := hg hm
    have hlen := hp.length_eq
    rw [List.length_append] at hlen
    have := List.length_pos_iff.mpr hh
    exact ⟨by omega,fun i hi => hu _ (List.mem_toFinset.mp hi)⟩

theorem first_correct (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) :
    let r := firstPass F (job G l vs key n L N k A)
    let y := price n r.1
    ∃ a b, Split G l a b y k A (theta r.2.2) ∧
      r.2.1 = a.map (label G key y) ∧ r.2.2 = b.map (label G key y) := by
  let x := job G l vs key n L N k A
  let v := F (n,L,vs,l.map (record G key))
  let y := price n v
  have hv : vs.length+(l.map (record G key)).length ≤ (2^L)^5 := by
    rw [List.length_map]
    have := h.atMost
    have := h.cover
    omega
  have hh := (hu.spec _ _ h.different h.fields (h.inside key) hv).1
  have hy : approximation (Robust.unit G) A y := by
    intro z t ht
    rw [← unit_error G key l h.nodup h.all,← unit_error G key l h.nodup h.all]
    exact hh z t ht
  have he : (l.map (label G key y)).length ≤ 2^n := by rw [List.length_map]; have := h.edge_len; omega
  obtain ⟨hp,hs⟩ := Sorting.spec larger compare_larger he
  obtain ⟨r,hr,he'⟩ := perm_map _ _ _ hp
  rw [he',List.pairwise_map] at hs
  have hs' : r.Pairwise fun i j => |G.res y j| ≤ |G.res y i| := by
    simpa only [larger,decide_eq_true_eq,label] using hs
  let c := A*(k+1)
  have eq : firstPass F x =
      (v,(r.take c).map (label G key y),(r.drop c).map (label G key y)) := by
    simp only [x,job,firstPass,prep,takeCount,List.map_map,List.map_take,List.map_drop]
    change (v,(Sorting.sort larger n (l.map (label G key y))).take c,
      (Sorting.sort larger n (l.map (label G key y))).drop c) = _
    rw [he']
  change ∃ a b, Split G l a b (price n (firstPass F x).1) k A (theta (firstPass F x).2.2) ∧ _
  rw [eq]
  exact ⟨r.take c,r.drop c,first_aux h key y hy (by rwa [List.take_append_drop])
    (by rw [List.length_take,hr.length_eq]) (by rwa [List.take_append_drop]),rfl,rfl⟩

end
end WM.Protect
