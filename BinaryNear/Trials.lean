import BinaryNear.Model
import WeightedMatching.Trie.Mask

/-! A binary test preserves at least one perfect matching, using the original
records. The witness for any earlier test restricts to the retained edges. -/
namespace WM.BinaryNear
open Near Machine
noncomputable section

def edit (w : ℝ) (e : EdgeR) : EdgeR := (number e,src e,dst e,w)
def prices (q : ℕ) (t : Trial) (z : Split) : EList :=
  z.1.map (edit 0) ++ z.2.map (fun e => edit (color q t e) e)

def keepAt (L q : ℕ) (d : Trie.Mask) (e : EdgeR) : Bool :=
  Trie.member (2*L) d (address q e)
def retained (L q : ℕ) (l : EList) (z : Split) : Split :=
  let d := Trie.mask (2*L) (l.map (address q))
  (z.1.filter (keepAt L q d),z.2.filter (keepAt L q d))
def trial (f : Fixed) (L q : ℕ) (z : Split) (t : Trial) :=
  retained L q (f (L,(q,q),prices q t z)) z
def batch (f : Fixed) (L q : ℕ) (z : Split) :=
  (tests (bound L)).foldl (trial f L q) z

variable {L q : ℕ} {z : Split} {l : EList} {t : Trial}

def pricedGraph (h : Good L q (all z)) (t : Trial) : Instance ℝ where
  l := q
  r := q
  edges := prices q t z
  numbered := by
    have hn := h.numbered
    rw [all,List.map_append] at hn
    rw [prices,List.map_append,List.map_map,List.map_map]
    exact hn
  bounds e he := by
    rcases List.mem_append.mp he with hi|hi
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact h.limits a (List.mem_append.mpr (.inl ha))
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact h.limits a (List.mem_append.mpr (.inr ha))

theorem synced (h : Good L q (all z)) (t : Trial) : Sync h.graph (pricedGraph h t) := by
  refine ⟨rfl,rfl,?_⟩
  change (all z).map ends = (prices q t z).map ends
  rw [all,prices,List.map_append,List.map_append,List.map_map,List.map_map]
  rfl

theorem fits (h : Good L q (all z)) (ht : l.Sublist (prices q t z)) :
    Trie.Fits (2*L) (l.map (address q)) := by
  have hh : (prices q t z).map (address q) = (all z).map (address q) := by
    rw [prices,all,List.map_append,List.map_append,List.map_map,List.map_map]
    rfl
  intro u hu
  have hu' := (ht.map (address q)).subset hu
  rw [hh] at hu'
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu'
  exact h.address_lt he

theorem retained_all (L q : ℕ) (l : EList) (z : Split) :
    all (retained L q l z) =
    (all z).filter (keepAt L q (Trie.mask (2*L) (l.map (address q)))) := by
  simp only [retained,all,List.filter_append]

theorem retained_refines (L q : ℕ) (l : EList) (z : Split) :
    Refines (retained L q l z) z :=
  ⟨List.filter_sublist.subset,List.filter_sublist.subset⟩

theorem retained_good (h : Good L q (all z))
    (hr : Reduced (pricedGraph h t) l) : Good L q (all (retained L q l z)) := by
  have hs := synced h t
  have hp := hs.feasible h.simple h.small h.perfect
  obtain ⟨_,⟨m,hm⟩,_⟩ := Scale.common_price hp
  have ha := restore_perfect hs h.simple h.small hm.1 (List.Perm.refl _)
  have hc := fits (t:=t) h hr.sub
  rw [retained_all]
  have hb : ((all z).filter (keepAt L q (Trie.mask (2*L) (l.map (address q))))).Sublist
      (all z) := List.filter_sublist
  refine ⟨h.numbered.sublist (hb.map _),fun e he => h.limits e (hb.subset he),
    h.simple.sublist (hb.map _),(Nat.add_le_add_right hb.length_le _).trans h.size,
    _,⟨?_,ha.left,ha.right⟩,(ha.toMatching.perfect_iff.mp ha).1⟩
  intro e he
  obtain ⟨hu,hv⟩ := List.mem_filter.mp he
  refine List.mem_filter.mpr ⟨hu, (Trie.member_mask hc (h.address_lt hu)).mpr ?_⟩
  have hd := (table_correct hm.1 h.small (List.Perm.refl (m.map ends))
    (h.limits e hu).1).mp hv
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp hd
  exact List.mem_map.mpr ⟨a,hr.keep m hm ha,congrArg (offset q) heq⟩

theorem retained_witness (h : Good L q (all z))
    (hr : Reduced (pricedGraph h t) l) (hp : Potential l) : Witness q t (retained L q l z) := by
  obtain ⟨p,hp⟩ := hp
  have hs := (synced h t).simple h.simple
  have hc := fits (t:=t) h hr.sub
  have hu (e : EdgeR) (w : ℝ) (he : e ∈ all z) (hw : edit w e ∈ prices q t z)
      (hv : keepAt L q (Trie.mask (2*L) (l.map (address q))) e) :
      gap (Direct.merge p) e = w := by
    obtain ⟨a,ha,heq⟩ := List.mem_map.mp ((Trie.member_mask hc (h.address_lt he)).mp hv)
    have he' : a = edit w e := List.inj_on_of_nodup_map hs (hr.sub.subset ha) hw heq
    have hg := hp _ (he' ▸ ha : edit w e ∈ l)
    change (Direct.split (Direct.merge p)).1 (src e) -
      (Direct.split (Direct.merge p)).2 (dst e) = w
    rw [Direct.split_merge]
    exact hg.symm
  refine ⟨Direct.merge p,?_,?_⟩
  · intro e he
    obtain ⟨ha,hb⟩ := List.mem_filter.mp he
    exact hu e 0 (List.mem_append.mpr (.inl ha))
      (List.mem_append.mpr (.inl (List.mem_map_of_mem ha))) hb
  · intro e he
    obtain ⟨ha,hb⟩ := List.mem_filter.mp he
    exact hu e _ (List.mem_append.mpr (.inr ha))
      (List.mem_append.mpr (.inr (List.mem_map_of_mem (f:=fun a => edit (color q t a) a) ha))) hb

variable {f : Fixed} {a : Code ℝ f} {cost : ℕ → ℕ}

theorem trial_spec (hc : Certified L a cost) (h : Good L q (all z)) (t : Trial) :
    let H := pricedGraph h t
    let y := trial f L q z t
    Reduced H (f (L,H.input)) ∧ a.time (L,H.input) ≤ cost L ∧
    Good L q (all y) ∧ Refines y z ∧ Witness q t y := by
  have hs := synced h t
  have hb : (pricedGraph h t).m + (pricedGraph h t).n ≤ 2^L := by
    rw [← hs.size]; exact h.size
  obtain ⟨hr,hp,ht⟩ := hc _ (hs.simple h.simple) (hs.feasible h.simple h.small h.perfect) hb
  exact ⟨hr,ht,retained_good h hr,retained_refines _ _ _ _,retained_witness h hr hp⟩

theorem trials_spec (hc : Certified L a cost) (h : Good L q (all z)) (ts : List Trial) :
    let y := ts.foldl (trial f L q) z
    Good L q (all y) ∧ Refines y z ∧ y.2.length ≤ z.2.length ∧
    ∀ t ∈ ts, Witness q t y := by
  induction ts generalizing z with
  | nil => exact ⟨h,⟨List.Subset.refl _,List.Subset.refl _⟩,le_rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨_,_,hg,hr,hw⟩ := trial_spec hc h t
    obtain ⟨hs,hr',hl,hw'⟩ := ih hg
    have hh : (trial f L q z t).2.length ≤ z.2.length := List.filter_sublist.length_le
    refine ⟨hs,hr'.trans hr,hl.trans hh,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hw.refine hr'
    · exact hw' _ hu

end
end WM.BinaryNear
