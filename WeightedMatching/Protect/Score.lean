import WeightedMatching.Protect.FirstCode

/-! Scoring the actual candidates. The initial exceptional list is
shared by all candidates. Records in the tail retain the old endpoints,
edge number and cost even when the residual is changed. -/
namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section

def sumCost (l : Labels) := (l.map fun a => a.2.2*|a.1|).sum
def retag (n : ℕ) (q : Trie.T ℝ) (a : Label) : Label := (a.1-diff n q a.2,a.2)
def limit (T : ℝ) (a : Label) := decide (1 ≤ a.2.2/T*|a.1|)

abbrev Pick := Trie.T ℝ × Arcs × ℝ
def score (n : ℕ) (T : ℝ) (l : Labels) (q : Trie.T ℝ) : Pick :=
  let s := l.map (retag n q)
  (q,(s.filter (limit T)).map Prod.snd,sumCost (s.filter fun a => !(limit T a)))

def baseline (l : Labels) : Pick := (.empty,[],sumCost l)
def addPrice (n : ℕ) (y : Vec ℕ) (d : Pick) := y+price n d.1

variable {ι : Type} {G : Net ι ℕ} {a b l : List ι} {vs : VS} {n L N k A C : ℕ}
  {T θ : ℝ} {F : UnitPrice} {p : Code ℝ F} {y : Vec ℕ} {key : ι → ℕ}
variable [DecidableEq ι]

def Shows (G : Net ι ℕ) (key : ι → ℕ) (a : List ι) (n : ℕ) (y : Vec ℕ) (r : Pick) :=
  ∃ b : List ι, (a++b).Nodup ∧ (a++b).toFinset ⊆ G.E ∧
    r.2.1 = b.map (encode G key) ∧ r.2.2 = cost G (a++b).toFinset (addPrice n y r)

theorem sum_labels (key : ι → ℕ) (x : Vec ℕ) (h : b.Nodup)
    {D : Finset ι} (hx : b.toFinset = G.E \ D) :
    sumCost (b.map (label G key x)) = cost G D x := by
  rw [sumCost,List.map_map,cost,← hx,norm,List.sum_toFinset _ h]
  rfl

theorem baseline_spec (h : Split G l a b y k A θ) (key : ι → ℕ) (n : ℕ) :
    Shows G key a n y (baseline (b.map (label G key y))) ∧
    (baseline (b.map (label G key y))).2.2 = cost G a.toFinset y := by
  have hz : addPrice n y (baseline (b.map (label G key y))) = y := by
    funext i; simp [addPrice,price,lookup,baseline]
  have ht := sum_labels key y (List.nodup_append.mp h.nd).2.1 h.diff
  refine ⟨⟨[],by simpa using (List.nodup_append.mp h.nd).1,by simpa using h.first.inside,rfl,?_⟩,ht⟩
  rw [hz,List.append_nil]
  exact ht

def flags (G : Net ι ℕ) (y z : Vec ℕ) (T : ℝ) (e : ι) :=
  decide (1 ≤ G.w e/T * |G.res (y+z) e|)

theorem flags_iff (h : Split G l a b y k A θ) (z : Vec ℕ) (T : ℝ) :
    (b.filter (flags G y z T)).toFinset = saturated (rest G a.toFinset y) T z ∧
    (b.filter (fun e => !(flags G y z T e))).toFinset =
      G.E \ (a.toFinset ∪ saturated (rest G a.toFinset y) T z) := by
  have he : ∀ e, e ∈ b ↔ e ∈ G.E ∧ e ∉ a.toFinset := fun e => by
    rw [← List.mem_toFinset,h.diff,Finset.mem_sdiff]
  have hd : (rest G a.toFinset y).E = G.E \ a.toFinset := rfl
  have hw : (rest G a.toFinset y).w = G.w := rfl
  constructor <;> ext e <;>
    simp only [List.mem_toFinset,List.mem_filter,flags,decide_eq_true_eq,saturated,
      Finset.mem_sdiff,Finset.mem_filter,hd,scaled,res_rest,Finset.mem_union,Bool.not_eq_true',
      decide_eq_false_iff_not,he,hw]
  tauto

theorem score_spec (h : Split G l a b y k A θ) (key : ι → ℕ) (n : ℕ) (T : ℝ)
    (q : Trie.T ℝ) :
    let z := price n q
    let B := a.toFinset ∪ saturated (rest G a.toFinset y) T z
    let r := score n T (b.map (label G key y)) q
    Shows G key a n y r ∧ a.length+r.2.1.length = B.card ∧ r.2.2 = cost G B (y+z) := by
  let z := price n q
  let d := b.filter (flags G y z T)
  let U := a.toFinset ∪ saturated (rest G a.toFinset y) T z
  let r := score n T (b.map (label G key y)) q
  have he : retag n q ∘ label G key y = label G key (y+z) := by
    funext e
    change (G.res y e - G.D.B z e,encode G key e) = (G.res (y+z) e,encode G key e)
    simp only [Net.res,Ends.B,Pi.add_apply]; congr 1; ring
  have hd : r.2.1 = d.map (encode G key) ∧
      r.2.2 = sumCost ((b.filter (fun e => !(flags G y z T e))).map (label G key (y+z))) := by
    simp only [r,score,List.map_map,he,List.filter_map]
    exact ⟨rfl,rfl⟩
  have hb := flags_iff h z T
  have hsub : d.Sublist b := List.filter_sublist
  have hn := ((List.Sublist.refl a).append hsub).nodup h.nd
  have ha : (a++d).toFinset = U := by rw [List.toFinset_append]; exact congrArg _ hb.1
  have hu : U ⊆ G.E := by
    apply Finset.union_subset h.first.inside
    exact fun _ hi => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1
  have hc : r.2.2 = cost G U (y+z) := hd.2.trans
    (sum_labels _ _ ((List.nodup_append.mp h.nd).2.1.filter _) hb.2)
  refine ⟨⟨d,hn,by rwa [ha],hd.1,by rw [ha]; exact hc⟩,?_,hc⟩
  change a.length + r.2.1.length = U.card
  rw [← ha,List.toFinset_card_of_nodup hn,List.length_append,hd.1,List.length_map]

end
end WM.Protect
