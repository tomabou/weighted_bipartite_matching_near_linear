import WeightedMatching.Pricing.Paths
namespace WM.Pricing
open Scale Expansion Finset Trie
open Route.Game (graph numbered)
noncomputable section
abbrev Entry := ℕ × Arc
def entries (l : Arcs) := (List.range l.length).zip l
def channel (a : Entry) : Route.Edge := (a.1,link a.2)
def costs (n : ℕ) (l : Arcs) := table n ((entries l).map fun a => (a.1,wt a.2))
def readArc (n : ℕ) (w : T ℝ) (e : Route.Edge) : Arc := (e.1,e.2.1,e.2.2,price n w e.1)

theorem numbered_eq (l : Arcs) : numbered (links l) = (entries l).map channel := by
  unfold numbered links entries
  rw [List.length_map]
  generalize List.range l.length = t
  induction l generalizing t with
  | nil => simp
  | cons e l ih => cases t with
    | nil => simp
    | cons a t => simp [ih,channel]

theorem entries_snd (l : Arcs) : (entries l).map Prod.snd = l :=
  List.map_snd_zip (by simp)
theorem entries_fst (l : Arcs) : (entries l).map Prod.fst = List.range l.length :=
  List.map_fst_zip (by simp)
theorem entry_bound {l : Arcs} {a : Entry} (h : a ∈ entries l) : a.1 < l.length := by
  have hh := List.mem_map_of_mem (f := Prod.fst) h
  rwa [entries_fst,List.mem_range] at hh

variable {n : ℕ} {l : Arcs} {a : Entry}

theorem cost_read (hl : l.length ≤ 2^n) (h : a ∈ entries l) :
    price n (costs n l) a.1 = wt a.2 := by
  unfold price lookup costs
  have hh : get n (table n ((entries l).map fun b => (b.1,wt b.2))) a.1 = some (wt a.2) := by
    refine table_eq ?fit (List.mem_map.mpr ⟨a,h,rfl⟩) ?uniq
    case uniq =>
      intro b hb he
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      have hh := List.inj_on_of_nodup_map (f := Prod.fst)
        (show ((entries l).map Prod.fst).Nodup by rw [entries_fst]; exact List.nodup_range) h hc he
      rw [hh]
    case fit =>
      intro b hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact (entry_bound hc).trans_le hl
  rw [hh]; rfl

theorem residual_eq (hl : l.length ≤ 2^n) (t : ℝ) (y : Vec ℕ) :
    residual n (costs n l) (graph (links l)) t y = score l t y := by
  unfold residual graph
  rw [List.sum_toFinset _ (Route.Game.nodup _),numbered_eq,List.map_map]
  change _ = (l.map fun a => rho t (red y a)).sum
  conv => rhs; rw [← entries_snd l,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  change rho t (price n (costs n l) a.1-_) = _
  rw [cost_read hl ha]; rfl

end
end WM.Pricing
