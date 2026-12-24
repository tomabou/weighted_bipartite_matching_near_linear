import WeightedMatching.Transfer.Copies
namespace WM.Route.Transfer
open Trie Cut Finset

def includeSlot (x : Settings) (a : Token) (t : Slots) :=
  put (bits x) t (a.1,a.2::slots x t a.1)
def arrange (x : Settings) (l : Source) : Slots := l.foldr (includeSlot x) .empty
def lift (v : ℕ) (l : List ℕ) := l.map (fun i => (v,i))
def collect (x : Settings) (t : Slots) (w : List ℕ) :=
  w.flatMap fun v => lift v (slots x t v)
def part (l : Source) (v : ℕ) := segment Prod.fst l v

variable {x : Settings} {V : Verts} {E : Edges} {v : ℕ} {w : List ℕ}
  {l r : Source} {s : State} {y : List Shipment}

theorem part_eq (l : Source) (v : ℕ) :
    lift v ((part l v).map Prod.snd) = part l v := by
  rw [lift,List.map_map]
  apply List.map_congr_left (l := part l v) (g := id) (by
    intro a ha
    exact Prod.ext (of_decide_eq_true (List.mem_filter.mp ha).2).symm rfl) |>.trans
  exact List.map_id _

theorem part_used (y : List Shipment) (v : ℕ) :
    lift v (used y v) = part (y.map endOf) v := by
  have he : used y v = (part (y.map endOf) v).map Prod.snd := by
    simp [used,part,segment,List.filter_map,Function.comp_def]
  rw [he,part_eq]

theorem arrange_eq (g : Layout x V E) (h : Within V r) (hv : v ∈ V) :
    slots x (arrange x r) v = (part r v).map Prod.snd := by
  induction r with
  | nil => simp [slots,arrange,lookup,part,segment]
  | cons a r ih =>
    have hh := g.vertex _ (h a List.mem_cons_self)
    have ht := ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))
    change slots x (includeSlot x a (arrange x r)) v = _
    unfold slots includeSlot put lookup
    rw [get_set _ _ _ hh (g.vertex v hv)]
    by_cases he : v = a.1
    · subst v; simp [part,segment,ht]
    · simpa [he,Ne.symm he,part,segment] using ht

theorem free_arrange (g : Layout x V E) (h : Within V r) (hv : v ∈ V) :
    free x (arrange x r) v = freq r v := by
  rw [free,arrange_eq g h hv,List.length_map]; rfl

theorem count_part (l : Source) (v : ℕ) (a : Token) :
    (part l v).count a = if a.1 = v then l.count a else 0 := by
  by_cases h : a.1 = v
  · rw [if_pos h,part,segment,List.count_filter (by simp [h])]
  · have hh : a ∉ part l v := by simp [part,segment,h]
    rw [if_neg h,List.count_eq_zero_of_not_mem hh]

theorem count_collect (x : Settings) (t : Slots) (w : List ℕ) (a : Token) :
    (collect x t w).count a = w.count a.1 * (lift a.1 (slots x t a.1)).count a := by
  induction w with
  | nil => simp [collect]
  | cons v w ih =>
    rw [collect,List.flatMap_cons,List.count_append,← collect,ih,List.count_cons]
    by_cases h : v = a.1
    · subst v; simp [add_mul,add_comm]
    · have hh : a ∉ lift v (slots x t v) := by
        intro hm; obtain ⟨i,_,he⟩ := List.mem_map.mp hm; exact h (congrArg Prod.fst he)
      simp [h,List.count_eq_zero_of_not_mem hh]

theorem collected (g : Layout x w.toFinset E) (hn : w.Nodup)
    (hr : Within w.toFinset r) (hu : Routed x w.toFinset E l (arrange x r) s y) :
    (collect x (room s) w ++ y.map endOf).Perm r := by
  apply List.perm_iff_count.mpr
  intro a
  rw [List.count_append,count_collect]
  by_cases ha : a.1 ∈ w.toFinset
  · rw [List.count_eq_one_of_mem hn (List.mem_toFinset.mp ha),one_mul]
    have hh := (hu.marginals.2 a.1 ha).map (fun i => (a.1,i))
    rw [arrange_eq g hr ha,List.map_append,← lift,part_used,← lift,← lift,part_eq] at hh
    have ht := hh.count_eq a
    rw [List.count_append,count_part,if_pos rfl,count_part,if_pos rfl] at ht
    omega
  · have he : a ∉ r := fun hm => ha (hr _ hm)
    have hs : a ∉ y.map endOf := by
      intro hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hu.paths.dst.mem_iff.mp hm)
      exact ha (hu.ok.actions.entries _ hb).2.1
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr ha),zero_mul,
      List.count_eq_zero_of_not_mem hs,List.count_eq_zero_of_not_mem he]

end WM.Route.Transfer
