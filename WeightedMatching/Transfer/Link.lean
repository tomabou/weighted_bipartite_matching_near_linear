import WeightedMatching.Transfer.Search

namespace WM.Route.Transfer
open Cut Finset
open Game (Split Response Links)

def image (t : Roll) (S : Verts) := t.2.toFinset.filter fun i => owner t.1 i ∈ S
def marked (r : Roll) (a : Token) := a ∈ sheet r
def ends (l : List Shipment) := l.map startOf ++ l.map endOf
def ids (l : Source) := l.map Prod.snd
def real (y : List Shipment) : Links := y.map fun a => ((startOf a).2,(endOf a).2)
abbrev Delivery := Source × Source × List Shipment
def matching (q : Delivery) := (ids q.1).zip (ids q.2.1) ++ real q.2.2
def missing (q : Delivery) := q.1++q.2.1

variable {d : Plan} {E : Edges} {m : Mass} {k n : ℕ} {t : Roll} {q : Delivery}
  {p : Greedy.Pair} {S V : Verts} {a : Token} {y : List Shipment} {l r : Source}

@[simp] theorem ids_assign (b : Book) (u : List ℕ) : ids (assign b u) = u := by
  simp [ids,assign,token,Function.comp_def]

theorem marked_iff (h : marked t a) (S : Verts) :
    a.2 ∈ image t S ↔ a.1 ∈ S := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  simp [image,token,hi]

theorem freq_hits (l : Source) (S : Verts) : volume (freq l) S = Game.hits (l.map Prod.fst) S := by
  induction l with
  | nil => simp [volume,freq,Trie.segment,Game.hits]
  | cons a l ih =>
    rw [volume] at ih ⊢
    rw [List.map_cons,Game.hits_cons]
    simp only [freq_cons,sum_add_distrib,sum_ite_eq,ih,add_comm]

theorem image_count (h : Roster V m n k t) (hs : S ⊆ V) :
    Game.count t.2.toFinset (image t S) = 2*volume m S := by
  have he : volume (freq (sheet t)) S = 2*volume m S := by
    rw [volume,volume,mul_sum]; exact sum_congr rfl fun v hv => h.times _ (hs hv)
  rw [← he,freq_hits,Game.count_eq_hits h.proper.nodup,sheet,assign,List.map_map,
    Game.hits,Game.hits,List.filter_map,List.length_map]
  apply congrArg List.length
  refine List.filter_congr fun i hi => ?_
  simp [image,hi,Function.comp_def,token]

theorem image_side (h : Roster V m n k t) (hs : S ⊆ V)
    (hl : volume m S ≤ volume m (V \ S)) :
    Game.side t.2.toFinset (image t S) = 2*volume m S := by
  have hh := Game.count_sub t.2.toFinset (image t S)
  rw [image_count h hs,h.proper.card,h.size] at hh
  rw [Game.side,image_count h hs]; have := volume_sub m hs; omega

theorem cost_real (h : ∀ a ∈ ends y, marked t a) (S : Verts) :
    Game.cost (real y) (image t S) = Game.cost (Game.realized y) S := by
  unfold Game.cost real Game.realized
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro a ha
  have h₁ := marked_iff (h (startOf a) (List.mem_append_left _ (List.mem_map_of_mem ha))) S
  have h₂ := marked_iff (h (endOf a) (List.mem_append_right _ (List.mem_map_of_mem ha))) S
  simp only [Function.comp_def,Game.cross,Game.link,h₁,h₂]

theorem cost_missing (t : Roll) (l r : Source)
    (h : ∀ a ∈ l++r, marked t a) (S : Verts) :
    Game.cost ((ids l).zip (ids r)) (image t S) ≤ volume (freq (l++r)) S := by
  apply le_trans (Game.ghost_cost ((ids l,ids r),[]) _)
  rw [freq_hits,Greedy.support,ids,ids,← List.map_append,Game.hits,Game.hits,
    List.filter_map,List.filter_map,List.length_map,List.length_map]
  apply le_of_eq
  apply congrArg List.length
  apply List.filter_congr
  intro a ha
  simp only [Function.comp_def,marked_iff (h _ ha) S]

theorem Sent.whole (h : Sent d E (assign t.1 p.1) (assign t.1 p.2) q)
    (hr : Roster V m n k t) (hs : Split t.2.toFinset p) :
    (missing q ++ ends q.2.2).Perm (sheet t) := by
  apply List.Perm.trans _ ((h.left.append h.right).trans (hr.split hs))
  rw [missing,ends,List.append_assoc,List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

theorem Sent.equal (h : Sent d E (assign t.1 p.1) (assign t.1 p.2) q)
    (hs : Split t.2.toFinset p) : q.1.length = q.2.1.length := by
  have := h.left.length_eq
  have := h.right.length_eq
  have := hs.same
  simp only [assign,List.length_append,List.length_map] at *; omega

theorem Sent.response (h : Sent d E (assign t.1 p.1) (assign t.1 p.2) q)
    (hs : Split t.2.toFinset p) : Response p (matching q) := by
  have he : (ids q.1).length = (ids q.2.1).length := by simp [ids,h.equal hs]
  constructor
  · rw [matching,List.map_append,List.map_fst_zip he.le]
    have hh := h.left.map Prod.snd
    rw [List.map_append,show (assign t.1 p.1).map Prod.snd = p.1 from ids_assign _ _] at hh
    simpa only [ids,real,List.map_map,Function.comp_def] using hh
  · rw [matching,List.map_append,List.map_snd_zip he.ge]
    have hh := h.right.map Prod.snd
    rw [List.map_append,show (assign t.1 p.2).map Prod.snd = p.2 from ids_assign _ _] at hh
    simpa only [ids,real,List.map_map,Function.comp_def] using hh

theorem Sent.cost (h : Sent d E (assign t.1 p.1) (assign t.1 p.2) q)
    (hr : Roster V m n k t) (hs : Split t.2.toFinset p) (S : Verts) :
    Game.cost (matching q) (image t S) ≤ Game.cost (Game.realized q.2.2) S +
      volume (freq (missing q)) S := by
  have hw := h.whole hr hs
  rw [matching,Game.cost_append,add_comm,cost_real (t := t)
    (fun _ hm => hw.mem_iff.mp (List.mem_append_right _ hm))]
  exact Nat.add_le_add_left (cost_missing t _ _ (fun _ hm =>
    hw.mem_iff.mp (List.mem_append_left _ hm)) _) _

end WM.Route.Transfer
