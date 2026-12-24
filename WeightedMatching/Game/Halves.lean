import WeightedMatching.Game.Session

/-! Matching siblings charges the imbalance between their two cut
counts once. There is no multiplicative loss at each binary level. -/
namespace WM.Route.Game
open Finset
open Greedy (Pair)

def half (w : List ℕ) : Pair := (w.take (w.length/2),w.drop (w.length/2))
def divide (ws : Blocks) := ws.map half
def separate (l : List Pair) := l.flatMap fun p => [p.1,p.2]
def next (ws : Blocks) := separate (divide ws)
def equal (ws : Blocks) (m : ℕ) := ∀ w ∈ ws, w.length = m

variable {m k : ℕ} {V : Verts} {w : List ℕ} {l : Links} {S : Verts}
  {ws : Blocks} {ms : List Links}

theorem Grouped.nodup (h : Grouped V ws) (hw : w ∈ ws) : w.Nodup := by
  obtain ⟨a,b,he⟩ := List.append_of_mem hw
  have hh := h.1
  rw [he,List.flatten_append,List.flatten_cons] at hh
  exact (List.nodup_append.mp (List.nodup_append.mp hh).2.1).1

theorem equal.half (h : equal ws (2*m)) (hw : w ∈ ws) :
    (Game.half w).1.length = m ∧ (Game.half w).2.length = m := by
  have := h _ hw
  simp only [Game.half,List.length_take,List.length_drop]; omega

theorem equal.next (h : equal ws (2*m)) : equal (Game.next ws) m := by
  intro v hv
  obtain ⟨p,hp,hh⟩ := List.mem_flatMap.mp hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl
  · exact (h.half hu).1
  · exact (h.half hu).2

@[simp] theorem half_join (w : List ℕ) : (half w).1 ++ (half w).2 = w := List.take_append_drop _ _
@[simp] theorem divide_items (ws : Blocks) : Greedy.items (divide ws) = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((half w).1++(half w).2) ++ Greedy.items (divide ws) = _
    rw [half_join,ih,List.flatten_cons]

@[simp] theorem next_flat (ws : Blocks) : (next ws).flatten = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((half w).1::(half w).2::(next ws)).flatten = _
    rw [List.flatten_cons,List.flatten_cons,ih,← List.append_assoc,half_join,List.flatten_cons]

@[simp] theorem next_len (ws : Blocks) : (next ws).length = 2*ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((half w).1::(half w).2::(next ws)).length = _
    simp only [List.length_cons]; omega

theorem fair_divide (h : equal ws (2*m)) (hg : Grouped V ws) : Fair V (divide ws) := by
  refine ⟨?_,by rw [divide_items]; exact hg.1,by rw [divide_items]; exact hg.2⟩
  intro p hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact (h.half hv).1.trans (h.half hv).2.symm

theorem bound_side {p : Pair} (hp : Split V p) (hr : Response p l) (S : Verts) :
    side V S ≤ side p.1.toFinset S + side p.2.toFinset S + cost l S := by
  have hh := hr.gap hp S
  have hj := hp.length
  have hs := hp.same
  have ha := count_sub p.1.toFinset S
  have hb := count_sub p.2.toFinset S
  have hv := count_sub V S
  have he : count V S = count p.1.toFinset S + count p.2.toFinset S := by
    rw [← count_union hp.disjoint,← List.toFinset_append,hp.all]
  rw [List.toFinset_card_of_nodup (List.nodup_append.mp hp.nodup).1] at ha
  rw [List.toFinset_card_of_nodup (List.nodup_append.mp hp.nodup).2.1] at hb
  unfold side; omega

theorem bound_total (hw : ws.flatten.Nodup)
    (h : equal ws (2*m)) (hr : List.Forall₂ Response (divide ws) ms) (S : Verts) :
    total ws S ≤ total (next ws) S + cost ms.flatten S := by
  induction ws generalizing ms with
  | nil => simp [total]
  | cons w ws ih =>
    obtain ⟨hn,ht,_⟩ := List.nodup_append.mp (show (w++ws.flatten).Nodup from hw)
    obtain ⟨hl,hh⟩ := h.half List.mem_cons_self
    have hs : Split w.toFinset (half w) :=
      ⟨hl.trans hh.symm,by rw [half_join]; exact hn,by rw [half_join]⟩
    change List.Forall₂ Response (half w :: divide ws) ms at hr
    cases hr with
    | @cons _ l _ r hf hr =>
      have ha := bound_side hs hf S
      specialize ih ht (fun _ hv => h _ (List.mem_cons_of_mem _ hv)) hr
      change side w.toFinset S+total ws S ≤
        side (half w).1.toFinset S+(side (half w).2.toFinset S+total (next ws) S)+
        cost (l++r.flatten) S
      rw [cost_append]; omega

end WM.Route.Game
