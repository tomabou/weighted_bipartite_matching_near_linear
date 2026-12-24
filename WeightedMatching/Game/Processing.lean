import WeightedMatching.Game.Frames

namespace WM.Route.Game
open Greedy (Pair Request Requests)

variable {a : Arena} {x : Env} {b z i : ℕ} {qs : Queries} {r : Requests} {q : Query}
  {t : Request} {w : List ℕ} {ws : Blocks}

def ValidReply (x : Env) (b z i : ℕ) (y : Query × Request) :=
  Asked x b z i y.1 ∧ Greedy.Fills y.1.2.1 y.2 ∧ (z = 0 → Greedy.pending y.2 = 0)

theorem ValidReply.respond (h : ValidReply x b z i (q,t)) :
    Response q.2.1 (complete t) := response_complete h.2.1 h.1.2.legal.1.same

theorem ValidReply.ready (h : ValidReply x b z i (q,t)) : FrameOK x b z (i+1) (reply x q t) := by
  have hr := (h.1.2.tell h.1.1.1 h.respond).1
  refine ⟨hr,h.1.1.2.1,?_⟩
  intro hz
  have he : t.1.1 = [] := List.length_eq_zero_iff.mp (h.2.2 hz)
  change complete t ++ q.1.2.1.1 = realized (t.2++q.1.2.2)
  rw [h.1.1.2.2 hz,complete,virtual,he,List.zip_nil_left,List.nil_append]
  exact (List.map_append).symm

theorem zipped (h : ∀ q ∈ qs, Asked x b z i q)
    (hr : List.Forall₂ (fun q r => Greedy.Fills q.2.1 r) qs r) (hd : Greedy.demand r ≤ z) :
    ∀ y ∈ qs.zip r, ValidReply x b z i y := by
  induction hr with
  | nil => simp
  | @cons q t qs r hf _ ih =>
    rw [List.zip_cons_cons]
    rw [Greedy.demand,List.map_cons,List.sum_cons] at hd
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨h _ List.mem_cons_self,hf,by dsimp; omega⟩
    · exact ih (fun _ hh => h _ (List.mem_cons_of_mem _ hh)) (by unfold Greedy.demand; omega) y hy

theorem process_blocks (x : Env) (h : qs.length = r.length) :
    blocks (process x qs r) = blocks (qs.map Prod.fst) := by
  have ht := congrArg (List.map (fun q : Query => q.1.1)) (List.map_fst_zip h.le)
  simp only [blocks,process,List.map_map] at ht ⊢
  exact ht

theorem batch_process (hb : Batch a x b i ws (qs.map Prod.fst) w)
    (hq : ∀ q ∈ qs, Asked x b a.2.2 i q)
    (hg : Grouped (verts a) ws)
    (hr : Filled a (tasks qs) r) :
    Batch a x b (i+1) ws (process x qs r) (Greedy.all r ++ w) := by
  have ht := List.forall₂_map_left_iff.mp hr.served.2.1
  have hp := trails_perm x ht
  refine ⟨(process_blocks x ht.length_eq).trans hb.same,?_,
    hb.small.add (hr.flag (by rw [(fair hq hb.same hg).2])),?_,?_,?_⟩
  · intro f hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
    exact (zipped hq ht hr.few y hy).ready
  · intro S
    rw [paper_cost _ ht,add_comm i,add_mul,one_mul]
    obtain ⟨hl,hh⟩ := charge_add a w (Greedy.all r) S
    exact Nat.add_le_add ((hr.total S).trans hl) ((hb.cost S).trans (Nat.mul_le_mul_left _ hh))
  · intro s hs
    rcases List.mem_append.mp (hp.mem_iff.mp hs) with hm|hm
    · exact hr.served.2.2.1 _ hm
    · exact hb.paths _ hm
  · intro e
    rw [traffic hp,joined,List.flatMap_append,crossing_append,add_comm i,add_mul,one_mul]
    exact Nat.add_le_add (hr.served.2.2.2 _) (hb.load _)

end WM.Route.Game
