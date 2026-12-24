import WeightedMatching.Game.Arena

/-! Parallel copies of the game. Each block carries its own transcript
and the paths realizing its nonvirtual matches. -/
namespace WM.Route.Game
open Greedy (Pair Request Requests)
open Finset

abbrev Blocks := List (List ℕ)
abbrev Frame := List ℕ × State × List Shipment
abbrev Frames := List Frame
abbrev Query := Frame × Message
abbrev Queries := List Query

def seed (ws : Blocks) : Frames := ws.map (fun w => (w,blank,[]))
def collect (F : Finder) (x : Env) (fs : Frames) : Queries :=
  fs.map fun f => (f,request F (x,f.1,f.2.1))
def tasks (qs : Queries) := qs.map fun q => q.2.1
def reply (x : Env) (q : Query) (r : Request) : Frame :=
  (q.1.1,respond ((x,q.1.2.1),q.2,complete r),r.2++q.1.2.2)
def process (x : Env) (qs : Queries) (r : Requests) : Frames :=
  (qs.zip r).map fun a => reply x a.1 a.2
def paper (fs : Frames) := fs.flatMap fun f => f.2.1.1
def trails (fs : Frames) := fs.flatMap fun f => f.2.2
def blocks (fs : Frames) := fs.map Prod.fst
def total (ws : Blocks) (S : Verts) := (ws.map fun w => side w.toFinset S).sum

def PartnersOK (x : Env) (b : ℕ) (ws : Blocks) :=
  ∀ w ∈ ws, Site (bits x) (lg x) w ∧ w.length ≤ b
def FrameOK (x : Env) (b z i : ℕ) (f : Frame) :=
  Ready x f.1 i f.2.1 ∧ f.1.length ≤ b ∧ (z = 0 → f.2.1.1 = realized f.2.2)
def Asked (x : Env) (b z i : ℕ) (q : Query) :=
  FrameOK x b z i q.1 ∧ Action x q.1.1 i q.1.2.1 q.2
def Grouped (V : Verts) (ws : Blocks) := ws.flatten.Nodup ∧ ws.flatten.toFinset ⊆ V

structure Batch (a : Arena) (x : Env) (b i : ℕ) (ws : Blocks) (fs : Frames) (z : List ℕ) : Prop where
  same : blocks fs = ws
  ready : ∀ f ∈ fs, FrameOK x b a.2.2 i f
  small : flag a ws.flatten.toFinset i z
  cost : ∀ S, Game.cost (paper fs) S ≤ i*charge a z S
  paths : ∀ s ∈ trails fs, Walk (net a) (startOf s).1 (steps s) (endOf s).1 ∧
    (steps s).length ≤ pathLen a
  load : ∀ e, crossing (joined (trails fs)) e ≤ i*congestion a

variable {x : Env} {a : Arena} {b i z : ℕ} {ws : Blocks} {fs : Frames} {V : Verts}
  {qs : Queries} {F : Finder} {w : List ℕ} {r : Requests}

@[simp] theorem blocks_seed (ws : Blocks) : blocks (seed ws) = ws := by
  simp [blocks,seed,Function.comp_def]

theorem start (a : Arena) (h : PartnersOK x b ws) : Batch a x b 0 ws (seed ws) [] := by
  refine ⟨blocks_seed _,?_,by simp [flag],by simp [paper,seed,cost,blank],
    by simp [trails,seed],by simp [trails,seed,joined,crossing]⟩
  intro f hf
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
  exact ⟨⟨(h u hu).1,initial_state _ _⟩,(h u hu).2,fun _ => rfl⟩

theorem orders (h : ∀ q ∈ qs, Asked x b z i q) :
    (Greedy.items (tasks qs)).Perm (blocks (qs.map Prod.fst)).flatten := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    have hs := (h q List.mem_cons_self).2.legal.1
    have ht := (h q List.mem_cons_self).1.1.1
    exact (List.perm_of_nodup_nodup_toFinset_eq hs.nodup ht.nodup hs.all).append
      (ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))

theorem fair (h : ∀ q ∈ qs, Asked x b z i q) (hs : blocks (qs.map Prod.fst) = ws)
    (hg : Grouped V ws) :
    Fair V (tasks qs) ∧ (Greedy.items (tasks qs)).toFinset = ws.flatten.toFinset := by
  have hp := orders h
  rw [hs] at hp
  have ht := List.toFinset_eq_of_perm _ _ hp
  refine ⟨⟨?_,hp.nodup_iff.mpr hg.1,ht ▸ hg.2⟩,ht⟩
  intro p hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  exact (h _ hq).2.legal.1.same

theorem paper_cost (x : Env) (h : List.Forall₂ (fun q r => Greedy.Fills q.2.1 r) qs r)
    (S : Verts) :
    cost (paper (process x qs r)) S =
      cost (answers r).flatten S + cost (paper (qs.map Prod.fst)) S := by
  induction h with
  | nil => rfl
  | @cons q t qs r _ _ ih =>
    change cost ((complete t ++ q.1.2.1.1) ++ paper (process x qs r)) S =
      cost (complete t ++ (answers r).flatten) S + cost (q.1.2.1.1 ++ paper (qs.map Prod.fst)) S
    simp only [cost_append,ih]; omega

theorem trails_perm (x : Env) (h : List.Forall₂ (fun q r => Greedy.Fills q.2.1 r) qs r) :
    (trails (process x qs r)).Perm (Greedy.logs r ++ trails (qs.map Prod.fst)) := by
  induction h with
  | nil => exact .nil
  | @cons q t qs r _ _ ih =>
    change ((t.2 ++ q.1.2.2) ++ trails (process x qs r)).Perm
      ((t.2 ++ Greedy.logs r) ++ (q.1.2.2 ++ trails (qs.map Prod.fst)))
    rw [List.append_assoc,List.append_assoc]
    exact List.Perm.append_left _ ((List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc _ _ _))

theorem traffic {u v : List Shipment} (h : u.Perm v) (e : Edge) :
    crossing (joined u) e = crossing (joined v) e :=
  ((h.flatMap (f := steps) (g := steps) fun _ _ => List.Perm.refl _).filter _).length_eq

theorem finish (h : Batch a x b (rounds x) ws fs w) (S : Verts) :
    total ws S ≤ 4*rate x*(rounds x*charge a w S) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (h.cost S))
  rw [← h.same]
  have hf := h.ready
  clear h
  induction fs with
  | nil => simp [total,blocks,paper,cost]
  | cons f fs ih =>
    have hh := (hf f List.mem_cons_self).1
    have he := hh.2.finished hh.1.log le_rfl S
    change side f.1.toFinset S + total (blocks fs) S ≤
      4*rate x*cost (f.2.1.1 ++ paper fs) S
    rw [cost_append,mul_add]
    exact Nat.add_le_add he (ih fun _ hm => hf _ (List.mem_cons_of_mem _ hm))

end WM.Route.Game
