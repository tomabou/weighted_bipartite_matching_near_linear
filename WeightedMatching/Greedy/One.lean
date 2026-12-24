import WeightedMatching.Greedy.Request

namespace WM.Route.Greedy
open Machine Trie Cut Finset

abbrev Stage := (ℕ × ℕ × ℕ) × List Edge
def settings (a : Stage) := make a.1.1 a.1.2.1 1 true a.2
def problem (a : Stage) (x : Settings) (r : Request) : Input :=
  (x,a.1.2.2 + 2*a.2.length,tokens r.1.1,goals a.1.1 r.1.2)
def trim (x : Settings) (s : State) (r : Request) : Request :=
  (((lost s).map Prod.fst,unused x s r.1.2),sent s ++ r.2)
def offer (a : Stage) (r : Request) : Report :=
  let x := settings a
  let s := solve (problem a x r)
  (trim x s r,x,s)
def spare (q : Report) (e : Edge) := decide (units q.2.1 (flow q.2.2) e = capacity q.2.1)
def update (l : List Edge) (q : Report) := l.filter (spare q)

variable {x : Settings} {V : Verts} {E F : Edges} {s : State} {l : List Edge}
  {i v n H z : ℕ} {r : Request} {q : Report} {p : List Shipment}

theorem fills (g : Layout x V E) (hr : Legal V r)
    (h : Ok x V E (tokens r.1.1) (goals (bits x) r.1.2) s) (he : todo s = []) :
    Fills r.1 ((trim x s r).1,sent s) := by
  have hh := h.supply.map Prod.fst
  rw [he,List.nil_append,List.map_append,tokens] at hh
  rw [show ((r.1.1.map fun v => (v,v)).map Prod.fst) = r.1.1 by simp [Function.comp_def]] at hh
  exact ⟨hh,goals_correct g hr.right (List.nodup_append.mp hr.nodup).2.1 h⟩

theorem trim_offer (g : Layout x V E) (hr : Legal V r)
    (h : Ok x V E (tokens r.1.1) (goals (bits x) r.1.2) s) (he : todo s = [])
    (hm : erase x) (hh : height x = H) :
    Offered V E H r (trim x s r,x,s) := by
  have hf := fills g hr h he
  refine ⟨fills_legal hr hf,hf,rfl,g,h,hm,hh,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact high0 h ha
  · intro v hv
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hv
    exact low0 h (hr.right v ha) (fun he => by simp [he] at hb)

theorem offered (g : Graph n V l) (hr : Legal V r) (hs : V.card ≤ z) (H : ℕ) :
    Offered V l.toFinset H r (offer ((n,H,z),l) r) := by
  have hh := g.layout (C := 1) (by decide) H true
  have hp := solved hh hr.tokens (g.budget (goals n r.1.2) hs)
  exact trim_offer hh hr hp.1 hp.2 rfl rfl

theorem Offered.single (h : Offered V E H r q) : Single E H (sent q.2.2) := by
  refine ⟨?_,(h.ok.actions.erased h.layout h.erase).1⟩
  intro a ha
  obtain ⟨hw,hl⟩ := (h.ok.actions.entries _ ha).2.2
  exact ⟨hw,hl.trans h.limit.le⟩

theorem Offered.update_eq (h : Offered V l.toFinset H r q) :
    (update l q).toFinset = l.toFinset \ (channels (sent q.2.2)).toFinset := by
  ext e
  simp only [update,List.mem_toFinset,List.mem_filter,mem_sdiff,spare,decide_eq_true_eq]
  exact and_congr_right fun he => (h.ok.actions.erased h.layout h.erase).2 _ (List.mem_toFinset.mpr he)

end WM.Route.Greedy
