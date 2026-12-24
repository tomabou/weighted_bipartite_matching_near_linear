import WeightedMatching.Game.Processing

namespace WM.Route.Game.P
open Machine Machine.Code
open Greedy (Request Requests)
noncomputable section
variable {F : Finder} {p : Code ℝ F} {x : Env} {a : Arena} {b z i c : ℕ}
  {q : Query} {r : Request} {fs : Frames} {qs : Queries} {rs : Requests}

def seed : Code ℝ Game.seed := arg.map (arg.snd.pair (blank.pair (atom .nil)))
def collect (p : Code ℝ F) : Code ℝ (fun t : Env × Frames => Game.collect F t.1 t.2) :=
  arg.snd.map (arg.snd.pair
    ((arg.fst.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq (request p)))
def tasks : Code ℝ Game.tasks := arg.map arg.snd.snd.fst
def realized : Code ℝ Game.realized := arg.map (arg.snd.fst.fst.pair arg.snd.snd.fst.fst)
def complete : Code ℝ Game.complete := (arg.fst.seq zip).append (arg.snd.seq realized)
def leftover : Code ℝ Greedy.all :=
  arg.flatMap (arg.snd.fst.fst.append arg.snd.fst.snd)

def reply : Code ℝ (fun y : Env × Query × Request => Game.reply y.1 y.2.1 y.2.2) :=
  arg.snd.fst.fst.fst.pair
    ((((arg.fst.pair arg.snd.fst.fst.snd.fst).pair
      (arg.snd.fst.snd.pair (arg.snd.snd.seq complete))).seq respond).pair
       (arg.snd.snd.snd.append arg.snd.fst.fst.snd.snd))

def process : Code ℝ (fun y : Env × Queries × Requests => Game.process y.1 y.2.1 y.2.2) :=
  (arg.snd.seq zip).map ((arg.fst.fst.pair arg.snd).seq reply)

theorem seed_time (ws : Blocks) : seed.time ws ≤ 55*ws.length+7 := by
  apply le_trans (map_le _ _ _ 12 ?_)
  · scalar_time; omega
  · intros; unfold blank; scalar_time; omega

theorem tasks_time (qs : Queries) : tasks.time qs ≤ 50*qs.length+7 := by
  apply le_trans (map_le _ _ _ 7 (by intros; scalar_time; omega))
  scalar_time; omega

theorem realized_time (s : List Shipment) : realized.time s ≤ 63*s.length+7 := by
  apply le_trans (map_le _ _ _ 20 (by intros; scalar_time; omega))
  scalar_time; omega

theorem complete_time (t : Request) :
    complete.time t ≤ 130*t.1.1.length+63*t.2.length+44 := by
  have : zip.time (W := ℝ) t.1 ≤ 90*t.1.1.length+20 := zip_time _ _
  have := realized_time t.2
  apply le_trans (append_le _ _ _)
  scalar_time; rw [List.length_zip]; omega

theorem leftover_time (r : Requests) :
    leftover.time r ≤ 70*r.length+76*(Greedy.all r).length+7 := by
  apply le_trans (flatMap_pay _ _ _ 20 38 ?_)
  · scalar_time; change 1+70*r.length+6+76*(Greedy.all r).length ≤ _; omega
  · intro t _
    apply le_trans (append_le _ _ _)
    scalar_time; rw [List.length_append]; omega

theorem reply_time (h : ValidReply x b z i (q,r)) :
    reply.time (x,q,r) ≤ 180+(1000*(bits x+1)+200)*q.1.1.length := by
  have ht := (h.1.2.tell h.1.1.1 h.respond).2
  have hl := h.1.2.legal.1.length
  rw [h.1.1.1.1.card] at hl
  have hm := (Greedy.lengths h.2.1).1
  have hc := complete_time r
  have ha := append_le (W := ℝ) arg.snd.snd.snd arg.snd.fst.fst.snd.snd (x,q,r)
  simp only [arg,fst,snd,time_atom,WM.Machine.Op.steps,time_seq] at ha
  unfold reply; scalar_time
  have hl' : q.2.1.1.length ≤ q.1.1.length := (Nat.le_add_right _ _).trans hl.le
  have hm' : r.1.1.length+r.2.length ≤ q.1.1.length := hm.le.trans hl'
  clear hm hl hl'; ring_nf at *; omega

theorem process_time (h : ∀ q ∈ qs, Asked x b z i q)
    (hr : List.Forall₂ (fun q t => Greedy.Fills q.2.1 t) qs rs) (hd : Greedy.demand rs ≤ z) :
    process.time (x,qs,rs) ≤ 400*qs.length+35+
      (1000*(bits x+1)+200)*(blocks (qs.map Prod.fst)).flatten.length := by
  let s := fun y : Query × Request => y.1.1.1
  have he : (qs.zip rs).flatMap s = (blocks (qs.map Prod.fst)).flatten := by
    have ht := congrArg (List.map (fun q : Query => q.1.1)) (List.map_fst_zip hr.length_eq.le)
    rw [List.flatMap_def,blocks,List.map_map]
    rw [List.map_map] at ht
    exact congrArg List.flatten ht
  apply le_trans (map_charge _ _ _ s 200 (1000*(bits x+1)+200) ?_)
  · have := zip_time (W := ℝ) qs rs
    scalar_time; rw [he,List.length_zip]; omega
  · intro y hy
    rcases y with ⟨q,t⟩; have := reply_time (zipped h hr hd (q,t) hy)
    scalar_time; dsimp only [s]; omega

theorem collect_spec (h : Finds p x b c) (hi : i < rounds x)
    (hf : ∀ f ∈ fs, FrameOK x b z i f) :
    (∀ q ∈ Game.collect F x fs, Asked x b z i q) ∧
    (collect p).time (x,fs) ≤ 70*fs.length+9+price x c*(blocks fs).flatten.length := by
  constructor
  · intro q hq
    obtain ⟨f,hm,rfl⟩ := List.mem_map.mp hq
    exact ⟨hf f hm,(h.ask (hf f hm).1 (hf f hm).2.1 hi).1⟩
  · apply le_trans (map_charge _ _ _ Prod.fst 27 (price x c) ?_)
    · rw [List.flatMap_def]
      unfold blocks; scalar_time; omega
    · intro f hm
      have := (h.ask (hf f hm).1 (hf f hm).2.1 hi).2
      scalar_time; omega

end
end WM.Route.Game.P
