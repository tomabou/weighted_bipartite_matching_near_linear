import WeightedMatching.Pricing.Bridge
namespace WM.Pricing
open Machine Machine.Code Trie
open Route.Game (Env bits rounds)
open Route.Cut (Mass volume)
open Route.Transfer (Plan vertices points config Trace)
noncomputable section
def bridgeRate (x : Env) (p : Plan) (g : ℕ) :=
  2*Route.Transfer.price x p (Route.Game.complexity g x) +
  2*lowRate x g (g+2)+150*rounds x+300*(bits x+1)*rounds x*Route.height (config p)+15000*(bits x+1)
namespace P
def album : Code ℝ (fun i : Env × Plan => Pricing.album i.1 i.2) := Route.Transfer.P.start.snd
def request : Code ℝ (fun a : Bridge × Trace => Pricing.request a.1 a.2) :=
  arg.fst.fst.fst.pair ((arg.fst.fst.seq album).snd.pair
    (((arg.fst.fst.fst.fst.fst.pair arg.fst.snd).pair arg.snd.snd.snd).seq (routeList arg.snd)))
def restore (g : ℕ) : Code ℝ (fun a : Bridge × Trace => Pricing.restore g a.1 a.2) :=
  ((arg.fst.fst.fst.fst.fst.pair (request.seq (low g (g+2)))).pair
    ((arg.fst.fst.seq album).pair arg.fst.fst.snd.snd.snd.snd)).seq reduce
def bridge (g : ℕ) : Code ℝ (Pricing.bridge g) :=
  caseSum (arg.fst.seq (Route.Transfer.P.top (Route.Game.P.strategy g))) (restore g) (atom .empty)
end P

variable {x : Env} {p : Plan} {g : ℕ} {E : Route.Edges} {m : Mass} {s : Trace}
namespace High
variable (h : High x p g E m)
include h

theorem album_time :
    P.album.time (x,p) ≤ 1300*(bits x+1)*(volume m (vertices p)+1)+2 := by
  have ht := Route.Transfer.P.start_time h.valid.setup x
  rw [← h.valid.index] at ht
  rw [P.album,snd,time_seq,time_atom]; simp only [WM.Machine.Op.steps]; omega

theorem task_time (q : T ℝ) (hs : Route.Transfer.result x p E m (.inl s)) :
    P.request.time (((x,p),q),s) ≤
      1300*(bits x+1)*(volume m (vertices p)+1)+100 +
      (150*rounds x+300*(bits x+1)*rounds x*Route.height (config p))*volume m (vertices p) := by
  have hr := (h.valid.success hs).1
  have ht := P.routeList_time (f := arg.snd) (by intro; scalar_time; decide)
    (bits x,q) s.2.2
  have := hr.length
  have := Nat.mul_le_mul_left (300*(bits x+1)) hr.mass
  have := h.album_time
  unfold P.request; scalar_time; simp only [arg,snd] at ht
  unfold bits at *; ring_nf at *; omega

theorem restore_time (q : T ℝ) (hs : Route.Transfer.result x p E m (.inl s)) :
    (P.restore g).time (((x,p),q),s) ≤
      (2*lowRate x g (g+2)+150*rounds x+300*(bits x+1)*rounds x*Route.height (config p)+
        14000*(bits x+1))*volume m (vertices p) := by
  have ht : (P.low g (g+2)).time (request ((x,p),q) s) ≤
      lowRate x g (g+2)*(2*volume m (vertices p)) :=
    (expander_price h.play (h.low_input q hs)).2.trans
      (Nat.mul_le_mul_left _ h.valid.roll.size.le)
  have hu := P.reduce_time h.copy (low g (g+2) (request ((x,p),q) s))
  rw [h.copy.roster.size] at hu
  have hv := h.valid.setup.length_le
  have := Nat.mul_le_mul_left (bits x+1) hv
  have := Nat.le_mul_of_pos_right (bits x+1) h.valid.pos
  have := h.task_time q hs
  have := h.album_time
  have := h.valid.pos
  rw [P.restore,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left hu _) _)
  scalar_time; unfold bits vertices at *; ring_nf at *; omega

theorem solve (q : T ℝ) :
    Accurate (bits x) (vertices p) E m q (bridge g ((x,p),q))
      (highLoss x g (Route.capacity (config p))) ∧
    (P.bridge g).time ((x,p),q) ≤ bridgeRate x p g*volume m (vertices p) := by
  obtain ⟨s,he,hs⟩ := h.success
  have ht := h.restore_time q hs
  have hu : (Route.Transfer.P.top (Route.Game.P.strategy g)).time (x,p) ≤
      Route.Transfer.price x p (Route.Game.complexity g x)*(volume m (vertices p)+1) :=
    (Route.Transfer.top_repair h.valid).2
  have := Nat.le_mul_of_pos_right (Route.Transfer.price x p (Route.Game.complexity g x)) h.valid.pos
  have := h.valid.pos
  unfold bridge P.bridge; rw [time_caseSum]; dsimp only; rw [he]
  refine ⟨h.correct q hs,?_⟩
  simp only [Sum.elim]; scalar_time; unfold bridgeRate; ring_nf at *; omega
end High
end
end WM.Pricing
