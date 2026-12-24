import WeightedMatching.Pricing.ReduceCode

/-! Pricing on an expanding subgraph whose vertex masses may be large.
The zero-tolerance embedding is run on copies. Each vertex takes the
median of the prices of its copies. -/
namespace WM.Pricing
open Scale Trie
open Route (Verts Shipment Token)
open Route.Game (Env bits lg rounds)
open Route.Cut (Mass volume Expands)
open Route.Transfer (Plan config points vertices Roll Trace)
noncomputable section

abbrev Bridge := (Env × Plan) × T ℝ
def album (x : Env) (p : Plan) := (Route.Transfer.start (x,p)).2
def chargedPaths (x : Env) (q : T ℝ) (s : Trace) :=
  routeList Prod.snd (bits x) q s.2.2
def request (i : Bridge) (s : Trace) : Task :=
  (i.1.1,(album i.1.1 i.1.2).2,chargedPaths i.1.1 i.2 s)
def restore (g : ℕ) (i : Bridge) (s : Trace) :=
  reduce (bits i.1.1) (album i.1.1 i.1.2) (low g (g+2) (request i s)) (points i.1.2)
def bridge (g : ℕ) (i : Bridge) :=
  (Route.Transfer.top (Route.Game.strategy g) i.1).elim (restore g i) (fun _ => .empty)

def highLoss (x : Env) (g C : ℕ) := lowLoss x (g+2)*(rounds x*C)
def Accurate (n : ℕ) (V : Verts) (E : Route.Edges) (m : Mass) (q p : T ℝ) (A : ℕ) :=
  ∀ y t, 0 ≤ t → ∃ a, weightError V m t (price n p) y a ≤ (A:ℝ)*residual n q E t y

structure High (x : Env) (p : Plan) (g : ℕ) (E : Route.Edges) (m : Mass) : Prop where
  valid : Route.Transfer.Valid x p E m g (lg x)
  play : Play x g
  exact : Route.Transfer.tolerance p = 0
  expansion : ∃ b < Route.Transfer.bound p, Expands (vertices p) E m b

variable {x : Env} {p : Plan} {g : ℕ} {E : Route.Edges} {m : Mass} {s : Trace}
namespace High
variable (h : High x p g E m)
include h

theorem success : ∃ s : Trace,
    Route.Transfer.top (Route.Game.strategy g) (x,p) = .inl s ∧
    Route.Transfer.result x p E m (.inl s) := by
  have hh := (Route.Transfer.top_repair h.valid).1
  rw [Machine.Code.value] at hh
  cases he : Route.Transfer.top (Route.Game.strategy g) (x,p) with
  | inl s => exact ⟨s,rfl,he ▸ hh⟩
  | inr u =>
    rw [he] at hh
    obtain ⟨b,hb,hx⟩ := h.expansion
    exact (Route.Transfer.Failure.impossible (u := u) (d := p) hh hb hx).elim

theorem copy : CopyData (bits x) (lg x) (album x p) m (points p) := by
  refine ⟨h.valid.roll,?_,h.valid.setup.nodup⟩
  rw [h.valid.index]
  exact fun _ hv => h.valid.setup.layout.vertex _ (List.mem_toFinset.mpr hv)

theorem low_input (q : T ℝ) (hs : Route.Transfer.result x p E m (.inl s)) :
    Low x (album x p).2 (chargedPaths x q s) := by
  obtain ⟨hh,he⟩ := h.valid.exact hs h.exact
  refine ⟨h.valid.roll.proper,?_,?_⟩
  · rw [chargedPaths,route_copies]; exact hh
  · rw [chargedPaths,route_copies]; exact he

theorem correct (q : T ℝ) (hs : Route.Transfer.result x p E m (.inl s)) :
    Accurate (bits x) (vertices p) E m q (restore g ((x,p),q) s)
      (highLoss x g (Route.capacity (config p))) := by
  intro y t ht
  have hr := (h.valid.success hs).1
  let z := y ∘ Route.Transfer.owner (album x p).1
  have hm : ∀ a ∈ Route.Transfer.ends s.2.2, z a.2 = y a.1 :=
    fun _ ha => congrArg y (owns (hr.inside _ (List.mem_append_right _ ha)))
  have hb := route_bound hr.routes Prod.snd (bits x) q ht y z fun a ha =>
    ⟨hm _ (List.mem_append_left _ (List.mem_map_of_mem ha)),
      hm _ (List.mem_append_right _ (List.mem_map_of_mem ha))⟩
  have hc := (expander_price h.play (h.low_input q hs)).1
  rw [Machine.Code.value] at hc
  obtain ⟨a,ha⟩ := hc z t ht
  refine ⟨a,(h.copy.total (low g (g+2) (request ((x,p),q) s)) ht y a).trans (ha.trans ?_)⟩
  rw [highLoss,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
end High
end
end WM.Pricing
