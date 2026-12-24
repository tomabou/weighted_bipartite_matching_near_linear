import WeightedMatching.Transfer.Link
namespace WM.Route.Transfer
open Game (Finder Active Action Split Message)
open Cut

abbrev Trace := Game.State × Source × List Shipment
abbrev Running := Trace ⊕ List ℕ
abbrev Params := Game.Env × Plan
abbrev Instance := Params × Roll
def freeStart : Trace := (Game.blank,[],[])

def add (x : Game.Env) (s : Trace) (b : Message) (q : Delivery) : Trace :=
  (Game.respond ((x,s.1),b,matching q),missing q++s.2.1,q.2.2++s.2.2)

def runRound (d : Plan) (f : Book) (b : Message) :=
  search d (assign f b.1.1) (assign f b.1.2)

def respond (a : Instance) (s : Trace) (b : Message) : Running :=
  (runRound a.1.2 a.2.1 b).elim (fun q => .inl (add a.1.1 s b q)) Sum.inr

def turn (F : Finder) (a : Instance) (s : Running) :=
  s.elim (fun r => respond a r (Game.request F (a.1.1,a.2.2,r.1))) Sum.inr

def play (F : Finder) (a : Instance) : Running :=
  (turn F a)^[Game.rounds a.1.1] (.inl freeStart)

def start (a : Params) : Instance :=
  (a,copies (bits (config a.2)) a.2.2.2.1 (points a.2))

def top (F : Finder) (a : Params) := play F (start a)

structure Record (d : Plan) (E : Edges) (m : Mass) (r : Roll) (i : ℕ) (s : Trace) : Prop where
  inside : ∀ t ∈ s.2.1++ends s.2.2, marked r t
  degree : ∀ v ∈ vertices d, freq s.2.1 v + freq (ends s.2.2) v = i*(2*m v)
  lost : s.2.1.length ≤ i*(2*tolerance d)
  length : s.2.2.length ≤ i*volume m (vertices d)
  routes : Routes E s.2.2 (i*capacity (config d))
  mass : Route.mass s.2.2 ≤ i*(height (config d)*volume m (vertices d))
  cost : ∀ S, Game.cost s.1.1 (image r S) ≤
    Game.cost (Game.realized s.2.2) S + volume (freq s.2.1) S
  exact : tolerance d = 0 → s.1.1 = real s.2.2

def Meets (x : Game.Env) (d : Plan) (E : Edges) (m : Mass) (r : Roll)
    (i : ℕ) (s : Running) :=
  s.elim (fun t => Active x r.2.toFinset i t.1 ∧ Record d E m r i t) (Failure d E m)

variable {x : Game.Env} {d : Plan} {E : Edges} {m : Mass} {k n i : ℕ} {r : Roll}
  {p : Greedy.Pair} {b : Message} {s : Trace} {q : Delivery} {l y : List Shipment}

theorem append_routes {a c : ℕ} (h : Routes E l a) (ht : Routes E y c) :
    Routes E (l++y) (a+c) := by
  refine ⟨fun v hv => (List.mem_append.mp hv).elim (h.walk _) (ht.walk _),fun e => ?_⟩
  rw [joined,List.flatMap_append,crossing_append]
  exact Nat.add_le_add (h.load _) (ht.load _)

theorem ends_perm (l y : List Shipment) : (ends (l++y)).Perm (ends l ++ ends y) := by
  simp only [ends,List.map_append,List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

theorem initial (x : Game.Env) (d : Plan) (E : Edges) (m : Mass) (r : Roll) :
    Meets x d E m r 0 (.inl freeStart) := by
  refine ⟨Game.initial_state _ _,?_⟩
  constructor <;> simp [freeStart,Game.blank,ends,freq,Trie.segment,mass,
    Game.cost,real]
  exact ⟨by simp,by simp [joined,crossing]⟩

theorem Record.step (h : Record d E m r i s) (hr : Roster (vertices d) m n k r)
    (hs : Split r.2.toFinset b.1)
    (hq : Sent d E (assign r.1 b.1.1) (assign r.1 b.1.2) q) (x : Game.Env) :
    Record d E m r (i+1) (add x s b q) := by
  have hp := hq.whole hr hs
  have he := hq.equal hs
  have hl := hq.left.length_eq
  rw [List.length_append,List.length_map,(hr.halves hs).1] at hl
  have hu : (missing q).length ≤ 2*tolerance d := by
    have := hq.lost; rw [missing,List.length_append]; omega
  constructor
  · intro t ht
    simp only [add,List.mem_append,(ends_perm _ _).mem_iff] at ht
    rcases ht with (ha|ha)|ha|ha
    · exact hp.mem_iff.mp (List.mem_append_left _ ha)
    · exact h.inside _ (List.mem_append_left _ ha)
    · exact hp.mem_iff.mp (List.mem_append_right _ ha)
    · exact h.inside _ (List.mem_append_right _ ha)
  · intro v hv
    have ht := hr.times v hv
    rw [← freq_perm hp,freq_append] at ht
    have := h.degree v hv
    dsimp only [add]
    rw [freq_append,freq_perm (ends_perm _ _),freq_append,Nat.succ_mul]
    omega
  · dsimp only [add]; rw [List.length_append,add_comm i,add_mul,one_mul]
    exact Nat.add_le_add hu h.lost
  · dsimp only [add]; rw [List.length_append,add_comm i,add_mul,one_mul]
    exact Nat.add_le_add (by omega) h.length
  · rw [add_comm i,add_mul,one_mul]
    exact append_routes hq.routes h.routes
  · have ht := hq.size
    rw [(hr.halves hs).1] at ht
    rw [add_comm i,add_mul,one_mul]
    change Route.mass (q.2.2++s.2.2) ≤ _
    rw [Route.mass,List.map_append,List.sum_append]
    exact Nat.add_le_add ht h.mass
  · intro S
    have ht := hq.cost hr hs S
    have hh := h.cost S
    change Game.cost (matching q ++ s.1.1) _ ≤ Game.cost (Game.realized (q.2.2++s.2.2)) S +
      volume (freq (missing q++s.2.1)) S
    rw [Game.cost_append,Game.realized,List.map_append,Game.cost_append,← Game.realized,
      ← Game.realized,volume]
    simp only [freq_append,Finset.sum_add_distrib]; unfold volume at ht hh; omega
  · intro hz
    have hn : q.1 = [] := List.length_eq_zero_iff.mp (by rw [hz] at hu; rw [missing,List.length_append] at hu; omega)
    change matching q ++ s.1.1 = real (q.2.2++s.2.2)
    simp [matching,ids,hn,h.exact hz,real]

end WM.Route.Transfer
