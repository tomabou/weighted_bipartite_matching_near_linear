import WeightedMatching.Refine.Programs

/-! A dynamic unit partition. Each point represents an arbitrary
nonempty group of original atoms. Two distinct measures are used for
choosing the implementation's small side and the exported small side. -/
namespace WM.Route.Block
open Cut Finset Refine Trie
open Repair (Rule bitsOf logOf quality ratio)
abbrev Packet := Panel.Part × Tally.Bag
abbrev Board := ℕ × Labels × T Packet
abbrev Param := Rule × ℕ

structure Setup where
  p : Rule
  g : ℕ
  d : ℕ
  θ : ℕ
  ok : Shard.Rules p g d θ
namespace Setup
def n (a : Setup) := bitsOf a.p
def b (a : Setup) := logOf a.p
def index (a : Setup) : Param := (a.p,a.θ)
def defaultPacket (a : Setup) : Packet := (Panel.init a.d a.p,Tally.zero)
def get (a : Setup) (t : Board) (i : ℕ) : Packet := lookup a.n t.2.2 i a.defaultPacket
def pending (a : Setup) := Panel.price a.p a.g a.d + 1000*(a.n+a.d+1)
def overhead (a : Setup) := a.pending+9000*(a.n+1)
def value (a : Setup) (x : Packet) := Shard.amount a.p a.g a.d a.θ a.overhead x.1
def total (a : Setup) (t : Board) (f : Packet → ℕ) := ∑ i ∈ range t.1, f (a.get t i)
def bank (a : Setup) (t : Board) := a.total t a.value
def potential (a : Setup) (t : Board) := a.total t (fun x => 2*Shard.integral x.1)
def volume (a : Setup) (t : Board) := a.total t (fun x => Shard.active x.1)
end Setup

structure World where
  X : Verts
  r : Owners
  J : Edges
  pad : Mass
namespace World
def V (z : World) := names z.X z.r
def A (z : World) := Refine.count z.X z.r
def partOf (z : World) (s : Owners) (i : ℕ) := fiber z.V s i
def kept (z : World) (s : Owners) := ∑ i ∈ names z.V s, (induced z.J (z.partOf s i)).card
def loss (z : World) (s : Owners) := z.J.card-z.kept s
end World

structure Sized (a : Setup) (z : World) : Prop where
  size : z.X.card < 2^a.n
  support : Tally.Fit a.n z.V
  pad : ∀ v ∈ z.V, z.A v ≤ z.pad v
  closed : Closed z.V z.J

def Protected (a : Setup) (z : World) (V : Verts) (m : Mass) :=
  ∀ v ∈ V, z.pad v + Shard.full z.J V a.θ v ≤ m v
structure Ready (a : Setup) (z : World) (V : Verts) (m : Mass) (x : Packet) : Prop where
  shard : Shard.Ready a.p a.d a.θ z.J V m x.1
  amount : Tally.Rep a.n x.2 V z.A
  guard : Protected a z V m

def Record (a : Setup) (z : World) (V : Verts) (x : Packet) (done : Prop) :=
  ∃ m, Ready a z V m x ∧ (done → Expands V (induced z.J V) m (quality a.p a.d))

structure Valid (a : Setup) (z : World) (s : Owners) (t : Board) (l : List ℕ) : Prop where
  labels : LabelsOK a.n z.V s t.2.1
  names : Refine.names z.V s = range t.1
  ids : ∀ i ∈ l, i < t.1
  rows : ∀ i < t.1, Record a z (z.partOf s i) (a.get t i) (i ∉ l)

variable {a : Setup} {z : World} {s : Owners} {V S : Verts} {m : Mass} {x : Packet}
  {t : Board} {l : List ℕ} {i : ℕ}

theorem Ready.lower (h : Ready a z V m x) (hz : Sized a z) (hv : V ⊆ z.V) (v : ℕ)
    (hm : v ∈ V) : z.A v ≤ m v := (hz.pad v (hv hm)).trans ((Nat.le_add_right _ _).trans (h.guard v hm))

theorem Valid.label (h : Valid a z s t l) (hi : i ∈ z.V) : s i < t.1 :=
  mem_range.mp (h.names ▸ name s hi)
theorem Valid.size (h : Valid a z s t l) : t.1 ≤ z.X.card := by
  have he := (names_size z.V s).trans (names_size z.X z.r)
  rwa [h.names,card_range] at he
theorem Valid.space (h : Valid a z s t l) (hz : Sized a z) : t.1 < 2^a.n := h.size.trans_lt hz.size
theorem World.kept_le (z : World) (s : Owners) : z.kept s ≤ z.J.card := by
  let F := fun i => z.J.filter (fun e => s e.2.1 = i)
  have hs : ∑ i ∈ names z.V s, (F i).card = (z.J.filter (fun e => s e.2.1 ∈ names z.V s)).card := by
    simp only [F,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp
  apply le_trans _ (card_filter_le _ _ : (z.J.filter (fun e => s e.2.1 ∈ names z.V s)).card ≤ _)
  rw [← hs]
  refine sum_le_sum fun i _ => card_le_card fun e he => ?_
  exact mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_fiber.mp (mem_filter.mp he).2.1).2⟩
theorem World.loss_add (z : World) (s : Owners) : z.loss s+z.kept s = z.J.card :=
  Nat.sub_add_cancel (z.kept_le s)

theorem Protected.split (h : Protected a z V m) (hs : S ⊆ V) :
    let m' := Shard.charged m a.θ (border (induced z.J V) S)
    Protected a z (V \ S) m' ∧ Protected a z S m' := by
  have hh : Shard.Covers z.J V a.θ (fun v => m v-z.pad v) :=
    fun v hv => Nat.le_sub_of_add_le (by rw [add_comm]; exact h v hv)
  obtain ⟨ha,hb⟩ := hh.split hs
  constructor
  · intro v hv
    have := ha _ hv; have := h v (mem_sdiff.mp hv).1
    simp only [Shard.charged] at *; omega
  · intro v hv
    have := hb _ hv; have := h v (hs hv)
    simp only [Shard.charged] at *; omega

end WM.Route.Block
