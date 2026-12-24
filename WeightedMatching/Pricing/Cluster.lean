import WeightedMatching.Pricing.BridgeTime
namespace WM.Pricing
open Machine Machine.Code Trie Route
open Route.Cut (Mass volume induced Expands)
open Route.Repair (Rule quality bitsOf logOf)
open Route.Shard (Ready Piece)
noncomputable section
abbrev Config := ℕ × Rule × ℕ
abbrev Section := (Config × T ℝ) × Piece

def rule (c : Config) := c.2.1
def factor (c : Config) := c.1
def slopeH (c : Config) := c.2.2
def boundH (c : Config) := 4*slopeH c
def reachH (c : Config) := 4*slopeH c*logOf (rule c)
def widthH (c : Config) := bitsOf (rule c)
def machine (c : Config) (a : Adj) : Settings :=
  ((widthH c,2*reachH c,boundH c,false),a)
def scheme (c : Config) (a : Adj) (t : T ℕ) (u : List ℕ) : Transfer.Plan :=
  ((slopeH c,reachH c,0),machine c a,t,u)
def focus (c : Config) (x : Piece) : Transfer.Plan :=
  scheme c (Repair.graph x.1).2 (Repair.weight x.1) (Shard.points x)
def cluster (g : ℕ) (a : Section) : Page :=
  (Shard.points a.2,bridge g (((rule a.1.1).1,focus a.1.1 a.2),a.1.2))
def partPrice (g : ℕ) (c : Config) (q : T ℝ) (a : Piece) := (cluster g ((c,q),a)).2
def partLoss (c : Config) (g : ℕ) := highLoss (rule c).1 g (boundH c)
def partRate (c : Config) (g : ℕ) :=
  bridgeRate (rule c).1 (scheme c (.empty,.empty) .empty []) g + 3000*(widthH c+1)

structure Tuned (c : Config) (g d : ℕ) : Prop where
  params : Shard.Rules (rule c) g d (factor c)
  margin : quality (rule c) d < slopeH c

variable {g d : ℕ} {c : Config} {x : Piece} {J : Route.Edges} {V : Verts} {m : Mass}

theorem replaced {s : Settings} {E : Route.Edges} (h : Layout s V E)
    (he : Route.bits s = widthH c) (hp : 0 < slopeH c) :
    Layout (machine c s.2) V E := by
  rcases s with ⟨⟨n,k,j,z⟩,a⟩
  change n = _ at he; subst n
  exact ⟨Nat.mul_pos (by decide) hp,h.vertex,h.edge,h.unique,h.src,h.present,h.incident⟩

theorem Tuned.play (hc : Tuned c g d) : Play (rule c).1 g :=
  ⟨hc.params.game,hc.params.size⟩
theorem Tuned.positive (hc : Tuned c g d) : 0 < slopeH c :=
  lt_of_le_of_lt (Nat.zero_le _) hc.margin

theorem Tuned.high (hc : Tuned c g d) (h : Ready (rule c) d (factor c) J V m x)
    (he : Expands V (induced J V) m (quality (rule c) d)) :
    High (rule c).1 (focus c x) g (induced J V) m := by
  have ht := h.ok.1
  have hv : Transfer.vertices (focus c x) = V := h.points.2
  have hu := Cut.volume_pos ht.positive (Finset.Subset.refl _) h.ne
  refine ⟨?_,hc.play,rfl,quality (rule c) d,hc.margin,by rw [hv]; exact he⟩
  refine ⟨?_,hc.params.game,rfl,by rw [hv]; exact hu,by rw [hv]; exact h.fit,
    by rw [hv]; exact h.fit.le.trans hc.params.size⟩
  constructor
  · rw [hv]; exact replaced ht.graph.toLayout ht.index hc.positive
  · rfl
  · rw [hv]; exact ht.positive
  · rw [hv]
    intro v hm
    change (lookup (widthH c) (Repair.graph x.1).2.1 v []).length ≤ m v
    have hh := ht.rows v hm
    rw [Route.row,ht.index] at hh; exact hh
  · rw [hv]; exact ht.measure
  · exact h.points.1
  · rw [hv]
    refine ⟨ht.graph.degrees ht.rows,by decide,hc.positive,?_,?_⟩
    · exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) h.fit
    · rw [mul_one]; exact le_rfl
  · change reachH c+reachH c ≤ 2*reachH c; omega
  · change 2*slopeH c*2 ≤ 4*slopeH c; omega

theorem Tuned.accurate (hc : Tuned c g d) (h : Ready (rule c) d (factor c) J V m x)
    (he : Expands V (induced J V) m (quality (rule c) d)) (q : T ℝ) :
    Accurate (widthH c) V (induced J V) m q (partPrice g c q x) (partLoss c g) := by
  have hh := ((hc.high h he).solve q).1
  rw [show Transfer.vertices (focus c x) = V from h.points.2] at hh
  exact hh

namespace P
def reachH : Code ℝ Pricing.reachH :=
  ((nat 4).binary arg.snd.snd .mulI).binary arg.snd.fst.fst.fst.snd .mulI
def widthH : Code ℝ Pricing.widthH := arg.snd.fst.fst.fst.fst
def points : Code ℝ Shard.points :=
  ((arg.fst.seq Repair.P.width).pair arg.fst.snd).seq Tally.P.keys
def focus : Code ℝ (fun a : Config × Piece => Pricing.focus a.1 a.2) :=
  let c := arg.fst
  let r := c.seq reachH
  let b := c.snd.snd
  let cfg := (c.seq widthH).pair (((nat 2).binary r .mulI).pair
    (((nat 4).binary b .mulI).pair (atom (.flag false))))
  (b.pair (r.pair (atom .zeroI))).pair ((cfg.pair arg.snd.fst.fst.snd.fst.snd).pair
    (arg.snd.fst.fst.snd.snd.snd.pair (arg.snd.seq points)))
def cluster (g : ℕ) : Code ℝ (Pricing.cluster g) :=
  (arg.snd.seq points).pair
    (((arg.fst.fst.snd.fst.fst.pair ((arg.fst.fst.pair arg.snd).seq focus)).pair arg.fst.snd).seq (bridge g))
end P

theorem points_time (h : Ready (rule c) d (factor c) J V m x) :
    P.points.time x ≤ 920*(widthH c+1)*Shard.active x+80 := by
  rw [P.points,time_seq]
  have ht := Tally.P.keys_time h.ok.1.table.toValid
  rw [show bitsOf (rule c) = Repair.width x.1 from h.ok.1.width.symm] at ht
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left ht _) _)
  rw [h.ok.1.width]
  unfold Repair.P.width Repair.P.law Repair.P.bitsOf; scalar_time
  unfold widthH Shard.active Repair.size; omega

theorem focus_time (h : Ready (rule c) d (factor c) J V m x) :
    P.focus.time (c,x) ≤ 920*(widthH c+1)*Shard.active x+400 := by
  have := points_time h
  unfold P.focus P.reachH P.widthH; scalar_time; simp only [nat_time]; omega

theorem cluster_time (hc : Tuned c g d) (h : Shard.Stable (rule c) d (factor c) J x) (q : T ℝ) :
    (P.cluster g).time ((c,q),x) ≤ partRate c g*Shard.active x := by
  obtain ⟨V,m,h,he⟩ := h
  have ht := ((hc.high h he).solve q).2
  rw [show Transfer.vertices (focus c x) = V from h.points.2,← h.ok.size] at ht
  have hh : 0 < Shard.active x := by
    rw [Shard.active,h.ok.size]; exact Cut.volume_pos h.ok.1.positive (Finset.Subset.refl _) h.ne
  have := focus_time h
  have := points_time h
  rw [P.cluster,time_pair,time_seq _ (P.bridge g)]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left ht _) _) _) _)
  change _ ≤ (bridgeRate (rule c).1 (focus c x) g+3000*(widthH c+1))*Shard.active x
  scalar_time; unfold Shard.active at *; ring_nf at *; omega
end
end WM.Pricing
