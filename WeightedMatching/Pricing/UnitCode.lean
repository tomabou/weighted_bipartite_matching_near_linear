import WeightedMatching.Pricing.Proof
namespace WM.Pricing.P
open Machine Machine.Code Trie
open Route.Shard (Pile points)
noncomputable section

abbrev State := Config × Arcs
abbrev Stage := (Config × T ℝ) × Pile
abbrev Next := State × Book
def ends : Code ℝ Route.Game.ends :=
  (arg.map arg.snd.fst).append (arg.map arg.snd.snd)
def used : Code ℝ (fun a : ℕ × Arcs => Pricing.used a.1 a.2) :=
  (arg.fst.pair ((arg.snd.seq links).seq ends)).seq (Trie.P.unique arg)
def ground : Code ℝ (fun a : State => Pricing.ground a.1 a.2) :=
  arg.fst.fst.pair (arg.fst.snd.fst.pair
    ((((arg.fst.seq widthH).pair arg.snd).seq used).pair ((arg.snd.seq links).seq enum)))
def pile (g d : ℕ) : Code ℝ (fun a : State => Pricing.pile g d a.1 a.2) :=
  ground.seq (Route.Shard.P.assemble g d)
def entries (g : ℕ) : Code ℝ (fun a : Stage =>
    a.2.map fun x => (Route.Shard.points x,partPrice g a.1.1 a.1.2 x)) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq (cluster g))
def compile (g : ℕ) : Code ℝ (fun a : Stage =>
    gather (Pricing.widthH a.1.1) a.2 Route.Shard.points (partPrice g a.1.1 a.1.2)) :=
  ((arg.fst.fst.seq widthH).pair (entries g)).seq book
def packet (g d : ℕ) : Code ℝ (fun a : State => Pricing.packet g d a.1 a.2) :=
  ((arg.fst.pair (((arg.fst.seq widthH).pair arg.snd).seq costs)).pair (pile g d)).seq (compile g)
def contract : Code ℝ (fun a : Locals => Pricing.contract a.1.1 a.1.2 a.2) :=
  reprice.filter ((arg.snd.snd.fst.binary arg.snd.snd.snd.fst .eqI).unary .negB)
def expand : Code ℝ (fun a : ((ℕ × Arcs) × Book) × T ℝ =>
    Pricing.expand a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  let n := arg.fst.fst.fst
  (((n.pair (arg.fst.fst.seq used)).pair arg.fst.snd).pair (n.pair arg.snd)).seq liftPrice
def next : Code ℝ (fun a : Next =>
    (a.1.1,Pricing.contract (Pricing.widthH a.1.1) a.2 a.1.2)) :=
  arg.fst.fst.pair ((((arg.fst.fst.seq widthH).pair arg.snd).pair arg.fst.snd).seq contract)
def run {F : Static} (p : Code ℝ F) : Code ℝ (fun a : Next =>
    Pricing.expand (Pricing.widthH a.1.1) a.1.2 a.2
      (F (a.1.1,Pricing.contract (Pricing.widthH a.1.1) a.2 a.1.2))) :=
  ((((arg.fst.fst.seq widthH).pair arg.fst.snd).pair arg.snd).pair (next.seq p)).seq expand
def static (g d : ℕ) : (j : ℕ) → Code ℝ (Pricing.static g d j)
  | 0 => atom .empty
  | j+1 => (packet g d).extend (run (static g d j))

theorem ends_time (l : Route.Game.Links) : ends.time l ≤ 140*l.length+30 := by
  unfold ends
  apply le_trans (append_le _ _ _)
  rw [List.length_map]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (map_le _ _ _ 5 (by intros; scalar_time; decide))
    (map_le _ _ _ 5 (by intros; scalar_time; decide))) _) _)
  scalar_time; omega

theorem used_time (n : ℕ) (l : Arcs) : used.time (n,l) ≤ 800*(n+1)*l.length+80 := by
  have := links_time l
  have hh := ends_time (Pricing.links l)
  rw [Pricing.links,List.length_map] at hh
  have ht := Trie.P.unique_time (key := @id ℕ) arg (c := 1) (by intro; exact le_rfl)
    n (Route.Game.ends (Pricing.links l))
  rw [ends_length] at ht
  unfold used; scalar_time
  simp only [arg,Pricing.links] at ht; unfold Pricing.links; ring_nf at *; omega

theorem ground_time (c : Config) (l : Arcs) :
    ground.time (c,l) ≤ 1100*(Pricing.widthH c+1)*l.length+200 := by
  have := links_time l
  have := used_time (Pricing.widthH c) l
  have he := enum_time (W := ℝ) (Pricing.links l)
  rw [show (Pricing.links l).length = l.length from List.length_map _] at he
  unfold ground widthH; scalar_time
  unfold Pricing.widthH rule Route.Repair.bitsOf Route.Game.bits at *; ring_nf at *; omega

theorem contract_time (n : ℕ) (b : Book) (l : Arcs) :
    contract.time ((n,b),l) ≤ 1150*(n+1)*l.length+15 := by
  have := reprice_time (n,b) l
  unfold contract
  apply le_trans (filter_le _ _ _ 21 (by intros; scalar_time; decide))
  rw [Pricing.reprice,shrink,List.length_map]
  dsimp only; ring_nf at *; omega
theorem next_time (c : Config) (b : Book) (l : Arcs) :
    next.time ((c,l),b) ≤ 1150*(Pricing.widthH c+1)*l.length+80 := by
  have := contract_time (Pricing.widthH c) b l
  unfold next widthH; scalar_time
  unfold Pricing.widthH rule Route.Repair.bitsOf Route.Game.bits at *; omega
end
end WM.Pricing.P
