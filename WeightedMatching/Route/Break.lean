import WeightedMatching.Route.EnumCode

/-! Decompose balanced unit arcs by removing a walk for one supply
token at a time. Cyclic components left over at the end are ignored. -/
namespace WM.Route.Break
open Machine Trie

abbrev Info := ℕ × Source × Source × Path
abbrev State := (Source × Path) × (Bags Dart × Bags Token) × List Shipment
def supply (s : State) := s.1.1
def path (s : State) := s.1.2
def arcs (s : State) := s.2.1.1
def sinks (s : State) := s.2.1.2
def out (s : State) := s.2.2

def init (x : Info) : State :=
  ((x.2.1,[]),(group x.1 tail x.2.2.2,group x.1 Prod.fst x.2.2.1),[])

def send (n : ℕ) (s : State) (a : Token) (v : ℕ) (b : Token) : State :=
  (((supply s).tail,[]),(arcs s,pop n (sinks s) v),(a,b,path s)::out s)
def push (n : ℕ) (s : State) (v : ℕ) (d : Dart) : State :=
  ((supply s,d::path s),(pop n (arcs s) v,sinks s),out s)
def proceed (n : ℕ) (s : State) (a : Token) (v : ℕ) :=
  (bucket n (sinks s) v).head?.elim
    ((bucket n (arcs s) v).head?.elim s (push n s v)) (send n s a v)
def go (n : ℕ) (s : State) :=
  (supply s).head?.elim s (fun a => proceed n s a (active a.1 (path s)))

def solve (x : Info) :=
  out ((go x.1)^[x.2.1.length+x.2.2.2.length] (init x))

structure Input (n : ℕ) (E : Edges) (l t : Source) (u : Path) : Prop where
  bounded : Bounded n Prod.fst l
  sinks : Bounded n Prod.fst t
  tails : Bounded n tail u
  heads : ∀ d ∈ u, head d < 2^n
  inside : ∀ d ∈ u, d.1 ∈ E
  equal : l.length = t.length
  balanced : ∀ z, weight z l - weight z t = pathSum (grad z) u

structure Inv (n : ℕ) (E : Edges) (l t : Source) (u : Path) (s : State)
    (r : Source) (q : Path) : Prop where
  a : Stores n tail (arcs s) q
  b : Stores n Prod.fst (sinks s) r
  src : (supply s ++ (out s).map startOf).Perm l
  dst : (r ++ (out s).map endOf).Perm t
  all : (q ++ (path s ++ joined (out s))).Perm u
  current : ∀ a w, supply s = a::w → Walk E a.1 (path s) (active a.1 (path s)) ∧
    active a.1 (path s) < 2^n
  walks : ∀ a ∈ out s, Walk E (startOf a).1 (steps a) (endOf a).1

variable {n v : ℕ} {E : Edges} {l t r w : Source} {u q : Path} {s : State} {a b : Token}
  {d : Dart}

theorem initial (h : Input n E l t u) : Inv n E l t u (init (n,l,t,u)) t u := by
  refine ⟨stores_group h.tails,stores_group h.sinks,?_,?_,?_,?_,by simp [out,init]⟩
  · simp [init,supply,out]
  · simp [init,out]
  · simp [init,path,joined,out]
  · intro a w hw
    change l = _ at hw
    exact ⟨.nil,h.bounded _ (by rw [hw]; simp)⟩

theorem weight_perm {l r : Source} (z : ℕ → ℤ) (h : l.Perm r) :
    weight z l = weight z r := (h.map _).sum_eq

theorem weight_append (z : ℕ → ℤ) (l r : Source) :
    weight z (l++r) = weight z l + weight z r := by simp [weight]

theorem walk_sum (z : ℕ → ℤ) (p : List Shipment)
    (h : ∀ a ∈ p, Walk E (startOf a).1 (steps a) (endOf a).1) :
    pathSum (grad z) (joined p) = weight z (p.map startOf)-weight z (p.map endOf) := by
  induction p with
  | nil => simp [pathSum,joined,weight]
  | cons a p ih =>
    have hh := (h a List.mem_cons_self).grad_sum z
    specialize ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    simp only [joined,pathSum,List.flatMap_cons,List.map_append,List.sum_append,
      weight,List.map_cons,List.sum_cons] at ih hh ⊢
    omega

theorem Inv.balance (h : Inv n E l t u s r q) (g : Input n E l t u) (z : ℕ → ℤ) :
    weight z (supply s) - weight z r = pathSum (grad z) q + pathSum (grad z) (path s) := by
  have ha := g.balanced z
  have he : pathSum (grad z) (q ++ (path s ++ joined (out s))) = pathSum (grad z) u :=
    (h.all.map _).sum_eq
  rw [← weight_perm z h.src,← weight_perm z h.dst,weight_append,weight_append,← he] at ha
  have hh := walk_sum z _ h.walks
  simp only [pathSum,List.map_append,List.sum_append] at ha hh ⊢
  omega

theorem Inv.blocked (h : Inv n E l t u s r q) (g : Input n E l t u)
    (hs : supply s = a::w) (hv : active a.1 (path s) = v)
    (hb : bucket n (sinks s) v = []) (ha : bucket n (arcs s) v = []) : False := by
  let z : ℕ → ℤ := fun i => if i = v then 1 else 0
  have hr : weight z r = 0 := by
    apply List.sum_eq_zero
    intro i hi
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hi
    exact if_neg (h.b.empty hb _ hb')
  have hw : 0 ≤ weight z w := by
    apply List.sum_nonneg
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    unfold z; split <;> decide
  have hq : pathSum (grad z) q ≤ 0 := by
    have hh := List.sum_le_sum (l := q) (f := gain (grad z)) (g := fun _ => 0) (by
      intro d hd
      rw [gain_grad,boundary]
      have he := h.a.empty ha _ hd
      simp [z,he]; split <;> decide)
    simpa [pathSum] using hh
  have he := h.balance g z
  rw [hs,hr,(h.current _ _ hs).1.grad_sum,hv,
    show weight z (a::w) = z a.1 + weight z w from rfl,
    show z v = 1 from if_pos rfl] at he
  omega

end WM.Route.Break
