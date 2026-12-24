import WeightedMatching.Route.Copies
import WeightedMatching.FlatPay

namespace WM.Route.P
open Machine Machine.Code Trie
noncomputable section
abbrev LogInput := Settings × Flow × List Shipment

def joined : Code ℝ Route.joined := arg.flatMap arg.snd.snd.snd
def channels : Code ℝ Route.channels := joined.map arg.snd.fst

def touched : Code ℝ (fun x : ℕ × List Shipment => Route.touched x.1 x.2) :=
  (arg.fst.pair (arg.snd.seq channels)).seq (Trie.P.unique arg.fst)

def copies : Code ℝ (fun x : LogInput × Edge => Route.copies x.1.1 x.1.2.1 x.2) :=
  let j := (arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.pair (atom (.flag false))))).seq units
  let c := arg.fst.fst.fst.fst.snd.snd.fst
  j.extend (branch (arg.snd.binary c .leI)
    (((c.binary arg.snd .minusI).pair (arg.fst.snd.pair (atom (.flag false)))).seq replicate)
    (((arg.snd.binary c .minusI).pair (arg.fst.snd.pair (atom (.flag true)))).seq replicate))

def enumerate : Code ℝ (fun x : LogInput => Route.enumerate x.1 x.2.1 x.2.2) :=
  ((arg.fst.fst.fst.pair arg.snd.snd).seq touched).flatMap copies

theorem joined_time (l : List Shipment) :
    joined.time l ≤ 57*l.length+7+38*mass l := by
  rw [← joined_length]
  apply le_trans (flatMap_pay _ _ _ 7 0 (by intros; scalar_time; omega))
  scalar_time; rw [show (fun a : Shipment => a.2.2) = steps by rfl,← Route.joined]; omega

theorem channels_time (l : List Shipment) :
    channels.time l ≤ 57*l.length+13+86*mass l := by
  apply le_trans (map_le _ _ _ 5 (by intros; scalar_time; omega))
  have := joined_time l
  rw [joined_length]
  omega

theorem touched_time (n : ℕ) (l : List Shipment) :
    touched.time (n,l) ≤ 57*l.length+40+(382*n+307)*mass l := by
  have := channels_time l
  have hu := Trie.P.unique_time (A := Edge) arg.fst (c := 3)
    (by intros; scalar_time; omega) n (Route.channels l)
  have he : (Route.channels l).length = mass l := by rw [Route.channels,List.length_map,joined_length]
  rw [he] at hu
  unfold touched; scalar_time; simp only [Nat.add_mul,fst,arg] at *; omega

theorem copies_time (x : Settings) (f : Flow) (l : List Shipment) (e : Edge) :
    copies.time ((x,f,l),e) ≤ 151*bits x+220+18*(Route.copies x f e).length := by
  have := units_time x f (e,false)
  have h1 := replicate_time (W := ℝ) (capacity x-Route.units x f e) (e,false)
  have h2 := replicate_time (W := ℝ) (Route.units x f e-capacity x) (e,true)
  unfold copies
  scalar_time
  simp only [Route.copies,capacity] at *
  split <;> rw [List.length_replicate] <;> omega

theorem enumerate_time {x : Settings} {V : Verts} {E : Edges} {f : Flow} {l : List Shipment}
    (g : Layout x V E) (h : LogOf x V E f l) :
    enumerate.time (x,f,l) ≤ 800*(bits x+1)*(height x+1)*(l.length+1) := by
  have hb : Bounded (bits x) Prod.fst (Route.channels l) := fun _ he => g.edge _ (h.inside _ he)
  have hh : (Route.touched (bits x) l).length ≤ height x*l.length :=
    (unique_sub hb).length_le.trans h.count
  have := Nat.mul_le_mul_left (50+(151*bits x+220)) hh
  have := Nat.mul_le_mul_left (382*bits x+307) h.size
  have := touched_time (bits x) l
  have hl : ((Route.touched (bits x) l).flatMap fun a => Route.copies x f a).length ≤ height x*l.length := h.enum_length g
  apply le_trans (flatMap_pay _ _ _ (151*bits x+220) 18 (fun a _ => copies_time x f l a))
  scalar_time
  unfold bits at *
  ring_nf at *
  omega
end
end WM.Route.P
