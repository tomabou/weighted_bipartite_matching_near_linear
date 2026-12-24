import WeightedMatching.Route.Time
import Mathlib.Tactic.Linarith

/-! Testing the flow against arbitrary edge weights proves conservation
and bounds total absolute flow by the length of the augmentation log. -/
namespace WM.Route
open Machine Trie
def net (x : Settings) (f : Flow) (e : Edge) : ℤ := units x f e - (capacity x:ℤ)
def test (x : Settings) (E : Edges) (f : Flow) (w : Edge → ℤ) := ∑ e ∈ E, net x f e * w e
def gain (w : Edge → ℤ) (d : Dart) := if d.2 then w d.1 else -w d.1
def pathSum (w : Edge → ℤ) (p : Path) := (p.map (gain w)).sum
def act (w : Edge → ℤ) (l : List Shipment) := (l.map fun a => pathSum w (steps a)).sum
def grad (z : ℕ → ℤ) (e : Edge) := z e.2.1-z e.2.2
def boundary (z : ℕ → ℤ) (d : Dart) := z (tail d)-z (head d)
def weight (z : ℕ → ℤ) (l : Source) := (l.map fun a => z a.1).sum
def mass (l : List Shipment) := (l.map fun a => (steps a).length).sum

variable {x : Settings} {V : Verts} {E : Edges} {r : Rows} {f : Flow}
  {i v : ℕ} {a d : Dart} {e : Edge} {p : Path} {l : List Shipment}

theorem gain_grad (z : ℕ → ℤ) (d : Dart) : gain (grad z) d = boundary z d := by
  cases h : d.2 <;> simp [gain,grad,boundary,tail,head,h]

theorem Walk.grad_sum (h : Walk E i p v) (z : ℕ → ℤ) :
    pathSum (grad z) p = z i-z v := by
  induction h with
  | nil => simp [pathSum]
  | step _ _ ih =>
    simp only [pathSum,List.map_cons,List.sum_cons,gain_grad,boundary] at ih ⊢
    omega

theorem Valid.net_le (h : Valid x V E r f) (he : e ∈ E) :
    |net x f e| ≤ (capacity x:ℤ) := by
  have := h.limit _ he
  unfold net; rw [abs_le]; omega

variable (g : Layout x V E)
include g

theorem net_update (hd : d.1 ∈ E) (ha : avail x f d) :
    net x (alter x f d) d.1 = net x f d.1 + if d.2 then 1 else -1 := by
  have hh := alter_bound g ha
  unfold net
  rw [units_alter g hd hd,if_pos rfl]
  split_ifs at * <;> omega

theorem test_alter (hd : d.1 ∈ E) (ha : avail x f d) (w : Edge → ℤ) :
    test x E (alter x f d) w = test x E f w + gain w d := by
  have hu : ∀ e ∈ E.erase d.1, net x (alter x f d) e * w e = net x f e * w e := by
    intro e he
    unfold net
    rw [units_alter g hd (Finset.mem_erase.mp he).2,if_neg (Finset.mem_erase.mp he).1]
  unfold test
  rw [← Finset.sum_erase_add _ _ hd,← Finset.sum_erase_add E (fun e => net x f e*w e) hd,
    Finset.sum_congr rfl hu,net_update g hd ha,gain]
  split <;> ring

theorem test_pour (h : Augment x E f p) (w : Edge → ℤ) :
    test x E (pour x f p) w = test x E f w + pathSum w p := by
  induction p generalizing f with
  | nil => simp [pour,pathSum]
  | cons d p ih =>
    obtain ⟨he,ha⟩ := h.2 d List.mem_cons_self
    change test x E (pour x (alter x f d) p) w = _
    rw [ih (h.pop g),test_alter g he ha,pathSum,pathSum,List.map_cons,List.sum_cons,add_assoc]

theorem LogOf.test_eq (h : LogOf x V E f l) (w : Edge → ℤ) : test x E f w = act w l := by
  induction h with
  | nil => simp [test,net,act]
  | add _ _ _ _ ha _ ih =>
    rw [test_pour g ha,ih,act,act,List.map_cons,List.sum_cons,add_comm]
    rfl

theorem LogOf.balance (h : LogOf x V E f l) (z : ℕ → ℤ) :
    test x E f (grad z) = weight z (l.map startOf)-weight z (l.map endOf) := by
  induction h with
  | nil => simp [test,net,weight]
  | add _ _ _ hw ha _ ih =>
    rw [test_pour g ha,ih,hw.grad_sum]
    simp only [weight,List.map_cons,List.sum_cons,startOf,endOf]; omega

omit g in
theorem LogOf.size (h : LogOf x V E f l) : mass l ≤ height x*l.length := by
  induction h with
  | nil => simp [mass]
  | add _ _ _ _ _ hh ih =>
    simp only [mass,steps,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

omit g in
theorem act_le (w : Edge → ℤ) (hw : ∀ e, |w e| ≤ 1) (l : List Shipment) :
    act w l ≤ (mass l:ℤ) := by
  have ht : ∀ p, pathSum w p ≤ (p.length:ℤ) := by
    intro p
    induction p with
    | nil => simp [pathSum]
    | cons d p ih =>
      have hh := abs_le.mp (hw d.1)
      simp only [pathSum,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      rw [gain]; split <;> omega
  induction l with
  | nil => simp [act,mass]
  | cons a l ih =>
    simp only [act,mass,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    exact add_le_add (ht _) ih

theorem LogOf.magnitude (h : LogOf x V E f l) :
    ∑ e ∈ E, (net x f e).natAbs ≤ mass l := by
  let w := fun e => if 0 ≤ net x f e then (1:ℤ) else -1
  have hh : ∀ e, |w e| ≤ 1 := fun e => by unfold w; split <;> decide
  have ht : (↑(∑ e ∈ E, (net x f e).natAbs):ℤ) = test x E f w := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold w
    split <;> simp only [mul_one,mul_neg] <;> omega
  exact_mod_cast ht.trans_le ((h.test_eq g w).trans_le (act_le w hh l))

end WM.Route
