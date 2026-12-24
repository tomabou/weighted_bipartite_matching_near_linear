import WeightedMatching.Pricing.Quotient
namespace WM.Pricing
open Scale Expansion Finset Trie
open Route (Path Dart Shipment Token startOf endOf steps Walk Routes joined crossing tail head)
noncomputable section

def toll (n : ℕ) (w : T ℝ) (d : Dart) :=
  if d.2 then price n w d.1.1 else 0-price n w d.1.1
def along (n : ℕ) (w : T ℝ) (p : Path) := (p.map (toll n w)).sum
def pathArc (i : Token → ℕ) (n : ℕ) (w : T ℝ) (s : Shipment) : Arc :=
  (0,i (startOf s),i (endOf s),along n w (steps s))
def routeList (i : Token → ℕ) (n : ℕ) (w : T ℝ) (l : List Shipment) :=
  l.map (pathArc i n w)
def loss (n : ℕ) (w : T ℝ) (t : ℝ) (y : Vec ℕ) (e : Route.Edge) :=
  rho t (price n w e.1-(y e.2.1-y e.2.2))
def residual (n : ℕ) (w : T ℝ) (E : Route.Edges) (t : ℝ) (y : Vec ℕ) :=
  ∑ e ∈ E, loss n w t y e
def traffic (E : Route.Edges) (p : Path) (f : Route.Edge → ℝ) :=
  ∑ e ∈ E, (crossing p e:ℝ)*f e

variable {u v n C : ℕ} {E : Route.Edges} {l : List Shipment} {p : Path} {d : Dart} {t : ℝ}

theorem traffic_nil (E : Route.Edges) (f : Route.Edge → ℝ) : traffic E [] f = 0 :=
  by simp [traffic,crossing]

theorem traffic_append (E : Route.Edges) (p q : Path) (f : Route.Edge → ℝ) :
    traffic E (p++q) f = traffic E p f + traffic E q f := by
  simp [traffic,Route.crossing_append,add_mul,sum_add_distrib]

theorem traffic_single (hd : d.1 ∈ E) (f : Route.Edge → ℝ) :
    traffic E [d] f = f d.1 := by
  have he (e : Route.Edge) : (crossing [d] e:ℝ)*f e = if d.1=e then f e else 0 := by
    by_cases ha : d.1=e <;> simp [crossing,ha]
  simp only [traffic,he,sum_ite_eq,if_pos hd]

theorem loss_one (n : ℕ) (w : T ℝ) (t : ℝ) (y : Vec ℕ) (d : Dart) :
    rho t (toll n w d-(y (tail d)-y (head d))) = loss n w t y d.1 := by
  cases he : d.2 <;> simp only [toll,he,tail,head,if_true,if_false,Bool.false_eq_true,loss]
  rw [show 0-price n w d.1.1-(y d.1.2.2-y d.1.2.1) =
      -(price n w d.1.1-(y d.1.2.1-y d.1.2.2)) by ring,rho_neg]

theorem along_bound (h : Walk E u p v) (n : ℕ) (w : T ℝ) (ht : 0 ≤ t) (y : Vec ℕ) :
    rho t (along n w p-(y u-y v)) ≤ traffic E p (loss n w t y) := by
  induction h with
  | nil => simp [along,rho,traffic_nil,min_eq_right ht]
  | @step d p _ hd ih =>
    rw [show d::p = [d]++p by rfl,traffic_append,traffic_single hd,
      show along n w ([d]++p)-(y u-y (head d)) =
        (toll n w d-(y (tail d)-y (head d)))+(along n w p-(y u-y (tail d))) by
          simp only [along,List.singleton_append,List.map_cons,List.sum_cons]; ring]
    exact (rho_add ht _ _).trans (add_le_add (loss_one n w t y d).le ih)

theorem route_bound (h : Routes E l C) (i : Token → ℕ) (n : ℕ) (w : T ℝ) (ht : 0 ≤ t) (y z : Vec ℕ)
    (hs : ∀ s ∈ l, z (i (startOf s)) = y (startOf s).1 ∧ z (i (endOf s)) = y (endOf s).1) :
    score (routeList i n w l) t z ≤ (C:ℝ)*residual n w E t y := by
  have hb : score (routeList i n w l) t z ≤ traffic E (joined l) (loss n w t y) := by
    have hw := h.walk
    clear h
    induction l with
    | nil => simp [routeList,score,Protect.error,joined,traffic_nil]
    | cons s l ih =>
      change rho t (along n w (steps s)-(z (i (startOf s))-z (i (endOf s)))) +
        score (routeList i n w l) t z ≤ traffic E (steps s ++ joined l) _
      rw [traffic_append,(hs s List.mem_cons_self).1,(hs s List.mem_cons_self).2]
      exact add_le_add (along_bound (hw s List.mem_cons_self) _ _ ht _)
        (ih (fun _ ha => hs _ (List.mem_cons_of_mem _ ha)) fun _ ha => hw _ (List.mem_cons_of_mem _ ha))
  apply hb.trans
  rw [residual,mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.load e))
    (rho_nonneg ht _)

theorem route_links (n : ℕ) (w : T ℝ) (l : List Shipment) :
    links (routeList Prod.fst n w l) = Route.Game.realized l := by
  rw [links,routeList,List.map_map]; rfl
theorem route_copies (n : ℕ) (w : T ℝ) (l : List Shipment) :
    links (routeList Prod.snd n w l) = Route.Transfer.real l := by
  rw [links,routeList,List.map_map]; rfl

theorem route_length (i : Token → ℕ) (n : ℕ) (w : T ℝ) (l : List Shipment) :
    (routeList i n w l).length = l.length := List.length_map _

theorem route_score (h : Routes E l C) (n : ℕ) (w : T ℝ) (ht : 0 ≤ t) (y : Vec ℕ) :
    score (routeList Prod.fst n w l) t y ≤ (C:ℝ)*residual n w E t y :=
  route_bound h _ _ _ ht _ _ fun _ _ => ⟨rfl,rfl⟩

end
end WM.Pricing
