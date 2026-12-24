import WeightedMatching.Panel.Split
namespace WM.Route.Panel
open Machine Machine.Code Cut Repair
noncomputable section
abbrev Response := Part ⊕ (Part × Part) × List ℕ
def act (s : Scene) (r : Report) : Response :=
  r.2.elim (.inl (s,r.1)) fun w => .inr (separate (s,r.1) w,w)
def process (g d : ℕ) (x : Part) := act x.1 (finish g d x)
def price (p : Rule) (g d : ℕ) := splitFee p g d + splitWork p g d + 2*idle d + 300

inductive Done (p : Rule) (g d : ℕ) (V : Verts) (E : Edges) (m : Mass) (x : Part)
    (t : ℕ) : Response → Prop
  | steady {y : Part} (ok : Valid p d V E m y) (exp : Expands V E m (quality p d))
      (time : t+balance p g d y ≤ balance p g d x + price p g d) :
      Done p g d V E m x t (.inl y)
  | divided {y z : Part} {w : List ℕ} (found : Scan.Found V E m (ratio p) w)
      (left : Valid p d (V \ w.toFinset) (induced E (V \ w.toFinset)) m y)
      (right : Valid p d w.toFinset (induced E w.toFinset) m z)
      (time : t+balance p g d y+balance p g d z ≤
        balance p g d x + price p g d*(volume m w.toFinset+1)) :
      Done p g d V E m x t (.inr ((y,z),w))
namespace P
def act : Code ℝ (fun a : Scene × Report => Panel.act a.1 a.2) :=
  caseOpt arg.snd.snd (arg.fst.pair arg.snd.fst).inl
    ((((arg.fst.fst.pair arg.fst.snd.fst).pair arg.snd).seq separate).pair arg.snd).inr
def process (g d : ℕ) : Code ℝ (Panel.process g d) :=
  (arg.fst.pair (Repair.P.finish g d)).seq act

theorem act_none (s : Scene) (l : Repair.Stack) :
    act.time (s,l,none) ≤ 40 := by
  rw [act,time_caseOpt]; simp only [Option.elim_none]; scalar_time; omega
theorem act_some (s : Scene) (l : Repair.Stack) (w : List ℕ) :
    act.time (s,l,some w) ≤ separate.time ((s,l),w)+60 := by
  rw [act,time_caseOpt]; simp only [Option.elim_some]; scalar_time; omega
end P

variable {p : Rule} {V : Verts} {E : Edges} {m : Mass} {g d : ℕ} {x : Part}

theorem process_spec (hp : Rules p g d) (h : Valid p d V E m x)
    (hn : V.Nonempty) (hs : 2*volume m V < 2^logOf p) :
    Done p g d V E m x ((P.process g d).time x) (process g d x) := by
  have hu := finish_spec (l := x.2) (h.1.scene hp hn hs) (by rw [h.1.law]; exact h.2)
  dsimp only at hu
  rw [h.1.law] at hu
  rw [process,P.process,time_seq,time_pair]
  change Done _ _ _ _ _ _ _ (arg.fst.time x+(Repair.P.finish g d).time x+1+
    P.act.time (x.1,finish g d x)+1) (act x.1 (finish g d x))
  obtain ⟨l,r,he⟩ : ∃ l r, finish g d x = (l,r) := ⟨_,_,rfl⟩
  rw [he] at hu ⊢
  obtain ⟨⟨ho,hc⟩,ht⟩ := hu
  rw [Prod.mk.eta] at ht
  have hy : Valid p d V E m (x.1,l) := ⟨h.1,ho⟩
  cases r with
  | none =>
    refine .steady hy hc ?_
    have := P.act_none x.1 l
    simp only [feeLast,Option.elim_none,endCost] at ht
    unfold balance price; scalar_time; omega
  | some w =>
    change Scan.Found V E m (ratio p) w at hc
    obtain ⟨hl,hr,hb⟩ := separate_spec hp hy hc
    refine .divided hc hl hr ?_
    have := P.act_some x.1 l w
    simp only [feeLast,Option.elim_some,endCost] at ht
    unfold balance at hb ⊢; unfold price; scalar_time; dsimp only [separate,halve] at hb
    ring_nf at *; omega

end
end WM.Route.Panel
