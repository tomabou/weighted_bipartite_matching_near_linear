import WeightedMatching.Game.Embed
import WeightedMatching.Iteration

/-! One simultaneous exchange. The same interface works with zero
tolerance on an expander, where the returned paths will carry costs. -/
namespace WM.Route.Game
open Greedy (Pair Request Requests)
open Finset
abbrev Arena := Greedy.Area × ℕ × ℕ
def verts (a : Arena) := a.1.2.1.toFinset
def net (a : Arena) := a.1.2.2.toFinset
def pathLen (a : Arena) := a.1.1.2.2+a.1.1.2.2
def congestion (a : Arena) := Greedy.factor a.1*a.2.1
def fee (a : Arena) (m : ℕ) := Greedy.bound a.1 a.2.1 m

def exchange (a : Arena) (l : List Pair) := Greedy.solve (a.1,a.2.1,a.2.2,l)
def Separated (a : Arena) := Greedy.Large (verts a) (net a) a.1.1.2.1 a.2.2
def FieldOK (a : Arena) := ∃ d, Greedy.Ground a.1 d a.2.1
def allowance (a : Arena) (Z S : Verts) := congestion a * Cut.cut (net a) S + count Z S
def charge (a : Arena) (z : List ℕ) (S : Verts) := allowance a z.toFinset S
def flag (a : Arena) (U : Verts) (i : ℕ) (z : List ℕ) :=
  z.toFinset ⊆ U ∧ z.length ≤ i*(2*a.2.2)

structure Fair (V : Verts) (l : List Pair) : Prop where
  same : ∀ p ∈ l, p.1.length = p.2.length
  nodup : (Greedy.items l).Nodup
  inside : (Greedy.items l).toFinset ⊆ V

structure Filled (a : Arena) (l : List Pair) (r : Requests) : Prop where
  served : Greedy.Served (verts a) (net a) (pathLen a) (congestion a) l r
  few : Greedy.demand r ≤ a.2.2
  equal : ∀ p ∈ l, p.1.length = p.2.length

variable {a : Arena} {l : List Pair} {r : Requests} {V U : Verts} {i m n : ℕ}
  {z w : List ℕ}

theorem Fair.good (h : Fair V l) : Greedy.Good V l :=
  ⟨fun _ hp => (h.same _ hp).le,h.nodup,
    fun _ hv => h.inside (List.mem_toFinset.mpr hv)⟩

theorem Fair.length (h : Fair V l) : (Greedy.items l).length ≤ V.card :=
  (List.toFinset_card_of_nodup h.nodup).symm.le.trans (card_le_card h.inside)

theorem Filled.response (h : Filled a l r) : List.Forall₂ Response l (answers r) := by
  have hp := h.served.2.1
  have he := h.equal
  clear h
  induction hp with
  | nil => exact .nil
  | cons hx _ ih =>
    exact .cons (response_complete hx (he _ List.mem_cons_self))
      (ih (fun _ hm => he _ (List.mem_cons_of_mem _ hm)))

theorem Filled.remaining (h : Filled a l r) :
    (Greedy.all r).length = 2*Greedy.demand r ∧ Greedy.all r ⊆ Greedy.items l := by
  have hp := h.served.2.1
  have he := h.equal
  clear h
  induction hp with
  | nil => exact ⟨rfl,List.Subset.refl _⟩
  | @cons p q ps qs hf _ ih =>
    obtain ⟨ha,hb⟩ := ih (fun _ hm => he _ (List.mem_cons_of_mem _ hm))
    have hh := virtual_len hf (he _ List.mem_cons_self)
    constructor
    · simp only [Greedy.all,Greedy.demand,Greedy.pending,Greedy.support,List.flatMap_cons,
        List.length_append,List.map_cons,List.sum_cons] at ha ⊢
      omega
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.mp hv with hv|hv
        · exact List.mem_append_left _ (hf.src.mem_iff.mp (List.mem_append_left _ hv))
        · exact List.mem_append_right _ (hf.dst.mem_iff.mp (List.mem_append_left _ hv))
      · exact List.mem_append_right _ (hb hv)

theorem Filled.flag (h : Filled a l r) (hs : (Greedy.items l).toFinset ⊆ V) :
    Game.flag a V 1 (Greedy.all r) :=
  ⟨fun _ hv => hs (List.mem_toFinset.mpr (h.remaining.2 (List.mem_toFinset.mp hv))),
    by rw [h.remaining.1,one_mul]; exact Nat.mul_le_mul_left _ h.few⟩

theorem Filled.total (h : Filled a l r) (S : Verts) :
    cost (answers r).flatten S ≤ charge a (Greedy.all r) S := provided h.served S

theorem flag.add (h : flag a V i z) (h' : flag a V 1 w) : flag a V (i+1) (w++z) :=
  ⟨by rw [List.toFinset_append]; exact union_subset h'.1 h.1,
   by rw [List.length_append,add_comm i,add_mul]; exact Nat.add_le_add h'.2 h.2⟩

theorem charge_add (a : Arena) (z w : List ℕ) (S : Verts) :
    charge a w S ≤ charge a (w++z) S ∧ charge a z S ≤ charge a (w++z) S := by
  unfold charge allowance
  rw [List.toFinset_append]
  exact ⟨Nat.add_le_add_left (count_mono subset_union_left _) _,
    Nat.add_le_add_left (count_mono subset_union_right _) _⟩

theorem fee_mono (a : Arena) (h : m ≤ n) : fee a m ≤ fee a n := by
  unfold fee Greedy.bound Greedy.effort; gcongr

namespace P
open Machine Machine.Code
noncomputable section

def exchange : Code ℝ (fun x : Arena × List Pair => Game.exchange x.1 x.2) :=
  (arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.pair arg.snd))).seq Greedy.P.solve

theorem exchange_spec (g : FieldOK a) (h : Fair (verts a) l) :
    (Game.exchange a l).elim (Filled a l) (Separated a) ∧
    exchange.time (a,l) ≤ fee a l.length + 30 := by
  obtain ⟨d,hd⟩ := g
  obtain ⟨hh,ht⟩ := Greedy.route_or_cut hd h.good a.2.2
  rw [Code.value] at hh
  constructor
  · unfold Game.exchange
    cases he : Greedy.solve _ <;> rw [he] at hh
    · exact ⟨hh.1,hh.2,h.same⟩
    · exact hh
  · unfold exchange fee; scalar_time; unfold time; omega

end
end P
end WM.Route.Game
