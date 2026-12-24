import WeightedMatching.Game.Enumerate

/-! Passing a cut bound through an embedding by walks. -/
namespace WM.Route.Game
open Cut Finset
open Greedy (Pair Request Requests)

def link (s : Shipment) : Link := ((startOf s).1,(endOf s).1)
def realized (p : List Shipment) : Links := p.map link
def virtual (r : Request) := r.1.1.zip r.1.2
def complete (r : Request) := virtual r ++ realized r.2
def answers (r : Requests) := r.map complete

def traversals (E : Edges) (S : Verts) (p : Path) := ∑ e ∈ border E S, crossing p e

variable {V S : Verts} {E : Edges} {u v n : ℕ} {p : Path} {d : Dart}
  {m : Links} {l : List Shipment} {r : Request} {a : Pair}

theorem traversals_append (E : Edges) (S : Verts) (p q : Path) :
    traversals E S (p++q) = traversals E S p + traversals E S q :=
  by simp [traversals,crossing_append,sum_add_distrib]

theorem traversals_single (hd : d.1 ∈ E) (h : cross S (tail d,head d)) :
    1 ≤ traversals E S [d] := by
  have hh : d.1 ∈ border E S := by
    refine mem_filter.mpr ⟨hd,?_⟩
    cases he : d.2 <;> simp [cross,across,tail,head,he] at h ⊢
    · exact fun hc => h hc.symm
    · exact h
  exact le_trans (by simp [crossing]) (single_le_sum (f := crossing [d]) (by intros; omega) hh)

theorem traversals_walk (h : Walk E u p v) (S : Verts) :
    (if cross S (u,v) then 1 else 0) ≤ traversals E S p := by
  induction h with
  | nil => simp [cross]
  | @step d p h hd ih =>
    rw [show d::p = [d]++p by rfl,traversals_append]
    by_cases hh : cross S (tail d,head d)
    · have := traversals_single hd hh
      split <;> omega
    · have he : decide (tail d ∈ S) = decide (head d ∈ S) := by simpa [cross] using hh
      simp only [cross,he] at ih ⊢
      omega

theorem embedded (h : Routes E l n) (S : Verts) : cost (realized l) S ≤ n*cut E S := by
  have hh : cost (realized l) S ≤ traversals E S (joined l) := by
    have hw := h.walk
    clear h
    induction l with
    | nil => simp [cost,realized]
    | cons a l ih =>
      have ha := traversals_walk (hw a List.mem_cons_self) S
      change cost (link a :: realized l) S ≤ traversals E S (steps a ++ joined l)
      rw [cost_cons,traversals_append]
      exact Nat.add_le_add ha (ih fun _ hm => hw _ (List.mem_cons_of_mem _ hm))
  apply hh.trans
  apply le_trans (sum_le_sum (s := border E S) (fun e _ => h.load e))
  simp [cut,mul_comm]

theorem left_real (p : List Shipment) : (realized p).map Prod.fst = Greedy.starts p := by
  simp [realized,link,Greedy.starts,Function.comp_def]
theorem right_real (p : List Shipment) : (realized p).map Prod.snd = Greedy.ends p := by
  simp [realized,link,Greedy.ends,Function.comp_def]

theorem virtual_len (h : Greedy.Fills a r) (he : a.1.length = a.2.length) :
    r.1.1.length = r.1.2.length := by
  have hl := h.src.length_eq
  have hr := h.dst.length_eq
  simp only [Greedy.starts,Greedy.ends,List.length_append,List.length_map] at hl hr
  omega

theorem response_complete (h : Greedy.Fills a r) (he : a.1.length = a.2.length) :
    Response a (complete r) := by
  have hh := virtual_len h he
  constructor
  · rw [complete,List.map_append,left_real,virtual,List.map_fst_zip hh.le]
    exact h.src
  · rw [complete,List.map_append,right_real,virtual,List.map_snd_zip hh.ge]
    exact h.dst

theorem ghost_cost (r : Request) (S : Verts) :
    cost (virtual r) S ≤ hits (Greedy.support r) S := by
  have hh : ∀ a b : List ℕ, cost (a.zip b) S ≤ hits a S + hits b S := by
    intro a
    induction a with
    | nil => simp [cost]
    | cons v a ih =>
      intro b; cases b with
      | nil => simp [cost]
      | cons w b =>
        specialize ih b
        rw [List.zip_cons_cons,cost_cons,hits_cons,hits_cons]
        by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [cross,hv,hw] <;> omega
  simpa only [virtual,Greedy.support,hits,List.filter_append,List.length_append] using hh r.1.1 r.1.2

theorem sum_answers (r : Requests) (S : Verts) :
    cost (answers r).flatten S ≤ hits (Greedy.all r) S + cost (realized (Greedy.logs r)) S := by
  induction r with
  | nil => simp [cost,answers]
  | cons a r ih =>
    have := ghost_cost a S
    simp only [answers,complete,Greedy.all,Greedy.logs,hits,realized,List.map_cons,
      List.flatten_cons,List.flatMap_cons,List.map_append,List.filter_append,List.length_append,
      cost_append] at ih this ⊢
    omega

theorem provided {ps : List Pair} {rs : Requests} {H : ℕ}
    (h : Greedy.Served V E H n ps rs) (S : Verts) :
    cost (answers rs).flatten S ≤ n*cut E S + count (Greedy.all rs).toFinset S := by
  have hr : Routes E (Greedy.logs rs) n := ⟨fun a ha => (h.2.2.1 _ ha).1,h.2.2.2⟩
  rw [count_eq_hits h.1.disjoint,add_comm]
  exact (sum_answers rs S).trans (Nat.add_le_add_left (embedded hr S) _)

end WM.Route.Game
