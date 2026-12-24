import WeightedMatching.Cut.Profile

namespace WM.Route.Cut
open Finset

def high (x : Settings) (s : State) : Rank := fun v => height x+1-ht x (rows s) v
def low (x : Settings) (s : State) : Rank := ht x (rows s)
def back (x : Settings) (s : State) : Flux := fun e => -net x (flow s) e

variable {x : Settings} {V U : Verts} {E F : Edges} {l : Source} {t : Slots} {s : State}
  {R j k v : ℕ} {e : Edge} {a : Token} {m : Mass}

theorem opposite (x : Settings) (s : State) (h : j+k ≤ height x) (V : Verts) :
    Disjoint (layer V (high x s) j) (layer V (low x s) k) := by
  apply layer_disjoint
  intro v _
  unfold high low
  omega

theorem high0 (h : Ok x V E l t s) (ha : a ∈ lost s) : high x s a.1 = 0 :=
  Nat.sub_eq_zero_of_le (h.missed _ ha)

theorem low0 (h : Ok x V E l t s) (hv : v ∈ V) (hs : slots x (room s) v ≠ []) :
    low x s v = 0 := by rw [low,ht,h.fresh _ hv hs]

theorem saturated (h : Ok x V E l t s) (hj : j ≤ height x)
    (hv : v ∈ layer V (high x s) j) : slots x (room s) v = [] := by
  obtain ⟨hi,hh⟩ := mem_filter.mp hv
  by_contra hs
  rw [high,ht,h.fresh _ hi hs] at hh
  omega

theorem forward (g : Layout x V E) (h : Ok x V E l t s) (hm : erase x = false) :
    Profile V E (high x s) (capacity x) (net x (flow s)) := by
  refine ⟨g.pos,g.ends,fun _ he => h.valid.net_le he,?_,?_⟩
  · intro e he hn
    have ha : avail x (flow s) (e,true) := by
      simp only [avail,openD,hm,Bool.false_eq_true,if_false,if_true,Bool.not_eq_true',
        decide_eq_false_iff_not]
      unfold net at hn
      omega
    have hh := (h.valid.labels _ he ha).1
    simp only [tail,head,if_true] at hh
    unfold high
    omega
  · intro e he hn
    have ha : avail x (flow s) (e,false) := by
      simp only [avail,openD,hm,Bool.false_eq_true,if_false,Bool.not_eq_true',
        decide_eq_false_iff_not]
      unfold net at hn
      omega
    have hh := (h.valid.labels _ he ha).1
    simp only [tail,head,Bool.false_eq_true,if_false] at hh
    unfold high
    omega

theorem backward (g : Layout x V E) (h : Ok x V E l t s) (hm : erase x = false) :
    Profile V E (low x s) (capacity x) (back x s) := by
  have hp := forward g h hm
  have ht : ∀ v ∈ V, low x s v + high x s v = height x + 1 :=
    fun v hv => Nat.add_sub_of_le (h.valid.bound v hv)
  refine ⟨g.pos,g.ends,fun _ he => by rw [back,abs_neg]; exact h.valid.net_le he,?_,?_⟩
  · intro e he hn
    obtain ⟨hx,hy⟩ := g.ends _ he
    have := ht _ hx
    have := ht _ hy
    unfold back at hn
    have := hp.backward _ he (by omega)
    omega
  · intro e he hn
    obtain ⟨hx,hy⟩ := g.ends _ he
    have := ht _ hx
    have := ht _ hy
    unfold back at hn
    have := hp.forward _ he (by omega)
    omega

theorem erase_close (g : Layout x V E) (h : Ok x V E l t s)
    (hm : erase x) (he : e ∈ E) (hn : e ∉ channels (sent s)) :
    low x s e.2.1 ≤ low x s e.2.2+1 ∧ low x s e.2.2 ≤ low x s e.2.1+1 := by
  have hh := ((h.actions.erased g hm).2 _ he).mpr hn
  have ha : ∀ d : Bool, avail x (flow s) (e,d) :=
    fun d => by simp [avail,openD,hm,hh]
  exact ⟨(h.valid.labels _ he (ha true)).1,(h.valid.labels _ he (ha false)).1⟩

theorem erased (g : Layout x V E) (h : Ok x V E l t s) (hm : erase x)
    (hc : Closed U F) (he : F ⊆ E) (hn : ∀ e ∈ F, e ∉ channels (sent s)) :
    Profile U F (high x s) 1 (fun _ => 0) ∧ Profile U F (low x s) 1 (fun _ => 0) := by
  have hz := fun e he' => erase_close g h hm (he he') (hn e he')
  constructor <;> refine ⟨by decide,hc,by intros; simp,?_,?_⟩ <;>
    intro e he' _ <;> have hh := hz e he' <;> unfold low at hh <;> first
      | exact hh.1
      | exact hh.2
      | unfold high; omega

theorem flow_back (x : Settings) (s : State) (E : Edges) (A : Verts) :
    flowOut E (back x s) A = -test x E (flow s) (grad (indic A)) := by
  simp [flowOut,back,test,neg_mul,sum_neg_distrib]

end WM.Route.Cut
