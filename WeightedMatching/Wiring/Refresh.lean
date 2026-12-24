import WeightedMatching.Wiring.Basic
namespace WM.Wiring
open Cable Finset
open Atlas (Chart Regular)
open Layer (Arc SetE key L R)
open Oracle (Arcs Lists)
open Canopy (Stack Levels)
noncomputable section

def first (d : ℕ) (a : Params) (l : Arcs) := fill d l (build a)
def refresh (d : ℕ) (a : Params) (t : Layer.Index) (l : List ℕ) :=
  first d a (Layer.select a.1.1 t l).2

variable {s : Scene} {d w n k : ℕ} {l : Arcs} {E H F : SetE}
    {e : Arc} {C K : Chart} {z : Scale.Vec ℕ} {x : Stack} {p : Delta.Prices}
    {t : Layer.Index} {B : Layer.Base} {r : List ℕ} {u : Notify.Log}
theorem touched (h : Layer.Current B n H t) (hw : r.toFinset ⊆ B.X) (e : Arc) :
    e ∈ (Layer.select n t r).2 ↔ e ∈ H ∧ (L e ∈ r ∨ R e ∈ r) := by
  have hu : ∀ e ∈ Layer.raw n t r, e ∈ B.E :=
    fun e he => (Layer.mem_touch.mp ((h.mem_raw hw e).mp he)).1
  have hb : Trie.Bounded n key (Layer.raw n t r) := fun e he => h.edges _ (hu _ he)
  have hk : Trie.Keyed key (Layer.raw n t r) := fun e he f hf => B.keys _ (hu e he) _ (hu f hf)
  simp only [Layer.select,Layer.entries,List.mem_filter,Trie.mem_unique hb hk,h.mem_raw hw,
    Layer.mem_touch,List.mem_toFinset]
  by_cases he : e ∈ B.E
  · rw [h.test _ he]; tauto
  · have : e ∉ H := fun he' => he (h.sub he')
    tauto

theorem first_fine (hs : C.Sound) (hw : room w C.n) (ht : C.top<2^Atlas.next C.n)
    (hr : Regular C.n C.k C.a.H) (hx : Levels C.B C.k C.n C.h C.a C.p x)
    (hl : ∀ e ∈ l, e ∈ C.a.H) (p : Delta.Prices) (d : ℕ) :
    Fine w (width C.h) d (first d ((C.n,C.h),x,p) l) := by
  apply fill_fine hw hr hl
  intro e he; rw [build_eq hs hx p (hl e he)]
  exact line_fits hs hw ht (hl e he) _

theorem initial (hs : C.Sound) (hr : Regular C.n C.k C.a.H)
    (hx : Levels C.B C.k C.n C.h C.a C.p x) (hl : Lists C.a.H l) (hb : s d=blank)
    (p : Delta.Prices) :
    Wired C ∅ (Delta.price C.n p) (applyLog (first d ((C.n,C.h),x,p) l) s d) := by
  unfold Wired; rw [union_empty]
  apply filled hr.keys (fun _ h => hl.mem.mp h)
  · intro e he; rw [edge,if_pos (hl.mem.mp he),build_eq hs hx p (hl.mem.mp he)]
  · exact fun _ he hn => False.elim (hn (hl.mem.mpr he))
  · intro i _; rw [hb]; rfl

theorem contained (hf : Notify.Frame C K u) (hb : K.B=C.B) : u.1.toFinset ⊆ K.B.X :=
  hb.symm ▸ (show u.1.toFinset ⊆ C.B.X from fun _ he => hf.valid.sub _ (List.mem_toFinset.mp he))

theorem refresh_fine (hs : K.Sound) (hw : room w K.n) (ht : K.top<2^Atlas.next K.n)
    (hr : Regular K.n K.k K.a.H) (hx : Levels K.B K.k K.n K.h K.a K.p x)
    (hi : Layer.Current K.B K.n K.a.H t) (hu : r.toFinset ⊆ K.B.X)
    (p : Delta.Prices) (d : ℕ) :
    Fine w (width K.h) d (refresh d ((K.n,K.h),x,p) t r) :=
  first_fine hs hw ht hr hx (fun e he => ((touched hi hu e).mp he).1) p d

theorem refreshed (hs : K.Sound) (hr : Regular K.n K.k (K.a.H ∪ F))
    (hx : Levels K.B K.k K.n K.h K.a K.p x) (hi : Layer.Current K.B K.n K.a.H t)
    (hf : Notify.Frame C K u) (hb : K.B=C.B) (hh : K.h=C.h) (hn : K.n=C.n)
    (hm : K.a.H ⊆ C.a.H) (hd : Disjoint C.a.H F)
    (ho : Shows (K.a.H ∪ F) (edge C (Delta.price K.n p)) (s d)) :
    Wired K F (Delta.price K.n p) (applyLog (refresh d ((K.n,K.h),x,p) t u.1) s d) := by
  have ht := touched hi (contained hf hb)
  refine filled hr.keys (fun e he => mem_union_left _ ((ht e).mp he).1) ?_ ?_ ho.2
  · intro e he; have he' := ((ht e).mp he).1
    rw [edge,if_pos he',build_eq hs hx p he']
  intro e he hout
  rw [ho.1 e he,edge,edge]
  rcases mem_union.mp he with he|he
  · have ht' := not_or.mp fun h => hout ((ht e).mpr ⟨he,h⟩)
    have ha := K.B.ends _ (hs.sub he)
    rw [hb] at ha
    rw [if_pos he,if_pos (hm he)]
    exact (Cable.equal hf hh hn ha.1 ha.2 ht'.1 ht'.2 _).symm
  · have hh' := disjoint_left.mp hd.symm he
    rw [if_neg hh',if_neg (fun h => hh' (hm h))]

@[simp] theorem first_length (d : ℕ) (a : Params) (l : Arcs) :
    (first d a l).length=l.length := List.length_map _
theorem refresh_length (hi : Layer.Current B n H t) (hu : r.toFinset ⊆ B.X)
    (d h : ℕ) (x : Stack) (p : Delta.Prices) :
    (refresh d ((n,h),x,p) t r).length ≤ Save.bill (Partition.weight B) r := by
  rw [refresh,first_length]; exact (Partition.visit hi hu).output
end
end WM.Wiring
