import WeightedMatching.Cable.Matrix
import WeightedMatching.Oracle.Time
namespace WM.Cable
open Atlas (Chart Picture net)
open Layer (SetE Arc key)
open Scale (Vec)
open Finset Batch Lift
noncomputable section

def axis (e : Arc) := out (key e)
def EmptyAt (E : SetE) (i : ℕ) := ∀ e ∈ E, i≠axis e
def Quiet (E : SetE) (z : Data) := ∀ i, EmptyAt E i → z i=0
def read (z : Data) : Signal Arc := fun e => z (axis e)
def look (T : Picture) (z : Data) : Signal Atlas.Child := fun u => read z (Atlas.encode T u)
def impulse (i : ℕ) (a : ℝ) : Data := fun j => if i=j then Tick.single a else 0
def Shows (E : SetE) (f : Arc → Row) (y : Board) :=
  (∀ e ∈ E, y (axis e)=f e) ∧ ∀ i, EmptyAt E i → y i=[]
def Wired (C : Chart) (F : SetE) (b : Vec ℕ) (y : Board) := Shows (C.a.H ∪ F) (edge C b) y
def Served (E : SetE) (x : Vec Arc) (r : ℝ) (z : Data) :=
  Quiet E z ∧ Motion (net E) x r (read z)
def Price (E : SetE) (q : Oracle.Q) := Served E ((net E).res q.p) q.gamma
def Cut (E : SetE) (q : Oracle.Q) := Served E (Atlas.ends.B q.d) q.J

variable {E F : SetE} {e : Arc} {C : Chart} {T : Picture} {b : Vec ℕ} {y : Board} {z : Data}
  {u : ℕ} {r : ℝ}

theorem axis_ne (e : Arc) : axis e≠0 := out_ne_zero _
theorem axis_inj (h : Atlas.Keyed E) {f : Arc} (he : e ∈ E) (hf : f ∈ E) (ha : axis e=axis f) :
    e=f := h _ he _ hf (out_eq.mp ha)
theorem Quiet.zero (h : Quiet E z) : z 0=0 := h 0 fun e _ => (axis_ne e).symm
theorem Quiet.cur (h : Quiet E z) (u : ℕ) : z (Cable.cur u)=0 := h _ fun e _ => cur_ne_out u (key e)
theorem Quiet.fixed (h : Quiet E z) : z Cable.fixed=0 := h _ fun e _ => (out_ne_fixed (key e)).symm
theorem Quiet.held (h : Quiet (C.children F b) z) (hu : u ∉ C.tree) : z (Cable.held u)=0 := by
  apply h; intro e he
  rcases mem_union.mp he with ha|ha
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    intro hh
    have he := held_eq.mp (show Cable.held u=Cable.held v from hh)
    exact hu (he.symm ▸ hv)
  · obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    exact held_ne_copy u (key v)
theorem Shows.quiet {f : Arc → Row} (h : Shows E f y) (z : Data) : Quiet E (board y z) :=
  fun i hi => by rw [board,h.2 _ hi,pull_nil]
theorem Wired.line (h : Wired C F b y) (he : e ∈ C.a.H) : y (axis e)=Cable.line C b e := by
  rw [h.1 e (mem_union_left _ he),edge,if_pos he]
theorem Wired.copy (h : Wired C F b y) (hd : Disjoint C.a.H F) (he : e ∈ F) :
    y (axis e)=copies (key e) := by
  rw [h.1 e (mem_union_right _ he),edge,if_neg (disjoint_left.mp hd.symm he)]
theorem plus (y : Board) (z x : Data) : board y (z+x)=board y z+board y x := by
  funext v
  have hh (r : Row) : pull (z+x) r=pull z r+pull x r := by
    induction r with
    | nil => simp
    | cons p r ih =>
      simp only [pull_cons,input,Pi.add_apply,Tick.scale_add,ih]
      ac_rfl
  exact hh (y v)

theorem project {x : Vec Arc} {a : Vec Atlas.Child}
    (hk : Atlas.Keyed T.F) (hx : ∀ u, x (Atlas.encode T u)=a u)
    (hs : Served (Atlas.listOf T) x r z) : Motion T.child a r (look T z) := by
  refine ⟨fun u hu => hs.2.good _ (mem_image_of_mem _ hu),
    fun u hu => (hs.2.val _ (mem_image_of_mem _ hu)).trans (hx u),?_⟩
  have hh := hs.2.spent
  change (∑ e ∈ T.child.E.image (Atlas.encode T), e.2 * (read z e).mass)≤r at hh
  rw [sum_image (Atlas.injective hk)] at hh
  exact hh
end
end WM.Cable
