import WeightedMatching.Tree.Kernel
import WeightedMatching.Tree.Projection

/-! Simulation of forest interpolation by the list-of-records program. -/
namespace WM.Tree
open Scale
noncomputable section

variable {ι : Type} {l : List ι}

structure Encoding (ι : Type) where
  key : ι → ℕ
  ends : Ends ι ℕ
  c : Vec ι
  w : Vec ι

namespace Encoding
variable (A : Encoding ι)

def arc (e : ι) : Arc ℝ := ((A.key e,A.ends.tail e,A.ends.head e,A.c e),A.w e)
def input (l : List ι) (g : Charges ℝ) : KernelIn ℝ := (l.map A.arc,g)

def prices (f : Option ℕ) (e : ι) : ℝ :=
  f.elim (A.c e) (fun i => if i = A.key e then 1 else 0)

def Includes (vs : List ℕ) (l : List ι) :=
  ∀ e ∈ l, A.ends.tail e ∈ vs ∧ A.ends.head e ∈ vs

def UniqueKeys (l : List ι) := ∀ e ∈ l, ∀ f ∈ l, A.key e = A.key f → e = f

end Encoding

def store (vs : List ℕ) (a : ℕ → ℕ) (p : Vec ℕ) : Records ℝ :=
  vs.map fun i => (i,a i,p i)

variable {A : Encoding ι} {vs : List ℕ} {a : ℕ → ℕ} {p : Vec ℕ}

theorem find_store {i : ℕ} (hi : i ∈ vs) : K.lookup (store vs a p) i = (a i,p i) := by
  let f := fun (s : ℕ × ℝ) (v : ℕ) => if v = i then (a v,p v) else s
  have h : ∀ (l : List ℕ) (s : ℕ × ℝ), i ∈ l ∨ s = (a i,p i) →
      l.foldl f s = (a i,p i) := by
    intro l s hs
    induction l generalizing s with
    | nil => simpa using hs
    | cons x xs ih =>
      apply ih
      by_cases hx : x = i
      · exact Or.inr (by simp [f,hx])
      · simp only [List.mem_cons, Ne.symm hx,false_or] at hs
        simpa [f,hx] using hs
  simp only [K.lookup,store,List.foldl_map,decide_eq_true_eq]
  exact h _ _ (Or.inl hi)

theorem lookup_value {i : ℕ} (hi : i ∈ vs) : K.val (store vs a p) i = p i :=
  congrArg Prod.snd (find_store hi)

theorem attach_store (u v : ℕ) (x : ℝ) :
    K.attach (store vs a p) ((a u,p u),(a v,p v)) x =
      store vs (join a u v) (align a p u v x) := by
  unfold K.attach
  simp only [decide_eq_true_eq]
  split
  · rename_i he
    simp only [store]
    apply List.map_congr_left
    intro i _
    by_cases hi : a i = a u <;> simp [join,align,he,hi]
  · rename_i he
    simp only [store,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i _
    by_cases hi : a i = a u <;> simp [join,align,hi,he,K.update]

theorem connect_store {e : ι} (he : A.ends.tail e ∈ vs ∧ A.ends.head e ∈ vs)
    {f : Option ℕ} {x : ℝ} (hx : A.prices f e = x) :
    K.connect f (store vs a p) (A.arc e) =
      store vs (join a (A.ends.tail e) (A.ends.head e))
        (align a p (A.ends.tail e) (A.ends.head e) x) := by
  have hcost : K.data f (A.arc e) = x := by
    rw [← hx]
    cases f <;> simp [Encoding.arc,Encoding.prices,K.data,wt,number]
  rw [K.connect,hcost]
  simp only [Encoding.arc,src,dst,find_store he.1,find_store he.2]
  exact attach_store _ _ _

theorem build_store (hl : A.Includes vs l) (f : Option ℕ) (x : Vec ι)
    (hx : ∀ e ∈ l, A.prices f e = x e) :
    K.build (l.map A.arc) vs f =
      store vs (labels A.ends l) (interpolate A.ends l x) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have he : e ∈ l ++ [e] := by simp
    have hr : K.build (l.map A.arc) vs f = _ :=
      ih (fun _ h => hl _ (List.mem_append_left _ h))
        (fun _ h => hx _ (List.mem_append_left _ h))
    rw [labels_snoc, interpolate_snoc, List.map_append, List.map_singleton]
    unfold K.build at *
    rw [List.foldl_append, hr]
    exact connect_store (hl _ he) (hx _ he)

theorem price_store (hl : A.Includes vs l) :
    K.build (l.map A.arc) vs none =
      store vs (labels A.ends l) (interpolate A.ends l A.c) :=
  build_store hl none A.c (fun _ _ => rfl)

theorem cut_store [DecidableEq ι] (hl : A.Includes vs l) (hu : A.UniqueKeys l) {f : ι} (hf : f ∈ l) :
    K.build (l.map A.arc) vs (some (A.key f)) =
      store vs (labels A.ends l) (column A.ends l f) := by
  apply build_store hl _ (unit f)
  intro e he
  have h : A.key f = A.key e ↔ f = e := ⟨hu f hf e he,congrArg A.key⟩
  simp [Encoding.prices,unit,h]

theorem keys_spec (I : KernelIn ℝ) (i : ℕ) :
    i ∈ K.keys I ↔ i ∈ I.2.map Prod.fst ∨ ∃ e ∈ I.1, src e.1 = i ∨ dst e.1 = i := by
  suffices ∀ (l : List (Arc ℝ)) (vs : List ℕ),
      i ∈ l.foldl (fun a e => src e.1 :: dst e.1 :: a) vs ↔
      i ∈ vs ∨ ∃ e ∈ l, src e.1 = i ∨ dst e.1 = i from this _ _
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro vs
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [eq_comm (a:=i) (b:=src e.1),eq_comm (a:=i) (b:=dst e.1)]
    simp only [or_assoc,or_comm]

theorem keys_include (A : Encoding ι) (l : List ι) (g : Charges ℝ) :
    A.Includes (K.keys (A.input l g)) l := by
  intro e he
  constructor
  · exact (keys_spec _ _).mpr (Or.inr ⟨A.arc e,List.mem_map_of_mem he,Or.inl rfl⟩)
  · exact (keys_spec _ _).mpr (Or.inr ⟨A.arc e,List.mem_map_of_mem he,Or.inr rfl⟩)

end
end WM.Tree
