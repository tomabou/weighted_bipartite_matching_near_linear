import WeightedMatching.Flow.Transpose
namespace WM.Flow
open Scale Finset Node
open Atlas (Chart high low)
open Canopy (Stack)
open Save (amount Gains addGain)
noncomputable section

abbrev Change := ℕ × ℝ
abbrev Changes := List Change
def applyOne (n : ℕ) (g : Gains) (e : Change) := addGain n g e.1 e.2
def applyAll (n : ℕ) (g : Gains) (l : Changes) := l.foldl (applyOne n) g
def legal (n : ℕ) (l : Changes) := ∀ e ∈ l, e.1 < 2^n
def effect (q : Vec ℕ) (l : Changes) := (l.map fun e => q e.1*e.2).sum
def replace (u : ℕ) (a b : Record) : Changes :=
  [(u,0-a.2.1),(a.2.2,a.2.1),(u,b.2.1),(b.2.2,0-b.2.1)]
def change (n h : ℕ) (x y : Stack) (u : ℕ) :=
  replace u (record (inspect n h x u)) (record (inspect n h y u))
def changes (n h : ℕ) (x y : Stack) (l : List ℕ) := l.flatMap (change n h x y)
def Moved (C K : Chart) (l : Changes) :=
  legal (Atlas.next C.n) l ∧ ∀ q, expression K q=expression C q+effect q l
def Baseline (C K : Chart) (l : Changes) :=
  legal (Atlas.next C.n) l ∧ ∀ q, base K.n K.B.X K.a.g K.top q=base C.n C.B.X C.a.g C.top q+effect q l

variable {C K : Chart} {v u n : ℕ} {g : Gains} {l m : Changes}

theorem plus_one (hv : v < 2^n) (g : Gains) (d : ℝ) (q : Vec ℕ) :
    gain n (addGain n g v d) q=gain n g q+q v*d := by
  rw [gain,gain,dot,dot,sum_congr rfl (fun u hu =>
    congrArg (q u*·) (Save.price_add hv (mem_range.mp hu) g d))]
  simp [mul_add,mul_ite,sum_add_distrib,hv]

theorem legal_append : legal n (l++m) ↔ legal n l ∧ legal n m := by
  simp [legal,or_imp,forall_and]
theorem effect_append (q : Vec ℕ) (l m : Changes) : effect q (l++m)=effect q l+effect q m := by
  simp [effect]
theorem plus_all (hl : legal n l) (g : Gains) (q : Vec ℕ) :
    gain n (applyAll n g l) q=gain n g q+effect q l := by
  induction l generalizing g with
  | nil => simp [effect,applyAll]
  | cons a l ih =>
    change gain n (applyAll n (addGain n g a.1 a.2) l) q=_
    rw [ih (fun _ hm => hl _ (List.mem_cons_of_mem a hm)),plus_one (hl a List.mem_cons_self)]
    simp [effect,add_assoc]

theorem Moved.carries (h : Moved C K l) (hn : K.n=C.n) (hg : Carries C g) :
    Carries K (applyAll (Atlas.next C.n) g l) := by
  rw [Carries,hn]; funext q
  rw [plus_all h.1,show gain (Atlas.next C.n) g=expression C from hg,h.2]

theorem replace_length (u : ℕ) (a b : Record) : (replace u a b).length=4 := rfl
theorem replace_legal {a b : Record} (hu : u<2^n) (ha : a.2.2<2^n) (hb : b.2.2<2^n) :
    legal n (replace u a b) := by simp [legal,replace,hu,ha,hb]
theorem replace_effect (q : Vec ℕ) (u : ℕ) (a b : Record) :
    effect q (replace u a b)=term q u b-term q u a := by simp [replace,term,effect]; ring
theorem changes_length (n h : ℕ) (x y : Stack) (l : List ℕ) :
    (changes n h x y l).length=4*l.length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [changes,List.flatMap_cons,List.length_append,change,replace_length,← changes,ih,List.length_cons]
    omega

theorem base_add {X : Route.Verts} (hf : Route.Tally.Fit n X) (hv : v<2^n)
    (g : Gains) (top : ℕ) (q : Vec ℕ) (d : ℝ) :
    base n X (addGain n g v d) top q=base n X g top q+q (if v ∈ X then top else v)*d := by
  rw [base,base,extra,extra,Save.amount_add hf hv,sum_congr rfl (fun u hu =>
    congrArg (q u*·) (Save.price_add hv (mem_range.mp (mem_sdiff.mp hu).1) g d))]
  by_cases hm : v ∈ X <;> simp [mul_add,mul_ite,sum_add_distrib,hv,hm] <;> ring

end
end WM.Flow
