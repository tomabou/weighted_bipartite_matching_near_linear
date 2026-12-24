import WeightedMatching.Repair.Lower

/-! All levels are ordered from the top downward. A repeated suffix
shares one immutable table. The weights in the potential are powers of
two in the number of levels below the current one. -/
namespace WM.Route.Repair
open Cut Finset Tally

abbrev Stack := List Level
def credit : Stack → ℕ
  | [] => 0
  | a::l => 2^l.length*count a+credit l

inductive StackOK (p : Rule) (V : Verts) (E : Edges) (m γ : Mass) : ℕ → Stack → Prop
  | nil (j : ℕ) : StackOK p V E m γ j []
  | cons {a : Level} {l : Stack} {j : ℕ} (head : Good p V E m γ j a)
      (tail : StackOK p V E m γ (j+1) l) : StackOK p V E m γ j (a::l)

def Sound (p : Rule) (V : Verts) (E : Edges) (m : Mass) (d : ℕ) (l : Stack) :=
  l.length = d+1 ∧ ∃ γ, StackOK p V E m γ 0 l
def repeatLevel (i : ℕ) (a : Level) : Stack := List.replicate (i+1) a
def newStack (d : ℕ) (a : Bag) := repeatLevel d (emptyLevel a)
def raise (n : ℕ) (l : Stack) (v i : ℕ) := l.map fun a => plus n a v i
def insertEdge (n : ℕ) (l : Stack) (e : Edge) := l.map fun a => addEdge n a e
def removeEdge (n : ℕ) (l : Stack) (e : Edge) := l.map fun a => dropEdge n a e
def cutStack (n : ℕ) (l : Stack) (w : List ℕ) :=
  ((l.map fun a => (divide n a w).1),l.map fun a => (divide n a w).2)

variable {p : Rule} {V U : Verts} {E : Edges} {m γ : Mass} {v i j k d g : ℕ}
  {l : Stack} {a : Level} {b : Bag} {e : Edge} {w : List ℕ}

theorem StackOK.head (h : StackOK p V E m γ j (a::l)) : Good p V E m γ j a := by
  cases h; assumption
theorem StackOK.tail (h : StackOK p V E m γ j (a::l)) : StackOK p V E m γ (j+1) l := by
  cases h; assumption

theorem StackOK.repeat (hp : Rules p g d) (ha : Good p V E m γ j a) (i : ℕ) :
    StackOK p V E m γ j (repeatLevel i a) := by
  induction i generalizing j with
  | zero => exact .cons ha (.nil _)
  | succ i ih =>
    rw [repeatLevel,List.replicate_succ]
    exact .cons ha (ih (ha.inherit hp (Nat.le_succ _)))

theorem StackOK.ext (h : StackOK p V E m γ j l) {m' : Mass} (hm : ∀ v ∈ V, m' v = m v) :
    StackOK p V E m' γ j l := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons (ha.ext hm fun _ _ => rfl) ih

theorem StackOK.map (h : StackOK p V E m γ j l) {F : Edges} {m' γ' : Mass}
    {f : Level → Level} (hd : j+l.length ≤ d+1) (b : ℕ)
    (hf : ∀ i, i ≤ d → ∀ a, Good p V E m γ i a →
      Good p U F m' γ' i (f a) ∧ count (f a) ≤ count a+b) :
    StackOK p U F m' γ' j (l.map f) ∧ credit (l.map f)+b ≤ credit l + 2^l.length*b := by
  induction h with
  | nil => exact ⟨.nil _,by simp [credit]⟩
  | @cons a l j ha _ ih =>
    rw [List.length_cons] at hd
    obtain ⟨hh,hc⟩ := hf j (by omega) a ha
    obtain ⟨ht,hr⟩ := ih (by omega)
    refine ⟨.cons hh ht,?_⟩
    have := Nat.mul_le_mul_left (2^l.length) hc
    rw [List.map_cons,credit,List.length_map,credit,List.length_cons,pow_succ]
    ring_nf at *; omega

theorem Sound.ext (h : Sound p V E m d l) {m' : Mass} (hm : ∀ v ∈ V, m' v = m v) :
    Sound p V E m' d l := by
  obtain ⟨he,γ,hh⟩ := h; exact ⟨he,γ,hh.ext hm⟩

theorem Sound.raise (h : Sound p V E m d l) (hp : Rules p g d)
    (hu : V ⊆ U) (hf : Fit (bitsOf p) U) (hv : v ∈ U) (i : ℕ) :
    Sound p U E (growMass V m v i) d (Repair.raise (bitsOf p) l v i) ∧
      credit (Repair.raise (bitsOf p) l v i) ≤ credit l+2^(d+1)*i := by
  obtain ⟨he,γ,hh⟩ := h
  obtain ⟨h1,h2⟩ := hh.map (d := d) (f := fun a => plus (bitsOf p) a v i) (by omega) i
    (fun _ _ _ ha => (ha.plus hp hu hf hv i).imp_right le_of_eq)
  rw [he] at h2
  exact ⟨⟨(List.length_map _).trans he,_,h1⟩,(Nat.le_add_right _ _).trans h2⟩

theorem Sound.insert (h : Sound p V E m d l) (hf : Journal.Fit (bitsOf p) (insert e E)) (he : e ∉ E) :
    Sound p V (insert e E) m d (insertEdge (bitsOf p) l e) ∧
      credit (insertEdge (bitsOf p) l e) ≤ credit l := by
  obtain ⟨hl,γ,hh⟩ := h
  obtain ⟨h1,h2⟩ := hh.map (d := d) (f := fun a => addEdge (bitsOf p) a e) (by omega) 0
    (fun _ _ _ ha => ⟨ha.add hf he,le_rfl⟩)
  rw [mul_zero,add_zero] at h2; exact ⟨⟨(List.length_map _).trans hl,γ,h1⟩,h2⟩

theorem Sound.erase (h : Sound p V E m d l) (hp : Rules p g d) (he : e ∈ E) :
    Sound p V (E.erase e) m d (removeEdge (bitsOf p) l e) ∧
      credit (removeEdge (bitsOf p) l e) ≤ credit l+2^(d+1)*(2*loadAt p d) := by
  obtain ⟨hl,γ,hh⟩ := h
  obtain ⟨h1,h2⟩ := hh.map (d := d) (f := fun a => dropEdge (bitsOf p) a e)
    (by omega) (2*loadAt p d) (fun _ hi _ ha => ha.drop hp hi he)
  rw [hl] at h2
  exact ⟨⟨(List.length_map _).trans hl,γ,h1⟩,(Nat.le_add_right _ _).trans h2⟩

theorem Sound.divide (h : Sound p V E m d l) (hn : w.Nodup) (hs : w.toFinset ⊆ V)
    (hl : Intact E (V \ w.toFinset)) (hr : Intact E w.toFinset) :
    let b := cutStack (bitsOf p) l w
    Sound p (V \ w.toFinset) (induced E (V \ w.toFinset)) m d b.1 ∧
    Sound p w.toFinset (induced E w.toFinset) m d b.2 ∧ credit b.1+credit b.2 = credit l := by
  obtain ⟨he,γ,hh⟩ := h
  have hu : ∀ j l, StackOK p V E m γ j l →
      let b := cutStack (bitsOf p) l w
      StackOK p (V \ w.toFinset) (induced E (V \ w.toFinset)) m γ j b.1 ∧
      StackOK p w.toFinset (induced E w.toFinset) m γ j b.2 ∧ credit b.1+credit b.2 = credit l := by
    intro j l ht
    induction ht with
    | nil => exact ⟨.nil _,.nil _,rfl⟩
    | @cons a l j ha _ ih =>
      obtain ⟨h1,h2,h3⟩ := ha.divide hn hs hl hr
      refine ⟨.cons h1 ih.1,.cons h2 ih.2.1,?_⟩
      have hh' := ih.2.2
      simp only [cutStack,List.map_cons,credit,List.length_map] at hh' ⊢
      have := congrArg (2^l.length*·) h3
      dsimp only at this; rw [mul_add] at this; omega
  obtain ⟨h1,h2,h3⟩ := hu 0 l hh
  exact ⟨⟨(List.length_map _).trans he,γ,h1⟩,⟨(List.length_map _).trans he,γ,h2⟩,h3⟩

@[simp] theorem length_repeat (i : ℕ) (a : Level) : (repeatLevel i a).length = i+1 :=
  List.length_replicate

theorem repeat_credit (i : ℕ) (a : Level) :
    credit (repeatLevel i a)+count a = 2^(i+1)*count a := by
  induction i with
  | zero => change credit [a]+_ = _; simp [credit,two_mul]
  | succ i ih =>
    rw [repeatLevel,List.replicate_succ,← repeatLevel,credit,length_repeat,add_assoc,ih]
    ring

theorem init (hp : Rules p g d) (h : Rep (bitsOf p) b V m) (E : Edges) :
    Sound p V E m d (newStack d b) ∧ credit (newStack d b) ≤ 2^(d+1)*b.1 :=
  ⟨⟨length_repeat _ _,m,StackOK.repeat hp (beginLevel hp h E m 0) d⟩,
    (Nat.le_add_right _ _).trans (repeat_credit d (emptyLevel b)).le⟩

end WM.Route.Repair
