import WeightedMatching.Scale.Basic

/-!
# Forest interpolation (§4.6)

An edge joining distinct labels shifts the first component so that the new
edge has the prescribed difference, then renames the component. Edges already
within a component have no effect. The labels depend only on the endpoints
and order. This lets the very same traversal compute prices and cut columns.
-/
namespace WM.Tree
open Scale
noncomputable section

structure Ends (ι V : Type) where
  tail : ι → V
  head : ι → V

variable {ι V : Type}

def Ends.B (D : Ends ι V) (p : Vec V) : Vec ι := fun e => p (D.tail e) - p (D.head e)

abbrev Table (V : Type) := (V → V) × Vec V

def initial : Table V := (id,fun _ => 0)

variable [DecidableEq V] (D : Ends ι V)

def join (a : V → V) (u v : V) : V → V :=
  fun i => if a i = a u then a v else a i

def align (a : V → V) (p : Vec V) (u v : V) (x : ℝ) : Vec V :=
  fun i => if a i = a u ∧ a u ≠ a v then p i + (x - (p u - p v)) else p i

def link (x : Vec ι) (t : Table V) (e : ι) : Table V :=
  (join t.1 (D.tail e) (D.head e), align t.1 t.2 (D.tail e) (D.head e) (x e))

def labels (l : List ι) := l.foldl (fun a e => join a (D.tail e) (D.head e)) id

def interpolate (l : List ι) (x : Vec ι) := (l.foldl (link D x) initial).2

variable {D} {a : V → V} {u v i j : V} {p : Vec V} {l : List ι} {e : ι}

@[simp] theorem labels_nil : labels D [] = id := rfl
@[simp] theorem interpolate_nil (x : Vec ι) : interpolate D [] x = fun _ => 0 := rfl

theorem labels_snoc (l : List ι) (e : ι) :
    labels D (l ++ [e]) = join (labels D l) (D.tail e) (D.head e) := by
  simp [labels,List.foldl_append]

theorem table_labels (x : Vec ι) (l : List ι) :
    (l.foldl (link D x) initial).1 = labels D l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [labels_snoc, List.foldl_append]
    exact congrArg (fun a => join a (D.tail e) (D.head e)) ih

theorem interpolate_snoc (l : List ι) (e : ι) (x : Vec ι) :
    interpolate D (l ++ [e]) x =
      align (labels D l) (interpolate D l x) (D.tail e) (D.head e) (x e) := by
  unfold interpolate
  rw [List.foldl_append, ← table_labels (D:=D) x l]
  rfl

theorem join_equal (a : V → V) (u v : V) : join a u v u = join a u v v := by
  by_cases h : a v = a u <;> simp [join,h]

theorem join_old (h : a i = a j) (u v : V) : join a u v i = join a u v j := by
  simp only [join,h]

theorem align_old (h : a i = a j) (u v : V) (p : Vec V) (x : ℝ) :
    align a p u v x i - align a p u v x j = p i - p j := by
  unfold align
  rw [h]
  split <;> ring

theorem labels_connected (he : e ∈ l) : labels D l (D.tail e) = labels D l (D.head e) := by
  induction l using List.reverseRecOn with
  | nil => simp at he
  | append_singleton l f ih =>
    rw [labels_snoc]
    rcases List.mem_append.mp he with he | he
    · exact join_old (ih he) _ _
    · obtain rfl := List.mem_singleton.mp he
      exact join_equal _ _ _

theorem preserve (x : Vec ι) (he : e ∈ l) (t : List ι) :
    D.B (interpolate D (l ++ t) x) e = D.B (interpolate D l x) e := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t f ih =>
    rw [← List.append_assoc, interpolate_snoc, ← ih]
    exact align_old (labels_connected (D := D) (List.mem_append_left t he)) _ _ _ _

theorem same_distance (p z : Vec V) (a : V → V)
    (h : ∀ i j, a i = a j → p i - p j = z i - z j)
    (u v i j : V) (he : join a u v i = join a u v j) :
    align a p u v (z u - z v) i - align a p u v (z u - z v) j = z i - z j := by
  by_cases hij : a i = a j
  · rw [align_old hij, h _ _ hij]
  by_cases hu : a i = a u
  · have hj : a j ≠ a u := fun hj => hij (hu.trans hj.symm)
    have hjv : a j = a v := by simpa [join, hu,hj] using he.symm
    have hne : a u ≠ a v := fun heq => hj (hjv.trans heq.symm)
    simp only [align, if_pos (And.intro hu hne), if_neg (not_and_of_not_left _ hj)]
    linarith only [h i u hu, h j v hjv]
  · have hj : a j = a u := by
      by_contra hj
      exact hij (by simpa [join,hu,hj] using he)
    have hiv : a i = a v := by simpa [join,hu,hj] using he
    have hne : a u ≠ a v := fun heq => hu (hiv.trans heq.symm)
    simp only [align, if_pos (And.intro hj hne), if_neg (not_and_of_not_left _ hu)]
    linarith only [h i v hiv, h j u hj]

theorem interpolate_exact (z : Vec V) (he : e ∈ l) :
    D.B (interpolate D l (D.B z)) e = D.B z e := by
  suffices ∀ i j, labels D l i = labels D l j →
      interpolate D l (D.B z) i - interpolate D l (D.B z) j = z i - z j from
    this _ _ (labels_connected he)
  clear he
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l f ih =>
    rw [interpolate_snoc, labels_snoc]
    exact same_distance _ _ _ ih _ _

end
end WM.Tree
