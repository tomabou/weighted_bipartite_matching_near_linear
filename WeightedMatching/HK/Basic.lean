import WeightedMatching.RAM.Amortized

/-!
# Unweighted perfect matching by bounded-label search

A label is stored at each left vertex. The label of a right vertex is
zero if uncovered and the label of its mate otherwise. An admissible
arc goes strictly downhill. Swapping immediately gives the previously
free left vertex a mate. A frame records how to undo that swap.

In the first pass a retreat increments the label and resets the cursor.
In a final search labels mark visited vertices, and a retreat keeps both
the mark and the exhausted cursor.
-/
namespace WM.HK
open Machine

abbrev Node (W : Type) := ℕ × Edges W × Edges W
abbrev RAM (W : Type) := Buffer (Node W) × Buffer (Option (Edge W))
abbrev Frame (W : Type) := Edge W × Edge W
abbrev Stack (W : Type) := List (Frame W)
abbrev Control (W : Type) := List ℕ × List ℕ × Stack W
abbrev Event (W : Type) := Control W ⊕ List ℕ
abbrev Mode := Bool × ℕ

variable {W : Type}

def label (s : RAM W) (u : ℕ) := (s.1 u).1
def rest (s : RAM W) (u : ℕ) := (s.1 u).2.1
def row (s : RAM W) (u : ℕ) := (s.1 u).2.2
def rank (s : RAM W) (v : ℕ) := (s.2 v).elim 0 (fun e => label s (src e))

def node (s : RAM W) (u : ℕ) (h : ℕ) (r : Edges W) : RAM W :=
  (put s.1 u (h,r,row s u),s.2)
def cut (s : RAM W) (u : ℕ) : RAM W := node s u (label s u) (rest s u).tail
def raise (s : RAM W) (u : ℕ) : RAM W := node s u (label s u+1) (row s u)
def occupy (s : RAM W) (e : Edge W) : RAM W := (s.1,put s.2 (dst e) (some e))

def mark (s : RAM W) (u : ℕ) : RAM W := node s u 1 (rest s u)
def enter (mode : Mode) (s : RAM W) (u : ℕ) : RAM W :=
  if mode.1 then mark s u else s
def retreat (mode : Mode) (s : RAM W) (u : ℕ) : RAM W :=
  if mode.1 then s else raise s u

/-- The logical matching and its array of mates. The contract constrains
only the first r cells. -/
structure Stored (G : Instance W) (s : RAM W) (M : Edges W) : Prop where
  valid : Matching G.edges M
  atRight : ∀ v < G.r, ∀ e, s.2 v = some e ↔ e ∈ M ∧ dst e = v

structure Rows (G : Instance W) (s : RAM W) : Prop where
  present : ∀ e ∈ G.edges, e ∈ row s (src e)
  sound : ∀ u < G.l, ∀ e ∈ rest s u, e ∈ G.edges ∧ src e = u
  all : ∀ u < G.l, ∀ e ∈ row s u, e ∈ G.edges ∧ src e = u
  small : ∀ u < G.l, (rest s u).length ≤ (row s u).length
  sum : ∑ u ∈ Finset.range G.l, (row s u).length ≤ G.m

/-- The current arcs condition is expressed positively. Any edge still
admissible must still be in the cursor. -/
structure Labels (G : Instance W) (s : RAM W) (m : Mode) : Prop where
  bound : ∀ u < G.l, label s u ≤ m.2
  slope : ∀ e ∈ G.edges, label s (src e) ≤ rank s (dst e) + 1
  active : ∀ e ∈ G.edges, rank s (dst e) < label s (src e) → e ∈ rest s (src e)
  virgin : m.1 → ∀ u < G.l, label s u = 0 → rest s u = row s u

structure Ready (G : Instance W) (s : RAM W) (m : Mode) (M : Edges W) : Prop where
  stored : Stored G s M
  rows : Rows G s
  labels : Labels G s m

structure Free (G : Instance W) (M : Edges W) (us : List ℕ) : Prop where
  nodup : us.Nodup
  space : ∀ u ∈ us, u < G.l ∧ u ∉ M.map src
  count : M.length + us.length = G.l

def creditAt (s : RAM W) (H u : ℕ) :=
  (H-label s u)*((row s u).length+1)+(rest s u).length
def credit (G : Instance W) (s : RAM W) (H : ℕ) :=
  ∑ u ∈ Finset.range G.l, creditAt s H u
def initialCredit (m l H : ℕ) := H*(m+l)+m

variable {s : RAM W} {i j u v h : ℕ} {e a : Edge W} {r : Edges W}
@[simp] theorem label_node : label (node s i h r) j = if j = i then h else label s j := by
  by_cases hj : j = i <;> simp [label,node,put,hj]

@[simp] theorem rest_node : rest (node s i h r) j = if j = i then r else rest s j := by
  by_cases hj : j = i <;> simp [rest,node,put,hj]

@[simp] theorem row_node : row (node s i h r) j = row s j := by
  by_cases hj : j = i <;> simp [row,node,put,hj]

@[simp] theorem label_cut : label (cut s u) j = label s j := by
  by_cases hj : j = u <;> simp [cut,hj]

@[simp] theorem rank_cut : rank (cut s u) v = rank s v := by
  unfold rank
  change (s.2 v).elim _ _ = _
  simp only [label_cut]

@[simp] theorem label_occupy : label (occupy s e) j = label s j := rfl
@[simp] theorem rest_occupy : rest (occupy s e) j = rest s j := rfl
@[simp] theorem row_occupy : row (occupy s e) j = row s j := rfl

@[simp] theorem rank_occupy :
    rank (occupy s e) v = if v = dst e then label s (src e) else rank s v := by
  by_cases hv : v = dst e <;> simp [rank,occupy,put,hv,label]

theorem rank_match (h : s.2 v = some e) : rank s v = label s (src e) := by simp [rank,h]
theorem rank_empty (h : s.2 v = none) : rank s v = 0 := by simp [rank,h]

theorem rank_node_mono (hi : label s i ≤ h) :
    rank s v ≤ rank (node s i h r) v := by
  cases hv : s.2 v with
  | none => rw [rank_empty hv,rank_empty (show (node s i h r).2 v = none from hv)]
  | some a =>
    rw [rank_match hv,rank_match (show (node s i h r).2 v = some a from hv),label_node]
    split
    · rename_i he
      rw [he]; exact hi
    · exact le_rfl

end WM.HK
