import WeightedMatching.Algorithm

namespace WM.Algo
variable {W : Type} {E M : Edges W} {u : ℕ}

theorem covered_iff : covered M u = true ↔ u ∈ M.map src := by
  suffices ∀ a : Bool, M.foldl (fun b e => b || decide (src e = u)) a = true ↔
      a = true ∨ u ∈ M.map src by simpa [covered] using this false
  intro a
  induction M generalizing a with
  | nil => simp
  | cons e M ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq]
    rw [eq_comm (a := src e), or_assoc]

theorem mate_spec (M : Edges W) (v : ℕ) :
    match mate M v with
    | none => v ∉ M.map dst
    | some m => m ∈ M ∧ dst m = v := by
  let go := fun (a : Option (Edge W)) (e : Edge W) => if decide (dst e = v) then some e else a
  suffices ∀ a, match M.foldl go a with
      | none => a = none ∧ v ∉ M.map dst
      | some m => a = some m ∨ m ∈ M ∧ dst m = v by
    have h := this none
    change match M.foldl go none with
      | none => v ∉ M.map dst
      | some m => m ∈ M ∧ dst m = v
    cases eq : M.foldl go none <;> rw [eq] at h
    · exact h.2
    · exact h.resolve_left (by simp)
  intro a
  induction M generalizing a with
  | nil => cases a <;> simp
  | cons e M ih =>
    rw [List.foldl_cons]
    have h := ih (go a e)
    cases eq : M.foldl go (go a e) <;> rw [eq] at h
    · simp only [go, decide_eq_true_eq] at h
      split at h
      · simp_all
      · simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨h.1, Ne.symm (by assumption), h.2⟩
    · rename_i m
      simp only [go, decide_eq_true_eq] at h
      rcases h with h|⟨hm,hv⟩
      · split at h
        · obtain rfl := Option.some.inj h
          exact Or.inr ⟨List.mem_cons_self, by assumption⟩
        · exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm,hv⟩

variable [LinearOrder W]

/-- The accumulator is either an eligible minimum or a proof that the
prefix seen so far has no eligible row. -/
def Minimum (rs : List (Row W)) (a : Option (Row W)) : Prop :=
  match a with
  | none => ∀ r ∈ rs, eligible r ≠ true
  | some r => r ∈ rs ∧ eligible r = true ∧ ∀ q ∈ rs, eligible q = true → slack r ≤ slack q

theorem select_min {rs : List (Row W)} {a : Option (Row W)}
    (h : Minimum rs a) (r : Row W) : Minimum (r :: rs) (select a r) := by
  cases a with
  | none =>
    by_cases ht : eligible r = true
    · simp only [select, ht, if_true, Option.elim, Minimum]
      refine ⟨List.mem_cons_self,True.intro,?_⟩
      intro q hq he
      rcases List.mem_cons.mp hq with rfl|hq
      · exact le_rfl
      · exact False.elim (h _ hq he)
    · simp only [select, if_neg ht, Minimum]
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ht
      · exact h _ hq
  | some b =>
    obtain ⟨hb,he,hm⟩ := h
    by_cases ht : eligible r = true
    · simp only [select, ht, if_true, Option.elim, decide_eq_true_eq]
      split
      · rename_i hr
        refine ⟨List.mem_cons_of_mem _ hb,he,?_⟩
        intro q hq hq'
        rcases List.mem_cons.mp hq with rfl|hq
        · exact hr
        · exact hm _ hq hq'
      · rename_i hr
        refine ⟨List.mem_cons_self,ht,?_⟩
        intro q hq hq'
        rcases List.mem_cons.mp hq with rfl|hq
        · exact le_rfl
        · exact (le_of_not_ge hr).trans (hm _ hq hq')
    · simp only [select, if_neg ht]
      refine ⟨List.mem_cons_of_mem _ hb,he,?_⟩
      intro q hq hq'
      rcases List.mem_cons.mp hq with rfl|hq
      · exact False.elim (ht hq')
      · exact hm _ hq hq'

theorem closest_min (rs : List (Row W)) : Minimum rs (closest rs) := by
  suffices ∀ (todo past : List (Row W)) (a : Option (Row W)), Minimum past a →
      Minimum (todo.reverse ++ past) (todo.foldl select a) by
    have h := this rs [] none (by simp [Minimum])
    unfold closest
    cases eq : rs.foldl select none <;> simp only [eq, Minimum, List.append_nil, List.mem_reverse] at h <;> exact h
  intro todo
  induction todo with
  | nil => intro past a h; simpa
  | cons x xs ih =>
    intro past a h
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: past) _ (select_min h x)

variable [AddCommGroup W] {c : Edge W → W} {p : Prices W} {F : Forest W}

def row (p : Prices W) (c : Edge W → W) (F : Forest W) (e : Edge W) : Row W :=
  (e, p.slack c e, F.alt (src e), decide (dst e ∈ F.seen))

def board (E : Edges W) (c : Edge W → W) (p : Prices W) (F : Forest W) : Phase W :=
  (p.mu, E.map (row p c F))

omit [LinearOrder W] in
@[simp] theorem eligible_row {e : Edge W} :
    eligible (row p c F e) = true ↔ F.boundary e := by
  simp [eligible, row, path, seen, Forest.boundary, Forest.marked]

omit [LinearOrder W] in
theorem reset_board :
    reset M (board E c p F) = board E c p (Forest.start M) := by
  unfold reset board
  simp only [List.map_map, Function.comp_def]
  congr 2
  funext e
  simp only [row, slack, covered_iff, Forest.start, Finset.notMem_empty, decide_false]

omit [LinearOrder W] in
theorem extend_board (m : Edge W) (Q : Edges W) :
    extend m Q (board E c p F) = board E c p (F.grow m Q) := by
  simp [board, extend, extendRow, row, slack, path, seen, List.map_map, Function.comp_def,
    Forest.grow, Finset.mem_insert]

omit [LinearOrder W] in
theorem shift_row (d : W) (e : Edge W) :
    updateRow d (row p c F e) = row (p.shift F d) c F e := by
  simp only [updateRow, row, Prices.slack, Prices.shift, path, slack, seen, Forest.marked,
    decide_eq_true_eq]
  split_ifs <;> simp <;> abel

omit [LinearOrder W] in
theorem shift_board (d : W) :
    shift d (board E c p F) = board E c (p.shift F d) F := by
  simp only [board, shift, List.map_map, Function.comp_def, shift_row]
  rfl

theorem highest_upper (E : Edges W) (c : Edge W → W) :
    0 ≤ highest E c ∧ ∀ e ∈ E, c e ≤ highest E c := by
  suffices ∀ t : W, let z := E.foldl (fun x e => if decide (c e ≤ x) then x else c e) t
                    t ≤ z ∧ ∀ e ∈ E, c e ≤ z from this 0
  intro t
  induction E generalizing t with
  | nil => simp
  | cons e E ih =>
    let y := if decide (c e ≤ t) then t else c e
    obtain ⟨h1,h2⟩ := ih y
    have hy : t ≤ y ∧ c e ≤ y := by
      simp only [y,decide_eq_true_eq]
      split
      · exact ⟨le_rfl, by assumption⟩
      · exact ⟨le_of_not_ge (by assumption), le_rfl⟩
    refine ⟨hy.1.trans h1, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hy.2.trans h1
    · exact h2 _ hq

end WM.Algo
