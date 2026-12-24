import WeightedMatching.Circulation.Algorithm
import WeightedMatching.Expansion.Pricing

namespace WM.Circ
open Machine Scale
noncomputable section

variable {W : Type}

def known (R : Front) (i : ℕ) := i ∈ R.map Prod.fst

@[simp] theorem known_cons (R : Front) (i j : ℕ) (C : Table) :
    known ((j,C)::R) i ↔ i=j ∨ known R i := by simp [known]

theorem lookup_append (R S : Front) (i : ℕ) :
    lookup (R ++ S) i = (lookup S i).or (lookup R i) := by
  induction S using List.reverseRecOn with
  | nil => simp [lookup]
  | append_singleton S t ih =>
    unfold lookup at *
    rw [← List.append_assoc,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    split <;> rfl

theorem lookup_cons (R : Front) (i j : ℕ) (C : Table) :
    lookup ((j,C)::R) i = (lookup R i).or (if j = i then some C else none) := by
  rw [show (j,C)::R = [(j,C)] ++ R from rfl,lookup_append]
  simp [lookup]

theorem lookup_iff (R : Front) (i : ℕ) : (lookup R i).isSome ↔ known R i := by
  induction R with
  | nil => simp [known,lookup]
  | cons a R ih =>
    obtain ⟨j,C⟩ := a
    rw [lookup_cons,known_cons,← ih]
    by_cases he : i = j
    · subst j; cases lookup R i <;> simp
    · cases lookup R i <;> simp [he,Ne.symm he]

theorem lookup_none (R : Front) (i : ℕ) : lookup R i = none ↔ ¬known R i := by
  rw [← lookup_iff]; cases lookup R i <;> simp

theorem knows {R : Front} {i : ℕ} {t : Table} (h : lookup R i = some t) : known R i := by
  rw [← lookup_iff,h]; rfl

variable {n : ℕ} {E : Graph W} {a b : Arc W} {C t : Table} {R : Front} {e f : Item W}

theorem eligible_iff (n : ℕ) (C : Table) (R : Front) (a : Arc W) :
    eligible n C R a ↔ 0 < left n C a ∧ known R (tail a) ∧ ¬known R (head a) := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    ← Bool.not_eq_true,lookup_iff,and_assoc]
  rfl

structure Fit (n : ℕ) (E : Graph W) : Prop where
  keys : (E.map key).Nodup
  small : ∀ e ∈ E, key e < 2^n ∧ src e.1 < 2^n ∧ dst e.1 < 2^n ∧ e.2 < 2^n

theorem Fit.hkey (h : Fit n E) (he : e ∈ E) : key e < 2^n := (h.small _ he).1

theorem Fit.nodup (h : Fit n E) : E.Nodup := h.keys.of_map key

theorem Fit.src_lt (h : Fit n E) (he : e ∈ E) : src e.1 < 2^n := (h.small _ he).2.1

theorem Fit.dst_lt (h : Fit n E) (he : e ∈ E) : dst e.1 < 2^n := (h.small _ he).2.2.1

theorem Fit.distinct (h : Fit n E) (he : e ∈ E) (hf : f ∈ E) (hn : f ≠ e) : key f ≠ key e :=
  fun hh => hn (List.inj_on_of_nodup_map h.keys hf he hh)

theorem caps_set [DecidableEq W] (h : Fit n E) (he : e ∈ E) (hf : f ∈ E) (C : Table) (b : Cap) :
    caps n (Trie.set Trie.first n C (key e) (some b)) f =
      if f = e then b else caps n C f := by
  classical
  by_cases hn : f = e
  · subst f; simp [caps,Trie.lookup]
  · simp only [caps,Trie.lookup,if_neg hn,Trie.get_set_ne _ _ _ (h.hkey he) (h.hkey hf)
      (h.distinct he hf hn)]

theorem caps_double (h : Fit n E) (he : e ∈ E) (C : Table) :
    caps n (double n E C) e = (2*(caps n C e).1,2*(caps n C e).2) := by
  classical
  suffices ∀ S : Graph W, S ⊆ E → e ∈ S →
      caps n (double n S C) e = (2*(caps n C e).1,2*(caps n C e).2) from
    this E (by intro i h'; exact h') he
  intro S hs hx
  induction S using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton S f ih =>
    unfold double
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,
      caps_set h (hs (by simp : f ∈ S ++ [f])) he]
    split
    · subst f; rfl
    · rename_i hn
      exact ih (fun _ ha => hs (List.mem_append_left _ ha))
        (by simpa [hn] using hx)

theorem shift_val {W : Type} [Zero W] [Sub W] (n i : ℕ) (hi : i < 2^n) (p : Price W)
    (R : Front) (hr : ∀ j, known R j → j < 2^n) (d : W) :
    val n (shift n R p d) i =
      if i ∈ R.map Prod.fst then val n p i - d else val n p i := by
  induction R using List.reverseRecOn with
  | nil => simp [shift]
  | append_singleton R z ih =>
    obtain ⟨j,t⟩ := z
    have hj := hr j (by simp [known])
    have hh := ih (fun k hk => hr k (by simp [known] at hk ⊢; exact .inl hk))
    unfold shift
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases he : i=j
    · subst j; simp [val,Trie.lookup]
    · simp only [val,Trie.lookup,Trie.get_set_ne _ _ _ hj hi he,List.map_append,List.map_cons,
        List.map_nil,List.mem_append,List.mem_singleton,he,or_false]
      exact hh

end
end WM.Circ
