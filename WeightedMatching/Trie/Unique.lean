import WeightedMatching.Trie.Group

namespace WM.Trie
open Machine Machine.Code

variable {A : Type} {key : A → ℕ} {n : ℕ} {l : List A}

abbrev Seen (A : Type) := T Bool × List A
def push (n : ℕ) (k : A → ℕ) (a : A) (s : Seen A) :=
  if (get n s.1 (k a)).isSome then s else (put n s.1 (k a,true),a::s.2)

def unique (n : ℕ) (k : A → ℕ) (l : List A) := (l.foldr (push n k) (.empty,[])).2

def Keyed (key : A → ℕ) (l : List A) := ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b

theorem state (h : Bounded n key l) :
    let s := l.foldr (push n key) (.empty,[])
    s.2.Sublist l ∧ (s.2.map key).Nodup ∧
      ∀ i, i < 2^n → ((get n s.1 i).isSome ↔ i ∈ s.2.map key) ∧
        (i ∈ s.2.map key ↔ i ∈ l.map key) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hm := h a List.mem_cons_self
    obtain ⟨hs,hn,hh⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    rw [List.foldr_cons]
    generalize List.foldr _ _ l = r at *
    unfold push
    dsimp only
    split
    · next he =>
      have ha := (hh _ hm).1.mp he
      refine ⟨hs.cons _,hn,fun i hi => ⟨(hh _ hi).1,?_⟩⟩
      simp only [List.map_cons,List.mem_cons,← (hh _ hi).2]
      exact ⟨fun h' => .inr h',fun h' => h'.elim (fun e => e.symm ▸ ha) id⟩
    · next he =>
      refine ⟨hs.cons₂ _,List.nodup_cons.mpr ⟨mt (hh _ hm).1.mpr he,hn⟩,fun i hi => ?_⟩
      rw [put,get_set _ _ _ hm hi]
      by_cases hi' : i = key a
      · simp [hi']
      · simpa [hi'] using hh i hi

theorem unique_sub (h : Bounded n key l) : (unique n key l).Sublist l := (state h).1

theorem nodup (h : Bounded n key l) : (unique n key l).Nodup :=
  List.Nodup.of_map _ (state h).2.1

theorem exists_key (h : Bounded n key l) {a : A} (ha : a ∈ l) :
    ∃ b ∈ unique n key l, key b = key a := by
  apply List.mem_map.mp
  exact ((state h).2.2 (key a) (h a ha)).2.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem mem_unique (h : Bounded n key l) (he : Keyed key l) (a : A) :
    a ∈ unique n key l ↔ a ∈ l := by
  refine ⟨fun ha => (unique_sub h).subset ha,?_⟩
  intro ha
  obtain ⟨b,hb,hh⟩ := exists_key h ha
  rwa [← he b ((unique_sub h).subset hb) a ha hh]

namespace P

def push (k : Code ℝ key) :
    Code ℝ (fun x : (ℕ × List A) × Seen A × A => Trie.push x.1.1 key x.2.2 x.2.1) :=
  let i := arg.snd.snd.seq k
  branch ((((arg.fst.fst.pair (arg.snd.fst.fst.pair i)).seq get).unary .present))
    arg.snd.fst
    (((arg.fst.fst.pair (arg.snd.fst.fst.pair (i.pair ((atom (.flag true)).unary .some)))).seq
      write).pair (arg.snd.snd.binary arg.snd.fst.snd .cons))

def unique (k : Code ℝ key) :
    Code ℝ (fun x : ℕ × List A => Trie.unique x.1 key x.2) :=
  (backward arg.snd ((atom .empty).pair (atom .nil)) (push k)).snd

theorem push_time (k : Code ℝ key) {c : ℕ} (h : ∀ a, k.time a ≤ c)
    (n : ℕ) (l : List A) (s : Seen A) (a : A) :
    (push k).time ((n,l),s,a) ≤ 382*n+190+2*c := by
  have := get_time (W := ℝ) n (key a) s.1
  have := write_time (W := ℝ) n (key a) s.1 (some true)
  have := h a
  unfold push; scalar_time; split <;> omega

theorem unique_time (k : Code ℝ key) {c : ℕ} (h : ∀ a, k.time a ≤ c) (n : ℕ) (l : List A) :
    (unique k).time (n,l) ≤ (382*n+215+2*c)*l.length+13 := by
  rw [unique,snd,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (backward_le _ _ _ _ _ (fun a _ s => push_time k h n l s a)) _) _)
  scalar_time; rw [show 25+(382*n+190+2*c) = 382*n+215+2*c by omega]; omega

end P
end WM.Trie
