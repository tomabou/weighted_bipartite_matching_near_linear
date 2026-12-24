import WeightedMatching.Circulation.Finish

namespace WM.Circ
open Machine
noncomputable section

variable {n : ℕ} {E : G} {C : Table} {a b : A} {s : Search ℝ}

def beats (n : ℕ) (C : Table) (s : Search ℝ) (o : Option A) (a : A) :=
  eligible n C s.1 a → ∃ b, o = some b ∧ gain n s.2 a ≤ gain n s.2 b

def allowed (n : ℕ) (E : G) (C : Table) (s : Search ℝ) (o : Option A) :=
  ∀ a, o = some a → a.1 ∈ E ∧ eligible n C s.1 a

theorem prefer_ok {o : Option A} (ho : allowed n E C s o) (ha : a.1 ∈ E) :
    allowed n E C s (prefer n C s o a) := by
  have hk (hh : eligible n C s.1 a) : allowed n E C s (some a) :=
    fun b he => by rw [← Option.some.inj he]; exact ⟨ha,hh⟩
  rw [prefer]
  split
  · rename_i hh
    cases o with
    | none => exact hk hh
    | some b => simp only [Option.elim]; split <;> first | exact ho | exact hk hh
  · exact ho

theorem beats_self (n : ℕ) (C : Table) (s : Search ℝ) (o : Option A) (a : A) :
    beats n C s (prefer n C s o a) a := by
  intro ha
  rw [prefer,if_pos ha]
  cases o with
  | none => exact ⟨a,rfl,le_rfl⟩
  | some b =>
    simp only [Option.elim,decide_eq_true_eq]
    split
    · exact ⟨b,rfl,by assumption⟩
    · exact ⟨a,rfl,le_rfl⟩

theorem beats_old {o : Option A} (h : beats n C s o a) (b : A) :
    beats n C s (prefer n C s o b) a := by
  intro ha
  obtain ⟨c,rfl,hc⟩ := h ha
  simp only [prefer,Option.elim,decide_eq_true_eq]
  split_ifs
  · exact ⟨c,rfl,hc⟩
  · exact ⟨b,rfl,hc.trans (le_of_not_ge (by assumption))⟩
  · exact ⟨c,rfl,hc⟩

theorem best_ok (n : ℕ) (E : G) (C : Table) (s : Search ℝ) :
    allowed n E C s (best n E C s) ∧ ∀ b : A, b.1 ∈ E → beats n C s (best n E C s) b := by
  induction E using List.reverseRecOn with
  | nil =>
    constructor
    · exact fun a h => nomatch h
    · simp
  | append_singleton E e ih =>
    have hr (a : A) (he : a.1 ∈ E) := ih.2 a he
    have hu : allowed n (E++[e]) C s (best n E C s) := fun a he =>
      ⟨List.mem_append_left _ (ih.1 a he).1,(ih.1 a he).2⟩
    rw [best,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨prefer_ok (prefer_ok hu (by simp)) (by simp),?_⟩
    rintro ⟨f,j⟩ hf
    rcases List.mem_append.mp hf with hf|hf
    · exact beats_old (beats_old (hr _ hf) _) _
    · obtain rfl : f = e := List.mem_singleton.mp hf
      cases j
      · exact beats_self _ _ _ _ _
      · exact beats_old (beats_self _ _ _ _ _) _

theorem Inv.step (h : Inv n E C a s) :
    (∃ o, Circ.step (n,E,C,a) s = .inr o ∧ Done n E C a o) ∨
    ∃ t, Circ.step (n,E,C,a) s = .inl t ∧ Inv n E C a t ∧
      (t.1.map Prod.fst).toFinset.card = (s.1.map Prod.fst).toFinset.card+1 ∧
      t.1.length = s.1.length+1 := by
  unfold Circ.step
  simp only
  cases ht : lookup s.1 (tail a) with
  | some t => exact .inl ⟨_,rfl,h.cycle ht⟩
  | none =>
    have hn := (lookup_none _ _).mp ht
    obtain ⟨ho,hb⟩ := best_ok n E C s
    cases he : best n E C s with
    | none =>
      refine .inl ⟨_,rfl,h.finish hn (fun c hc hx => ?_)⟩
      obtain ⟨b,hb',_⟩ := hb c hc hx
      rw [he] at hb'
      contradiction
    | some b =>
      simp only [Option.elim,decide_eq_true_eq]
      obtain ⟨hm,hx⟩ := ho _ he
      have hmax (c : A) (hc : c.1 ∈ E) (h' : eligible n C s.1 c) :
          gain n s.2 c ≤ gain n s.2 b := by
        obtain ⟨f,hf,hl⟩ := hb c hc h'
        rw [← Option.some.inj (hf.symm.trans he)] at *
        assumption
      split
      · rename_i hle
        exact .inl ⟨_,rfl,h.finish hn (fun c hc h' => by linarith only [hle,hmax c hc h'])⟩
      · refine .inr ⟨_,rfl,h.extend hm hx hn (lt_of_not_ge (by assumption)) hmax,?_,rfl⟩
        simp only [Circ.extend,List.map_cons,List.toFinset_cons]
        exact Finset.card_insert_of_notMem
          (mt List.mem_toFinset.mp ((eligible_iff _ _ _ _).mp hx).2.2)

theorem Inv.card (h : Inv n E C a s) : (s.1.map Prod.fst).toFinset.card ≤ 2*E.length := by
  have hs : (s.1.map Prod.fst).toFinset ⊆ vertices E :=
    fun _ hi => h.subset _ (List.mem_toFinset.mp hi)
  apply (Finset.card_le_card hs).trans
  unfold vertices
  exact (List.toFinset_card_le _).trans_eq (by simp [two_mul])

theorem Inv.termination (h : Inv n E C a s) (k : ℕ)
    (hk : 2*E.length < (s.1.map Prod.fst).toFinset.card+k) :
    ∃ o, iterate (Circ.step (n,E,C,a)) k s = .inr o ∧ Done n E C a o := by
  induction k generalizing s with
  | zero => have := h.card; omega
  | succ k ih =>
    rw [iterate]
    rcases h.step with ⟨o,he,ho⟩|⟨t,he,hv,hc,_⟩
    · rw [he]; exact ⟨o,rfl,ho⟩
    · rw [he]; exact ih hv (by omega)

theorem raised {p : P} {e : I} (h : Fit n E) (he : e ∈ E) (hd : Dual n E C p) :
    Done n E C (orient n p e) (raise n E (C,p) e) := by
  obtain ⟨o,ho,hres⟩ := (Inv.begin h he hd).termination (2*E.length+1) (by omega)
  unfold raise
  simp only [ho,Sum.elim]
  exact hres

end
end WM.Circ
