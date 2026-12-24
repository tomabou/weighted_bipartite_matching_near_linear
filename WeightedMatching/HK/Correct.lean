import WeightedMatching.HK.Driver

namespace WM

def Feasible {W : Type} (G : Instance W) (r : Option (Edges W)) : Prop :=
  r.elim (¬ ∃ M, Perfect G M) (Perfect G)

namespace HK

variable {W : Type}

def job (G : Instance W) := plan G.input G.m

theorem short (l a : ℕ) (ha : a * height l ≤ l) : a ≤ height l := by
  have ht : l < height l * height l := Nat.lt_succ_sqrt l
  exact (lt_of_mul_lt_mul_right (ha.trans_lt ht) (Nat.zero_le _)).le

variable {G : Instance W} {s : RAM W} {M : Edges W} {us : List ℕ}

theorem last_start (hr : Rows G s) (hs : Stored G s M) (hf : Free G M us)
    (hh : us.length ≤ height G.l) :
    let t := reset (List.range G.l) us s
    Phase G (true,1) (us,[],[]) t ∧
      potential G (true,1) (us,[],[]) t ≤ lastLimit (job G) := by
  intro t
  have hl : Live G (true,1) (us,[],[]) t M :=
    restart_live (us := us) (fs := []) (m := (true,1)) ⟨fun _ => rfl⟩ hs hr
      (by rwa [List.append_nil]) (by simp) (by simp)
  refine ⟨⟨M,hl⟩,?_⟩
  change 2 * credit G t 1 + 0 + us.length * weight G (true,1) + 1 ≤
    2 * initialCredit G.m G.l 1 + weight G (true,1) * height G.l + 1
  rw [add_zero,mul_comm us.length]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (hl.good.rows.credit_le _))
    (Nat.mul_le_mul_left _ hh)) _

theorem first_start (hb : G.l = G.r) (s : RAM W) :
    let t := setup (List.range G.l) G.edges s
    let m : Mode := (false,height G.l)
    Phase G m (List.range G.l,[],[]) t ∧
      potential G m (List.range G.l,[],[]) t ≤ firstLimit (job G) := by
  intro t m
  have hl := initial_live G s hb (height G.l)
  refine ⟨⟨[],hl⟩,?_⟩
  change 2 * credit G t m.2 + 0 + (List.range G.l).length * 1 + 1 ≤
    2 * initialCredit G.m G.l m.2 + G.l + 1
  rw [add_zero,mul_one,List.length_range]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (hl.good.rows.credit_le _)) _) _

theorem end_first (h : Ended G (false,height G.l) us s) :
    ∃ M, Ready G s (false,height G.l) M ∧ Free G M us ∧
      ((∃ P, Perfect G P) → us.length * height G.l ≤ G.l) := by
  rcases h with ⟨M,hr,hf,hh⟩ | ⟨ht,_⟩
  · refine ⟨M,hr,hf,?_⟩
    rintro ⟨P,hp⟩
    exact hf.far hr.stored hp hr.labels (fun _ hi => (hh _ hi).2)
  · contradiction

theorem end_last (h : Ended G (true,1) us s) (hb : G.l = G.r) :
    Feasible G (output G.edges (.inr us) s).1 := by
  rcases h with ⟨M,hr,hf,hh⟩ | ⟨_,hn,hno⟩
  · cases us with
    | nil => exact hr.stored.extract hb hf
    | cons u us => have := (hh u List.mem_cons_self).1; contradiction
  · cases us with
    | nil => contradiction
    | cons _ _ => exact hno

theorem rejected (G : Instance W) (hn : allowed G.input G.m ≠ true) :
    ¬ ∃ M, Perfect G M := by
  rintro ⟨M,hM⟩
  obtain ⟨hl,hr⟩ := hM.toMatching.perfect_iff.mp hM
  have he := hM.toMatching.length_le_edges
  apply hn
  simp only [allowed,Instance.input,Instance.m,Bool.and_eq_true,decide_eq_true_eq]
  omega

end HK
end WM
