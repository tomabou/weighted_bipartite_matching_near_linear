import BinaryNear.Trials
import BinaryNear.Merge
import Near.Peel

/-! A fixed number of rounds suffices. No extra matching or forest is
given to the algorithm. All returned records have their original weights. -/
namespace WM.BinaryNear
open Near Machine
noncomputable section

def round (f : Fixed) (L q : ℕ) (z : Split) := merge (L+1) (batch f L q z)
def fuel (L : ℕ) := 3*(L+1)
def thin (f : Fixed) (L q : ℕ) (l : EList) :=
  all ((round f L q)^[fuel L] ([],l))

def recover (L : ℕ) (l : EList) := restore L (Peel.solve L l) l
def solve (f : Fixed) (i : Input ℝ) : EList :=
  let L := level i
  recover L (thin f L i.1.2 (f (L,i)))

variable {L q : ℕ} {z : Split} {l : EList}
  {f : Fixed} {a : Code ℝ f} {cost : ℕ → ℕ}

theorem single_round (hc : Certified L a cost) (h : Good L q (all z)) (hf : Free z.1) :
    let y := round f L q z
    Good L q (all y) ∧ Free y.1 ∧ all y ⊆ all z ∧ 4*y.2.length ≤ 3*z.2.length := by
  obtain ⟨hg,hr,hl,hw⟩ := trials_spec hc h (tests (bound L))
  obtain ⟨hp,hf',hn⟩ := merge_spec hg (hf.sub hr.1) hw
  exact ⟨hg.perm hp,hf',hp.symm.subset.trans hr.total,hn.trans (Nat.mul_le_mul_left _ hl)⟩

theorem many_rounds (hc : Certified L a cost) (h : Good L q (all z)) (hf : Free z.1) (k : ℕ) :
    let y := (round f L q)^[3*k] z
    Good L q (all y) ∧ Free y.1 ∧ all y ⊆ all z ∧ 2^k*y.2.length ≤ z.2.length := by
  induction k generalizing z with
  | zero => simpa using And.intro h (And.intro hf (List.Subset.refl (all z)))
  | succ k ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    obtain ⟨h₁,f₁,s₁,l₁⟩ := single_round hc h hf
    obtain ⟨h₂,f₂,s₂,l₂⟩ := single_round hc h₁ f₁
    obtain ⟨h₃,f₃,s₃,l₃⟩ := single_round hc h₂ f₂
    obtain ⟨h₄,f₄,s₄,l₄⟩ := ih h₃ f₃
    have hh : 2*(round f L q (round f L q (round f L q z))).2.length ≤ z.2.length := by omega
    refine ⟨h₄,f₄,s₄.trans (s₃.trans (s₂.trans s₁)),?_⟩
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 l₄).trans hh

theorem thin_spec (hc : Certified L a cost) (h : Good L q l) :
    Good L q (thin f L q l) ∧ Free (thin f L q l) ∧ thin f L q l ⊆ l := by
  let z : Split := ([],l)
  let y := (round f L q)^[fuel L] z
  obtain ⟨hg,hf,hs,hk⟩ := many_rounds hc (z:=z) h Free.empty (L+1)
  have he : y.2=[] := by
    by_contra hne
    have ha : 2^(L+1) ≤ 2^(L+1)*y.2.length :=
      Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil hne)
    have hb : 2^(L+1) ≤ 2^L := ha.trans (hk.trans h.length)
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self L)).not_ge hb
  refine ⟨hg,?_,hs⟩
  change Free (y.1 ++ y.2)
  rw [he,List.append_nil]; exact hf

theorem Free.unique {G : Instance ℝ} (hf : Free G.edges) {m r : EList}
    (hm : Perfect G m) (hr : Perfect G r) : r ⊆ m := by
  classical
  intro e he
  let c : EdgeR → ℝ := fun a => if e=a then 1 else 0
  obtain ⟨p,hp⟩ := hf c
  have hh (s : EList) (hs : Perfect G s) :
      (∑ a ∈ s.toFinset, c a) = (Scale.bipartite G).demand (Direct.split p) := by
    rw [← (Scale.full_of_perfect hs).balance]
    exact Finset.sum_congr rfl (fun a ha => (hp a (hs.sub (List.mem_toFinset.mp ha))).symm)
  have hd := (hh r hr).trans (hh m hm).symm
  by_contra hne
  simp [c,he,hne] at hd

theorem Free.alone (h : Good L q l) (hf : Free l) :
    ∃ m, Perfect h.graph m ∧ Peel.Alone l m := by
  obtain ⟨m,hm⟩ := h.perfect
  refine ⟨m,hm,⟨hm.toMatching,h.graph.nodup,
    fun e he => hm.coverL _ (h.limits e he).1,fun e he => hm.coverR _ (h.limits e he).2,?_⟩⟩
  intro r hr he
  exact hf.unique hm ((Matching.perfect_iff (G:=h.graph) hr).mpr
    (by rw [he]; exact hm.toMatching.perfect_iff.mp hm))

theorem recover_spec (h : Good L q l) (hf : Free l) :
    Perfect h.graph (recover L l) ∧
    Peel.P.solve.time (L,l) ≤ Peel.bill L l.length ∧ (Peel.solve L l).length ≤ 2^L := by
  obtain ⟨m,hm,ha⟩ := hf.alone h
  obtain ⟨hp,ht⟩ := Peel.spec (n:=L) (fun e he => (h.limits e he).1.trans_le h.small)
    (fun e he => (h.limits e he).2.trans_le h.small) ha
  refine ⟨restore_perfect (G:=h.graph) ⟨rfl,rfl,rfl⟩ h.simple h.small hm hp,ht,?_⟩
  rw [hp.length_eq,List.length_map]
  exact hm.toMatching.length_le_edges.trans h.length

variable {G : Instance ℝ}

theorem initial (hs : Simple G) (hp : ∃ m, Perfect G m)
    (hr : Reduced G l) (hb : G.m+G.n ≤ 2^L) : Good L G.r l := by
  obtain ⟨_,⟨m,hm⟩,_⟩ := Scale.common_price hp
  have hh := hr.witness hm
  have he := balanced hp
  refine ⟨G.numbered.sublist (hr.sub.map _),?_,hs.sublist (hr.sub.map _),?_,
    m,hh.toMatching,(hh.toMatching.perfect_iff.mp hh).2⟩
  · intro e h
    obtain ⟨hu,hv⟩ := G.bounds _ (hr.sub.subset h)
    exact ⟨hu.trans_eq he,hv⟩
  · have ha : G.n = G.r+G.r := congrArg (· + G.r) he
    rw [← ha]; exact (Nat.add_le_add_right hr.sub.length_le _).trans hb

theorem correct (hc : Certified (level G.input) a cost) (hs : Simple G) (hp : ∃ m, Perfect G m) :
    Cheapest G (solve f G.input) := by
  let L := level G.input
  have hb := (parameters hp).1
  obtain ⟨hr,_,_⟩ := hc G hs hp hb
  obtain ⟨h,hf,hsub⟩ := thin_spec hc (initial hs hp hr hb)
  have hm := (recover_spec h hf).1
  have he := balanced hp
  exact hr.done _ ⟨⟨hm.sub.trans (hsub.trans hr.sub.subset),hm.left,hm.right⟩,
    fun u hu => hm.coverL u (hu.trans_eq he),hm.coverR⟩ (hm.sub.trans hsub)

end
end WM.BinaryNear
