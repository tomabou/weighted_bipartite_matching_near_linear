import WeightedMatching.HK.Step

namespace WM.HK

variable {W : Type} {G : Instance W} {s : RAM W} {m : Mode} {M : Edges W}
variable {u : ℕ} {us fs : List ℕ} {e a : Edge W} {r : Edges W} {p : Stack W}

theorem skip_ok (h : Live G m (src e::us,fs,p) s M)
    (hr : rest s (src e) = e::r) (hn : label s (src e) ≤ rank s (dst e)) :
    Transition G m (src e::us,fs,p) s (skip (src e,us,fs,p) s) := by
  have hg := h.good
  have hl := hg.labels.skip hr h.walking.marked hn
  have hc := credit_cut h.source.1 hr m.2
  refine same_size (M := M) ⟨⟨hg.stored.node _ _ _,hg.rows.cut h.source.1,hl⟩,
    h.free,?_,h.walking.cut⟩ (by dsimp only; omega)
  intro i hi
  exact ⟨(h.failed i hi).1,label_cut.trans (h.failed i hi).2⟩

theorem push_ok (hm : Allowed m) (h : Live G m (src e::us,fs,p) s M)
    (hr : rest s (src e) = e::r) (he : e ∈ G.edges)
    (ha : a ∈ M) (hd : dst a = dst e) (hn : label s (src a) < label s (src e)) :
    Transition G m (src e::us,fs,p) s (push m (src e,us,fs,p) e a s) := by
  have hg := h.good
  have hu := h.source.1
  have hv := (G.bounds _ (hg.stored.valid.sub ha)).1
  have hs : rank s (dst e) = label s (src a) := hd ▸ rank_match (hg.stored.get ha)
  have hs' := hg.labels.slope _ he
  rw [hs] at hs'
  have hw := h.walking.push hg.stored ha hd hn hs'
  let t := occupy (cut s (src e)) e
  have hl : Labels G t m := hg.labels.follow hr h.walking.marked (hs.trans_lt hn)
  have hz : m.1 → label t (src a) = 0 := by
    intro h1
    have := h.walking.marked h1
    simp only [t,label_occupy,label_cut]
    omega
  have ht : Rows G t := (hg.rows.cut hu).occupy _
  have ho : Stored G (cut s (src e)) M := hg.stored.node _ _ _
  obtain ⟨hsM,hf⟩ := ho.swap he h.free ha hd
  have hM : Stored G (enter m t (src a)) (e::removeAt M (dst e)) := by
    unfold enter
    split
    · exact hsM.node _ _ _
    · exact hsM
  refine same_size (M := e::removeAt M (dst e))
    ⟨⟨hM,ht.enter hv,hl.enter ht hv hm.finalCap hz⟩,hf,?_,hw⟩ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := h.failed i hi
    exact ⟨h1,by simp only [enter,h1,Bool.false_eq_true,if_false,label_occupy,label_cut,h2]⟩
  · have hc := credit_cut hu hr m.2
    have he' := credit_enter hv hz
    simp only [t,credit_occupy] at he'
    simp only [List.length_cons]
    omega

theorem success_ok (hm : Allowed m) (h : Live G m (src e::us,fs,p) s M)
    (hr : rest s (src e) = e::r) (he : e ∈ G.edges) (ha : s.2 (dst e) = none)
    (hn : 0 < label s (src e)) :
    Transition G m (src e::us,fs,p) s (success (config G m) (src e,us,fs,p) e s) := by
  let t := occupy (cut s (src e)) e
  have ho : Stored G (cut s (src e)) M := h.good.stored.node _ _ _
  obtain ⟨hs,hf⟩ := ho.finish he h.free ha
  have ht : Rows G t := (h.good.rows.cut h.source.1).occupy _
  have hl : Labels G t m := h.good.labels.follow hr h.walking.marked
    ((rank_empty ha).trans_lt hn)
  have hh : ∀ i ∈ fs, m.1 = false ∧ label t i = m.2 := fun i hi =>
    ⟨(h.failed i hi).1, label_cut.trans (h.failed i hi).2⟩
  have hnew := restart_live (us := us) hm hs ht hf hh (fun _ => hl)
  refine (show Phase G m _ _ ∧ _ from ⟨⟨_,hnew⟩,?_⟩)
  have hc := hnew.good.rows.credit_le m.2
  have hd := credit_cut h.source.1 hr m.2
  simp only [success,config,fee,potential,Sum.elim,List.length_nil,List.length_cons,
    Nat.lt_succ_self,and_true,Nat.succ_mul,weight]
  cases hmode : m.1 with
  | false =>
    simp only [restart,hmode,Bool.false_eq_true,if_false,credit_occupy]
    omega
  | true =>
    simp only [ite_true]
    omega

theorem explore_ok (hm : Allowed m) (h : Live G m (u::us,fs,p) s M)
    (hr : rest s u = e::r) :
    Transition G m (u::us,fs,p) s (explore (config G m) (u,us,fs,p) e s) := by
  have hh : e ∈ rest s u := hr.symm ▸ List.mem_cons_self
  obtain ⟨he,rfl⟩ := h.good.rows.sound _ h.source.1 _ hh
  rw [explore]
  cases hv : s.2 (dst e) with
  | none =>
    simp only [Option.elim,decide_eq_true_eq]
    split
    · exact skip_ok h hr ((show label s (src e) ≤ 0 by assumption).trans_eq (rank_empty hv).symm)
    · exact success_ok hm h hr he hv (lt_of_not_ge (by assumption))
  | some a =>
    obtain ⟨ha,hd⟩ := (h.good.stored.atRight _ (G.bounds _ he).2 a).mp hv
    simp only [Option.elim,decide_eq_true_eq]
    split
    · exact skip_ok h hr ((show label s (src e) ≤ label s (src a) by assumption).trans_eq
        (rank_match hv).symm)
    · exact push_ok hm h hr he ha hd (lt_of_not_ge (by assumption))

end WM.HK
