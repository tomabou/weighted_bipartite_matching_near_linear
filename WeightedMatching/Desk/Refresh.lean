import WeightedMatching.Desk.Report

namespace WM.Desk
open Root Finset
open Forest (colors)
open Batch (after reset read)
noncomputable section

def adjust (w r L : ℕ) {h : ℕ} (M : ℝ) (x : Mem h) (e : Item) : Option Cell :=
  let i := loc r e
  let a := (fetch w x.2 i).2.1 + Forest.read w x.1 i
  if decide (a≤M^4) then some (e,a,Round.coefficient L a) else none
def refresh (w r L : ℕ) {h : ℕ} (M t : ℝ) (x : Mem h) (l : ListE) :=
  store w r t x (updates l (adjust w r L M x))

variable {G : Graph} {w b h M L : ℕ} {t : ℝ} {S : State} {u : Cells} {s : Cable.Scene}
  {x : Mem h} {e : Item} {H : Group} {l : ListE} {F : Finset ℕ}

theorem unmarked (he : e ∈ S.live) (hn : e ∉ H) : e ∈ (after L M F S u H).live :=
  mem_filter.mpr ⟨he,.inl hn⟩

theorem unchanged (hn : e ∉ H) :
    entry (after L M F S u H) (reset F u H) e=entry S u e := by
  simp only [entry,after,Round.refresh,reset,if_neg hn]

theorem Rep.adjust (hx : Rep G w b t S u s x) (he : e ∈ S.live) (hm : e ∈ H) :
    adjust w G.r L M x e =
      if e ∈ (after L M (colors b h) S u H).live then
        some (entry (after L M (colors b h) S u H) (reset (colors b h) u H) e) else none := by
  simp only [Desk.adjust,hx.fetch he,entry,hx.read he,decide_eq_true_eq,after,Round.refresh,
    mem_filter,he,hm,if_true,not_true_eq_false,false_or,true_and,reset]

theorem Rep.refresh (hx : Rep G w b t S u s x) (hl : Lists H l) (hs : H ⊆ S.live)
    (L M : ℕ) :
    Rep G w b t (after L M (colors b h) S u H) (reset (colors b h) u H) s
      (refresh w G.r L M t x l) := by
  let F := colors b h
  let T := after L M F S u H
  let v := reset F u H
  let y := Desk.refresh w G.r L M t x l
  obtain ⟨D,hh,hD⟩ := hx.holds
  have sub : l ⊆ G.edges := fun _ he => hx.inside (hs (hl.mem.mp he))
  obtain ⟨D',hy,ha⟩ := hh.store hx.places sub (Desk.adjust w G.r L M x)
  have hsub : T.live ⊆ S.live := fun _ he => (mem_filter.mp he).1
  have found (e : Item) (he : e ∈ H) :
      Trie.get w y.2 (loc G.r e) = (if e ∈ T.live then some (entry T v e) else none) ∧
      D' (loc G.r e)=0 :=
    ⟨(ha.put _ (hl.mem.mpr he)).1.trans (hx.adjust (hs he) he),(ha.put _ (hl.mem.mpr he)).2⟩
  have rest (e : Item) (he : e ∈ S.live) (hn : e ∉ H) :
      Trie.get w y.2 (loc G.r e)=some (entry S u e) ∧ D' (loc G.r e)=u.C e := by
    have hm : Untouched G.r l (loc G.r e) := fun f hf heq =>
      hn (hx.places.inj (sub hf) (hx.inside he) heq ▸ hl.mem.mp hf)
    obtain ⟨h₁,h₂⟩ := ha.same _ (hx.index he) hm
    exact ⟨h₁.trans (hx.present _ he),h₂.trans (hD _ he)⟩
  refine ⟨hx.places,Subset.trans hsub hx.sub,?_,?_,D',hy,?_⟩
  · intro e he
    by_cases hm : e ∈ H
    · exact (found _ hm).1.trans (if_pos he)
    · rw [unchanged hm]; exact (rest _ (hsub he) hm).1
  · intro i hi hn
    by_cases hu : ∃ e ∈ H, loc G.r e=i
    · obtain ⟨e,he,rfl⟩ := hu
      exact (found _ he).1.trans (if_neg (fun hm => hn _ hm rfl))
    · have hz : Vacant G S i := by
        intro e he heq
        have hm : e ∉ H := fun ha => hu ⟨e,ha,heq⟩
        exact hn _ (unmarked he hm) heq
      exact (ha.same i hi (fun _ he => hz _ (hs (hl.mem.mp he)))).1.trans (hx.absent i hi hz)
  · intro e he
    by_cases hm : e ∈ H
    · exact (found _ hm).2.trans (by simp only [reset,if_pos hm]; rfl)
    · exact (rest _ (hsub he) hm).2.trans (by simp only [reset,if_neg hm])
end
end WM.Desk
