import WeightedMatching.Independence.Cells

namespace WM.HK
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {G : Instance W} {s t : RAM W}

theorem Agree.collect (h : Agree G s t) :
    P.collect.time G.edges s=P.collect.time G.edges t ∧ HK.collect G.edges s=HK.collect G.edges t := by
  have hh (e : Edge W) (he : e ∈ G.edges) : picked s e=picked t e := by
    rw [picked,picked,h.right _ (G.bounds _ he).2]
  refine ⟨?_,by rw [collect_eq,collect_eq,List.filter_congr hh]⟩
  rw [P.collect,Cmd.time_changeFun,Cmd.time_changeFun]
  refine (Cmd.scan_eq _ _ _ G.edges (Agree G) h ?_).1
  intro e he l u v hu
  have ht := hu.right _ (G.bounds _ he).2
  have hk : picked u e=picked v e := by rw [picked,picked,ht]
  refine ⟨?_,by simp only [hk],hu⟩
  unfold P.choose P.picked P.mate
  cell_time
  unfold dst at ht
  simp only [ht,hk]

theorem Agree.output (h : Agree G s t) (r : Event W) :
    P.output.time (G.edges,r) s=P.output.time (G.edges,r) t ∧
    (HK.output G.edges r s).1=(HK.output G.edges r t).1 := by
  unfold P.output HK.output
  rw [Cmd.time_caseSum,Cmd.time_caseSum]
  cell_time
  cases r with
  | inl => simp only [Sum.elim,and_self]
  | inr us =>
    simp only [Sum.elim,h.collect.1,h.collect.2]
    split <;> simp

end WM.HK
