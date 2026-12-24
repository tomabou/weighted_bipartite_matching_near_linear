import WeightedMatching.Cable.Board
namespace WM.Cable
open Atlas (Chart Picture net)
open Layer (SetE Arc key)
open Scale (Vec)
open Finset Batch Lift
noncomputable section
variable {E F : SetE} {e : Arc} {C : Chart} {T : Picture} {b : Vec ℕ} {y : Board} {z : Data}
  {u : ℕ} {r χ A : ℝ}

theorem motion_congr {ι V : Type} {G : Net ι V} {x : Vec ι} {d t : Signal ι}
    (h : Motion G x r d) (he : ∀ e ∈ G.E, t e=d e) : Motion G x r t := by
  refine ⟨fun e hm => (he e hm).symm ▸ h.good _ hm,
    fun e hm => (congrArg Tick.net (he e hm)).trans (h.val _ hm),?_⟩
  exact le_trans (sum_congr rfl (fun e hm => congrArg (fun a : Tick => G.w e*a.mass) (he e hm))).le h.spent

theorem indicator (e f : Arc) (x : Tick) :
    Tick.mul (if e=f then 1 else 0) x=if e=f then x else 0 := by split <;> simp

theorem send_H (h : T.Valid χ A) (he : e ∈ T.H) (x : Signal Atlas.Child) :
    Level.send T x e=∑ u ∈ T.tree, Tick.mul (T.G.D.B (T.saved u) e) (x (.inl u)) := by
  rw [Level.send,linear,Tick.total_sum,show T.child.E=T.tree.disjSum T.F from rfl,sum_disjSum]
  simp only [Diagram.P,Sum.elim_inl,Sum.elim_inr,if_pos he,indicator,
    sum_ite_eq,if_neg (h.noF he),add_zero]

theorem send_F (h : T.Valid χ A) (he : e ∈ T.F) (x : Signal Atlas.Child) :
    Level.send T x e=x (.inr e) := by
  rw [Level.send,linear,Tick.total_sum,show T.child.E=T.tree.disjSum T.F from rfl,sum_disjSum]
  simp only [Diagram.P,Sum.elim_inl,Sum.elim_inr,if_neg (h.noH he),indicator,Tick.zero_scale,
    sum_const_zero,sum_ite_eq,if_pos he,zero_add]

theorem send (m : Oracle.Model C F b r χ A) (h : Wired C F b y)
    (hz : Quiet (C.children F b) z) (he : e ∈ C.a.H ∪ F) :
    read (board y z) e=Level.send (C.diagram F b r) (look (C.diagram F b r) z) e := by
  rw [read,board]
  rcases mem_union.mp he with he|he
  · rw [h.line he,pull_line m.sound he b hz.zero,send_H m.valid he]
    simp only [hz.fixed,hz.cur,Tick.scale_zero,sum_const_zero,zero_add]
    have hs : C.tree ⊆ C.nodes := filter_subset .. 
    refine Eq.trans (sum_subset hs ?_).symm ?_
    · intro u _ hu; rw [hz.held hu,Tick.scale_zero]
    · refine sum_congr rfl fun u hu => ?_
      have ha : C.lit u := m.sound.t_active (Atlas.in_grid.mp (hs hu)) (Chart.mem_tree.mp hu).2
      rw [old_eq m.sound he (hs hu) ha F b r]; rfl
  · rw [h.copy m.marked.disj he,send_F m.valid he]
    simp only [copies,pull_cons,pull_nil,input,Tick.one_scale,add_zero]; rfl

theorem baseline (m : Oracle.Model C F b r χ A) (h : Wired C F b y) (he : e ∈ C.a.H ∪ F) :
    read (board y (impulse fixed 1)) e=point (C.diagram F b r).r₀ e := by
  rw [read,board,point,Diagram.r₀]
  rcases mem_union.mp he with he|he
  · rw [h.line he,pull_line m.sound he b (by simp [impulse,fixed]),if_pos (show e ∈ (C.diagram F b r).H from he)]
    simp only [impulse,if_true,held,Ne.symm (cur_ne_fixed _),Ne.symm (out_ne_fixed _),
      if_false,Tick.scale_zero,sum_const_zero,add_zero,Tick.scale_single,mul_one]
    rfl
  · rw [h.copy m.marked.disj he,if_neg (m.valid.noH he)]
    simp [copies,input,impulse,Ne.symm (out_ne_fixed _)]

end
end WM.Cable
