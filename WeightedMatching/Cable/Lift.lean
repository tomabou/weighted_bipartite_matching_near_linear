import WeightedMatching.Cable.Propagation
namespace WM.Cable
open Atlas (Chart Picture net)
open Layer (SetE Arc key)
open Scale (Vec)
open Finset Batch Lift
noncomputable section
variable {F : SetE} {e : Arc} {C : Chart} {b : Vec ℕ} {y : Board} {z : Data}
  {u : ℕ} {r χ A : ℝ} {q : Oracle.Q}

theorem lift_price (m : Oracle.Model C F b r χ A) (h : Wired C F b y)
    (hc : Price (C.children F b) q z) (o : Option Priority.Bid) :
    Price (C.a.H ∪ F) (Oracle.result (C.diagram F b r) q o) (board y (impulse fixed 1+z)) := by
  have ht := hc
  rw [← Chart.list_eq m.marked b r] at ht
  have hs := Level.price m.valid (project (T:=C.diagram F b r) m.keys
    (x:=(net (Atlas.listOf (C.diagram F b r))).res q.p) (Atlas.residual_eq _ q.p) ht)
  refine ⟨Shows.quiet h _,motion_congr hs ?_⟩
  intro e he
  rw [plus]
  exact congrArg₂ (·+·) (baseline m h he) (send m h hc.1 he)

theorem lift_cut (m : Oracle.Model C F b r χ A) (h : Wired C F b y)
    (hc : Cut (C.children F b) q z) :
    Cut (C.a.H ∪ F) (Oracle.result (C.diagram F b r) q none) (board y z) := by
  have ht := hc
  rw [← Chart.list_eq m.marked b r] at ht
  have hs := Level.cut m.valid (project (T:=C.diagram F b r) m.keys
    (x:=Atlas.ends.B q.d) (Atlas.diff_eq _ q.d) ht)
  exact ⟨Shows.quiet h _,motion_congr hs (fun _ he => send m h hc.1 he)⟩

theorem current (m : Oracle.Model C F b r χ A) (h : Wired C F b y) (hu : u ∈ C.nodes)
    (he : e ∈ C.a.H ∪ F) (a : ℝ) :
    let T := C.diagram F b r
    read (board y (impulse (cur u) a)) e=Tick.mul a (point (Level.relay T (T.cur u)) e) := by
  dsimp only
  rw [read,board,point,Level.relay]
  rcases mem_union.mp he with he|he
  · rw [h.line he,pull_line m.sound he b (by simp [impulse]),
      if_pos (show e ∈ (C.diagram F b r).H from he)]
    simp only [impulse,cur_ne_fixed,held,cur_ne_out,if_false,cur_eq,Tick.scale_zero,sum_const_zero,
      add_zero,zero_add]
    rw [sum_eq_single_of_mem u hu,if_pos rfl,main_eq m.sound he hu F b r,
      Tick.scale_single,Tick.scale_single,mul_comm]; rfl
    intro i _ hn; rw [if_neg (Ne.symm hn),Tick.scale_zero]
  · rw [h.copy m.marked.disj he,if_neg (m.valid.noH he)]
    simp [copies,input,impulse]

theorem saved (m : Oracle.Model C F b r χ A) (h : Wired C F b y) (hu : u ∈ C.nodes)
    (he : e ∈ C.a.H ∪ F) (a : ℝ) :
    let T := C.diagram F b r
    read (board y (if 0<C.value u then impulse (held u) a else 0)) e=
      Tick.mul a (point (Level.relay T (T.saved u)) e) := by
  dsimp only
  rw [read,board,point,Level.relay]
  rcases mem_union.mp he with he|he
  · rw [h.line he,if_pos (show e ∈ (C.diagram F b r).H from he)]
    split
    · next hp =>
      have ha : C.lit u := m.sound.t_active (Atlas.in_grid.mp hu) hp
      rw [pull_line m.sound he b (by simp [impulse,held])]
      have hh (v : ℕ) : held u≠cur v := out_ne_cur _ _
      have hf : held u≠fixed := out_ne_fixed _
      simp only [impulse,hf,hh,if_false,held_eq,Tick.scale_zero,sum_const_zero,zero_add]
      rw [sum_eq_single_of_mem u hu,if_pos rfl,old_eq m.sound he hu ha F b r,
        Tick.scale_single,Tick.scale_single,mul_comm]; rfl
      intro i _ hn; rw [if_neg (Ne.symm hn),Tick.scale_zero]
    · next hn =>
      have ht : u ∉ (C.diagram F b r).tree := fun hx => hn (Chart.mem_tree.mp hx).2
      rw [m.valid.saved_zero hu ht he,pull_line m.sound he b (show (0:Data) 0=0 from rfl)]
      simp
  · rw [h.copy m.marked.disj he,if_neg (m.valid.noH he)]
    split <;> simp [copies,input,impulse]
end
end WM.Cable
