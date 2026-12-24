import WeightedMatching.HK.Programs

namespace WM.HK

variable {W : Type}

theorem fee_pos (l : ℕ) (m : Mode) (c : Control W) (r : Event W) : 1 ≤ fee l m c r := by
  cases r <;> simp [fee]
  split <;> omega

def cost (x : Config) (a : Active W) (r : Result W) : ℕ :=
  fee x.2.length x.1 (todo a) r.1

theorem cost_pos (x : Config) (a : Active W) (r : Result W) : 1 ≤ cost x a r :=
  fee_pos _ _ _ _

namespace P
open Machine Machine.Code

variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem skip_time (a : Active W) (s : RAM W) : skip.time a s ≤ 110 := by
  have := cut_time a.1 s
  unfold skip todo
  cell_time
  omega

theorem push_time (x : Config) (a : Active W) (e f : Edge W) (s : RAM W) :
    push.time ((x,a,e),f) s ≤ 400 := by
  have h := cut_time a.1 s
  have i := occupy_time e (HK.cut s a.1)
  have j := enter_time x.1 (src f) (HK.occupy (HK.cut s a.1) e)
  unfold src at j
  unfold push
  cell_time
  omega

theorem success_time (x : Config) (a : Active W) (e : Edge W) (s : RAM W) :
    success.time (x,a,e) s ≤ 350*cost x a (HK.success x a e s) := by
  have h := cut_time a.1 s
  have i := occupy_time e (HK.cut s a.1)
  have j := restart_time x a.2.1 (HK.occupy (HK.cut s a.1) e)
  unfold success
  cell_time
  simp only [cost,fee,HK.success,HK.todo,Sum.elim,List.length_cons,Nat.lt_succ_self,and_true]
  split_ifs at j ⊢ <;> omega

theorem exploreFree_time (x : Config) (a : Active W) (e : Edge W) (s : RAM W) :
    exploreFree.time (x,a,e) s ≤ 410*cost x a
      (if decide (label s a.1 ≤ 0) then HK.skip a s else HK.success x a e s) := by
  have h := skip_time a s
  have k := success_time x a e s
  have ht := cost_pos x a (HK.skip a s)
  have hu := cost_pos x a (HK.success x a e s)
  unfold exploreFree get label
  cell_time
  split <;> omega

theorem exploreTaken_time (x : Config) (a : Active W) (e f : Edge W) (s : RAM W) :
    exploreTaken.time ((x,a,e),f) s ≤ 500 := by
  have h := push_time x a e f s
  have i := skip_time a s
  unfold exploreTaken get
  cell_time
  split <;> omega

theorem explore_time (x : Config) (a : Active W) (e : Edge W) (s : RAM W) :
    explore.time (x,a,e) s ≤ 560*cost x a (HK.explore x a e s) := by
  have hc := cost_pos x a (HK.explore x a e s)
  unfold explore mate
  cell_time
  simp only [HK.explore,dst] at hc ⊢
  cases he : s.2 e.2.2.1 with
  | none =>
    have h := exploreFree_time x a e s
    simp only [he,Option.elim] at hc ⊢
    omega
  | some f =>
    have h := exploreTaken_time x a e f s
    simp only [he,Option.elim] at hc ⊢
    omega

theorem back_time (m : Mode) (a : Active W) (s : RAM W) :
    back.time (m,a) s ≤ 290 := by
  unfold back backEmpty todo pop raise set get
  cell_time
  cases a.2.2.2.head? with
  | none =>
    simp only [Option.elim]
    split <;> omega
  | some f =>
    have h := retreat_time m a.1 s
    have i := occupy_time f.2 (HK.retreat m s a.1)
    simp only [Option.elim]
    omega

theorem visit_time (x : Config) (a : Active W) (s : RAM W) :
    visit.time (x,a) s ≤ 690*cost x a (HK.visit x a s) := by
  have hc := cost_pos x a (HK.visit x a s)
  unfold visit get
  cell_time
  simp only [HK.visit,label,rest] at hc ⊢
  split_ifs at hc ⊢
  · omega
  · cases h : (s.1 a.1).2.1.head? with
    | none =>
      have := back_time x.1 a s
      simp only [h,Option.elim] at hc ⊢
      omega
    | some e =>
      have := explore_time x a e s
      simp only [h,Option.elim] at hc ⊢
      omega

theorem tick_time (x : Config) (c : Control W) (s : RAM W) :
    tick.time (x,c) s ≤ 750*fee x.2.length x.1 c (HK.tick x c s).1 := by
  obtain ⟨us,f,p⟩ := c
  unfold tick
  cell_time
  cases us with
  | nil => simp [HK.tick,fee]
  | cons u us =>
    have h := visit_time x (u,us,f,p) s
    have i := cost_pos x (u,us,f,p) (HK.visit x (u,us,f,p) s)
    simp only [cost,HK.todo,HK.tick,List.head?_cons,Option.elim,List.tail_cons] at h i ⊢
    omega

end P
end WM.HK
