import WeightedMatching.Loops
import Mathlib.Tactic.Ring

namespace WM.Program
open Machine Machine.Code
open Algo (board row Ready)

section Local

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem visitShift_time (M : Edges W) (s : Phase W) (r : Row W) :
    visitShift.time ((M,s),r) ≤ 126 * s.2.length + 38 := by
  have := shift_time r.2.1 s
  unfold visitShift
  scalar_time
  omega

theorem visitPath_time (M : Edges W) (s : Phase W) (r : Row W) :
    visitPath.time ((M,s),r) ≤ 13 := by
  unfold visitPath
  scalar_time
  omega

theorem visitMate_time (M : Edges W) (s : Phase W) (r : Row W) :
    visitMate.time ((M,s),r) ≤ 36 * M.length + 24 := by
  have := mate_time M (dst r.1)
  unfold visitMate
  scalar_time
  unfold dst at *
  omega

theorem visitSwap_time (M : Edges W) (s : Phase W) (r : Row W) :
    visitSwap.time ((M,s),r) ≤ 70 * ((Algo.path r).getD []).length + 44 := by
  have := removeAt_time ((Algo.path r).getD []) (dst r.1)
  have hp := visitPath_time M s r
  unfold visitSwap
  scalar_time
  unfold dst at *
  omega

theorem visitGrow_time (M : Edges W) (s : Phase W) (r : Row W) (m : Edge W) :
    visitGrow.time (((M,s),r),m) ≤
      70 * ((Algo.path r).getD []).length + 276 * s.2.length + 122 := by
  have ha := visitSwap_time M s r
  have hb := visitShift_time M s r
  have hc := grow_time m (r.1 :: WM.removeAt ((Algo.path r).getD []) (dst r.1))
    (Algo.shift (Algo.slack r) s)
  have hlen : (Algo.shift (Algo.slack r) s).2.length = s.2.length := List.length_map _
  rw [hlen] at hc
  unfold visitGrow
  scalar_time
  omega

theorem takeRow_time (M : Edges W) (s : Phase W) (r : Row W)
    (hl : ((Algo.path r).getD []).length ≤ M.length) :
    takeRow.time ((M,s),r) ≤ 106 * M.length + 276 * s.2.length + 175 := by
  have ha := visitShift_time M s r
  have hb := visitMate_time M s r
  have hc := visitPath_time M s r
  unfold takeRow
  scalar_time
  split
  · omega
  · cases eq : Algo.mate M (dst r.1) with
    | none => simp only [Option.elim]; omega
    | some m =>
      have hd := visitGrow_time M s r m
      simp only [Option.elim]
      omega

end Local

variable {W : Type} [AddCommGroup W] [One W] [Mul W] [Div W] [LinearOrder W] [IsOrderedAddMonoid W]
variable {E M : Edges W} {c : Edge W → W} {p : Prices W} {F : Forest W}
variable {s : Stage W} {G : Instance W}

omit [One W] [Mul W] [Div W] [IsOrderedAddMonoid W] in
theorem path_size (h : SearchInv E c M p F) (e : Edge W) :
    ((Algo.path (row p c F e)).getD []).length ≤ M.length := by
  simp only [row, Algo.path]
  cases he : F.alt (src e) with
  | none => simp
  | some P =>
    exact ((h.paths _ _ he).length h.dual.matching).le

omit [IsOrderedAddMonoid W] in
theorem step_time (h : SearchInv E c M p F) :
    step.time (M, board E c p F) ≤ 470 * E.length + 200 := by
  let b := board E c p F
  have hs : b.2.length = E.length := List.length_map _
  have hc := closest_time b.2
  have hm := h.dual.matching.length_le_edges
  change step.time (M,b) ≤ _
  unfold step
  scalar_time
  cases he : Algo.closest b.2 with
  | none => simp only [Option.elim]; omega
  | some r =>
    have hr : r ∈ b.2 := by
      have ht := Algo.closest_min b.2
      rw [he] at ht
      exact ht.1
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    have hd := takeRow_time M b (row p c F e) (path_size h e)
    simp only [Option.elim]
    omega

theorem searchLoop_time (h : Ready G.edges c s) :
    searchLoop.time (G.cap+1,s) ≤ 600 * (G.m+1) * (G.cap+1) := by
  have hcap := h.matching.length_le_cap
  obtain ⟨p,F,hd,hb⟩ := h
  have hlen : s.1.2.length = G.m := by rw [hb]; exact List.length_map _
  have hi := reset_time s.2 s.1
  rw [hlen] at hi
  unfold searchLoop
  apply le_trans (loop_le _ _ _ _
    (fun b => ∃ p F, SearchInv G.edges c s.2 p F ∧ b = board G.edges c p F)
    (470 * G.m + 220) ?_ ?_)
  · scalar_time
    have hmul := Nat.mul_le_mul_right G.m hcap
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at *
    rw [Nat.mul_comm G.m G.cap]
    omega
  · refine ⟨_,_,SearchInv.start hd,?_⟩
    rw [hb,Algo.reset_board]
  · rintro b ⟨p',F',h',rfl⟩
    constructor
    · have ht := step_time h'
      scalar_time
      unfold Instance.m
      omega
    · intro t he
      have hs := Algo.step_spec h'
      rw [he] at hs
      obtain ⟨p'',F'',h'',hb',_⟩ := hs
      exact ⟨_,_,h'',hb'⟩

theorem round_time (h : Ready G.edges c s) :
    round.time (G.cap+1,s) ≤ 600 * (G.m+1) * (G.cap+1) + 11 := by
  have ht := searchLoop_time h
  unfold round
  scalar_time
  cases iterate (Algo.step s.2) (G.cap + 1) (Algo.reset s.2 s.1) <;>
    simp only [Sum.elim] <;> omega

end WM.Program
