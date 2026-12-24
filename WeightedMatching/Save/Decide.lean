import WeightedMatching.Save.Choice
namespace WM.Save.P
open Machine Machine.Code
noncomputable section

def fixed {A : Type} {i : A → ℕ} {x : A → ℝ} (v : Code ℝ i) (a : Code ℝ x) :
    Code ℝ (fun u => reset (i u) (x u)) := v.pair a.inl
def two {A : Type} {i j : A → ℕ} {x y : A → ℝ} (v : Code ℝ i) (w : Code ℝ j)
    (a : Code ℝ x) (b : Code ℝ y) :
    Code ℝ (fun u => [reset (i u) (x u),reset (j u) (y u)]) :=
  (fixed v a).binary ((fixed w b).binary (atom .nil) .cons) .cons
def refresh : Code ℝ (fun a : ℕ × ℝ × ℝ => Save.refresh a.1 a.2.1 a.2.2) :=
  let x := arg.snd.fst
  let h := (arg.snd.snd.binary (x.binary x .plus) .le).unary .negB
  (branch h ((fixed arg.fst x).binary (atom .nil) .cons) (atom .nil)).castFun
    (by intro a; simp [Save.refresh,two_mul])
def removeAt : Code ℝ (fun a : RemoveIn => Save.removeAt a.1 a.2.1 a.2.2.1
    a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  let j := arg.snd.fst
  let x := arg.snd.snd
  let y := x.snd
  let p := (arg.fst.pair (x.fst.pair y.fst)).seq refresh
  let q := (j.pair y.snd).seq refresh
  (p.append (branch (arg.fst.binary j .eqI) (atom .nil) q)).castFun
    (by intro a; simp [Save.removeAt])
def markAt : Code ℝ (fun a : MarkIn => Save.markAt a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  branch (arg.snd.snd.fst.binary (atom .zeroI) .eqI)
    (two arg.fst arg.snd.fst arg.snd.snd.snd.fst arg.snd.snd.snd.snd) (atom .nil)
def divideAt : Code ℝ (fun a : DivideIn => Save.divideAt a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  let u := arg.snd.fst.binary (atom .zeroI) .eqI
  let v := arg.snd.snd.fst.binary (atom .zeroI) .eqI
  let r := arg.snd.snd.snd
  let x := arg.fst.fst
  let y := arg.fst.snd.fst
  let z := x.pair arg.fst.snd.snd.inr
  branch v (branch u (atom .nil)
    (z.binary ((x.pair (r.fst.pair r.snd.snd)).seq refresh) .cons))
    (two x y (branch u (atom .zero) r.fst) r.snd.fst)
def news : Code ℝ Save.news :=
  caseSum arg.snd (arg.fst.fst.binary (atom .nil) .cons) (atom .nil)
def dirty : Code ℝ Save.dirty := arg.flatMap (arg.snd.seq news)
def ids : Code ℝ Save.ids := arg.map arg.snd.fst

theorem refresh_time (i : ℕ) (x t : ℝ) : refresh.time (i,x,t) ≤ 42 := by
  rw [refresh,time_castFun]; unfold fixed; scalar_time; split <;> omega
theorem removeAt_time (a : RemoveIn) : removeAt.time a ≤ 200 := by
  have := refresh_time a.1 a.2.2.1 a.2.2.2.1
  have := refresh_time a.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  change refresh.time (a.2.1,a.2.2.2.2) ≤ 42 at this
  have hl : (Save.refresh a.1 a.2.2.1 a.2.2.2.1).length ≤ 1 := by
    unfold Save.refresh; split <;> simp
  rw [removeAt,time_castFun]; apply le_trans (append_le ..); scalar_time; split <;> omega
theorem markAt_time (a : MarkIn) : markAt.time a ≤ 80 := by
  unfold markAt two fixed; scalar_time; split <;> omega
theorem divideAt_time (a : DivideIn) : divideAt.time a ≤ 180 := by
  have := refresh_time a.1.1 a.2.2.2.1 a.2.2.2.2.2
  unfold divideAt two fixed; scalar_time; split_ifs <;> omega
theorem news_time (e : Edit) : news.time e ≤ 30 ∧ (Save.news e).length ≤ 1 := by
  unfold news Save.news; scalar_time; cases e.2 <;> simp
theorem dirty_time (l : Edits) : dirty.time l ≤ 125*l.length+7 := by
  apply le_trans (flatMap_le _ _ _ 34 1 ?_)
  · scalar_time; omega
  · intro e _; obtain ⟨ht,hh⟩ := news_time e; exact ⟨by scalar_time; omega,hh⟩
theorem ids_time (l : Edits) : ids.time l ≤ 50*l.length+7 := by
  apply le_trans (map_le _ _ _ 5 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega
end
end WM.Save.P
