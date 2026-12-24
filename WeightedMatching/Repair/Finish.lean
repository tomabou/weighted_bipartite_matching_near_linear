import WeightedMatching.Repair.Charge

/-! Repeat the first necessary repair until either the bottom certificate
gives expansion or a sparse side is produced. The returned stack also
belongs to the part in the second case, for use after the cut. -/
namespace WM.Route.Repair
open Machine Machine.Code Cut
noncomputable section

abbrev Report := Stack × Option (List ℕ)
abbrev Task := Scene × Stack
def tick (g d : ℕ) (x : Task) : Stack ⊕ Report :=
  (review g d (x.1,none,x.2)).elim Sum.inl (fun r => .inr (x.2,r))
def run (g d : ℕ) (x : Task) :=
  iterate (fun l => tick g d (x.1,l)) (credit x.2+1) x.2
def finish (g d : ℕ) (x : Task) : Report :=
  (run g d x).elim (fun l => (l,none)) id

def bank (p : Rule) (g d : ℕ) := rate p g * (8*margin p) + (idle d+100)
def pay (p : Rule) (g d : ℕ) (l : Stack) := bank p g d*credit l
def endCost (d : ℕ) := idle d+100
def feeLast (p : Rule) (m : Mass) (g d : ℕ) (r : Report) :=
  endCost d + r.2.elim 0 (fun w => splitFee p g d*volume m w.toFinset)
def Finished (p : Rule) (V : Verts) (E : Edges) (m : Mass) (d : ℕ) (r : Report) :=
  Sound p V E m d r.1 ∧ r.2.elim (Expands V E m (quality p d)) (Scan.Found V E m (ratio p))

namespace P
def tick (g d : ℕ) : Code ℝ (Repair.tick g d) :=
  caseSum ((arg.fst.pair ((atom .none).pair arg.snd)).seq (review g d)) arg.snd.inl
    (arg.fst.snd.pair arg.snd).inr
def fuel : Code ℝ (fun x : Task => Repair.credit x.2+1) :=
  (arg.snd.seq credit).binary (atom .oneI) .plusI
def body (g d : ℕ) : Code ℝ (fun x : Task × Stack => Repair.tick g d (x.1.1,x.2)) :=
  (arg.fst.fst.pair arg.snd).seq (tick g d)
def run (g d : ℕ) : Code ℝ (Repair.run g d) := loop fuel arg.snd (body g d)
def finish (g d : ℕ) : Code ℝ (Repair.finish g d) :=
  caseSum (run g d) (arg.snd.pair (atom .none)) arg.snd

theorem body_time (g d : ℕ) (x : Task) (l : Stack) :
    (body g d).time (x,l) ≤ (review g d).time (x.1,none,l)+54 := by
  rw [body,time_seq,tick,time_caseSum,time_seq]
  cases Repair.review g d (x.1,none,l) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
    scalar_time <;> omega
end P

variable {s : Scene} {V : Verts} {E : Edges} {m : Mass} {g d : ℕ} {l : Stack}

theorem advance (h : SceneOK s V E m g d) (ha : Sound (law s) V E m d l) (x : Stack) :
    Continues (Sound (law s) V E m d) (Finished (law s) V E m d)
      credit (pay (law s) g d) (fun r => pay (law s) g d r.1) (feeLast (law s) m g d) l
      ((P.body g d).time ((s,x),l)) (tick g d (s,l)) := by
  obtain ⟨hl,γ,hh⟩ := ha
  have ho := check h (show 0+d = d by omega) (u := none) (show 0=0 by rfl) hl hh
  have ht := P.body_time g d (s,x) l
  dsimp only at ht
  rw [tick]
  cases he : review g d (s,none,l) with
  | inl y =>
    rw [he] at ho
    cases ho with
    | @more _ δ hy _ hh' hd hu =>
      refine ⟨⟨hh'.trans hl,δ,hy⟩,hd,?_⟩
      have := Nat.mul_le_mul_left (idle d+100) (show credit y+1 ≤ credit l from hd)
      unfold pay bank
      unfold pool at hu
      ring_nf at *; omega
  | inr r =>
    rw [he] at ho
    cases ho with
    | stop hh' hu =>
      refine ⟨⟨⟨hl,γ,hh⟩,hh'⟩,?_⟩
      simp only [feeLast,Option.elim,endCost]; omega
    | split hf hu =>
      refine ⟨⟨⟨hl,γ,hh⟩,hf⟩,?_⟩
      simp only [feeLast,Option.elim,endCost]; omega

theorem finish_spec (h : SceneOK s V E m g d) (ha : Sound (law s) V E m d l) :
    let r := finish g d (s,l)
    Finished (law s) V E m d r ∧
    (P.finish g d).time (s,l)+pay (law s) g d r.1 ≤
      pay (law s) g d l + idle d + feeLast (law s) m g d r := by
  obtain ⟨r,he,hf,ht⟩ := loop_result P.fuel arg.snd (P.body g d) (s,l) (Sound (law s) V E m d)
    (Finished (law s) V E m d) credit (pay (law s) g d)
    (fun r => pay (law s) g d r.1) (feeLast (law s) m g d) ha (Nat.lt_succ_self _)
    (fun _ hy => advance h hy l)
  change run g d (s,l) = .inr r at he
  change (P.run g d).time (s,l)+pay (law s) g d r.1 ≤ _ at ht
  simp only [finish,P.finish,time_caseSum,he,Sum.elim_inr,id]
  refine ⟨hf,?_⟩
  have := P.credit_time l
  rw [ha.1] at this
  simp only [P.fuel,binary,arg,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair] at ht; scalar_time; unfold idle; ring_nf at *; omega

end
end WM.Route.Repair
