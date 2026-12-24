import WeightedMatching.Cable.Lift
namespace WM.Cable
open Atlas (Chart net)
open Layer (SetE Arc)
open Scale (Vec)
open Finset Batch Lift
noncomputable section
variable {F : SetE} {e : Arc} {C : Chart} {b : Vec ℕ} {y : Board}
  {r χ A : ℝ} {q : Oracle.Q} {s : Oracle.Answer} {a : Priority.Bid}

def relay (u : ℕ) (c t : ℝ) :=
  impulse (cur u) c + (if 0<t then impulse (held u) (0-c) else (0:Data))
theorem abs_sign (a : Priority.Bid) : |Oracle.sign a|=1 := by
  rw [Oracle.sign_eq]; split <;> simp
theorem act (m : Oracle.Model C F b r χ A) (h : Wired C F b y) {u : ℕ} (hu : u ∈ C.nodes)
    (he : e ∈ C.a.H ∪ F) (x : ℝ) :
    let T := C.diagram F b r
    read (board y (relay u x (C.value u))) e=Tick.mul x
      ((point (Level.relay T (T.cur u)) e).plus
        (Tick.mul (-1) (point (Level.relay T (T.saved u)) e))) := by
  dsimp only
  rw [relay,plus,Tick.plus_eq,Tick.scale_add,Tick.scale_scale,mul_neg_one]
  exact congrArg₂ (·+·) (current m h hu he x)
    ((saved m h hu he (0-x)).trans (by rw [zero_sub]))
theorem local_cut (m : Oracle.Model C F b r χ A) (h : Wired C F b y)
    (ha : Oracle.Selected C s (some a)) (q : Oracle.Q) :
    Cut (C.a.H ∪ F) (Oracle.result (C.diagram F b r) q (some a))
      (board y (relay a.1 (Oracle.sign a) (C.value a.1))) := by
  obtain ⟨hu,he,_,_,_⟩ := ha
  have hl := (Level.local_motion m.valid hu).scale (Oracle.sign a)
  have hd : (C.diagram F b r).J a.1=a.2.2 :=
    (Flow.denom_eq m.sound _ _ _ _).trans (congrArg (fun x : Priority.Bid => x.2.2) he).symm
  rw [abs_sign,one_mul,hd] at hl
  refine ⟨Shows.quiet h _,motion_congr (hl.agree ?_) (fun _ he => act m h hu he _)⟩
  intro e _
  change Oracle.sign a * Atlas.ends.B _ e =
    Atlas.ends.B (Oracle.orient a ((C.diagram F b r).localDir a.1)) e
  rw [Tree.Ends.B,Tree.Ends.B,Oracle.orient_eq,Oracle.orient_eq,mul_sub]

end
end WM.Cable
