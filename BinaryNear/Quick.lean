import WeightedMatching.Tight.Programs

/-!
In the finite-size branch the successive augmentations have already
found an optimal assignment. Return it without any isolation tests.
-/
namespace WM.BinaryNear
open Machine Machine.Code

section
variable {W : Type} [AddCommGroup W] [LinearOrder W] [One W] [Mul W] [Div W]

def close (k : ℕ) (s : Stage W) :=
  (iterate (Algo.round k) (k-1) s).elim Prod.snd id
def quick (i : Input W) := close (Program.budget i) (Tight.prepare i.2)

namespace P
def close : Code W (fun x : ℕ × Stage W => BinaryNear.close x.1 x.2) :=
  caseSum Tight.P.outer arg.snd.snd arg.snd
def quick : Code W (@BinaryNear.quick W _ _ _) :=
  (Program.fuel.pair (arg.snd.seq Tight.P.prepare)).seq close
end P
end

variable {G : Instance ℝ}
theorem quick_correct (hp : ∃ m, Perfect G m) : Cheapest G (quick G.input) := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨t,he,ht,htp⟩ := Tight.completed hm
  change Cheapest G (close (G.cap+1) (Tight.prepare G.edges))
  rw [close,he]
  apply (Tight.filter_correct ht htp).done _ htp
  obtain ⟨p,F,hd,hb⟩ := ht
  rw [Tight.tight_eq t G.edges (Tight.score G.edges) p F hb]
  intro e ha
  exact List.mem_filter.mpr ⟨htp.sub ha,decide_eq_true (hd.tight _ ha).le⟩

namespace P
theorem close_time (G : Instance ℝ) :
    close.time (G.cap+1,Tight.prepare G.edges) ≤ 640*(G.m+1)*(G.cap+1)^2+20 := by
  have hu : Algo.Ready G.edges (Tight.score G.edges) (Tight.prepare G.edges) := Algo.seed_ready ..
  have := Tight.P.outer_time hu
  unfold close; scalar_time
  cases iterate (Algo.round (G.cap+1)) (G.cap+1-1) (Tight.prepare G.edges) <;>
    simp only [Sum.elim] <;> omega

theorem quick_time (G : Instance ℝ) : quick.time G.input ≤ 1200*(G.m+1)^3 := by
  have hs := close_time G
  have ht := Tight.P.prepare_time G.edges
  have hu := Program.fuel_time G.input
  have hc : G.cap≤G.m := Nat.min_le_left _ _
  have hh := Nat.mul_le_mul_left (640*(G.m+1)) (Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) 2)
  have he : Program.budget G.input=G.cap+1 := rfl
  unfold quick; scalar_time; rw [he]
  change Program.fuel.time G.input + (3+Tight.P.prepare.time G.edges+1)+1+
    close.time (G.cap+1,Tight.prepare G.edges)+1≤_
  change Program.fuel.time G.input≤15*G.m+40 at hu
  change Tight.P.prepare.time G.edges ≤ 270*G.m+56 at ht
  ring_nf at hh hs ⊢; omega
end P
end WM.BinaryNear
