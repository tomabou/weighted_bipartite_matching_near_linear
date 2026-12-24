import WeightedMatching.Shard.Build

/-! Static unit decomposition with a bound on edges left between
pieces. Vertices and edge numbers are arbitrary bounded indices. -/
namespace WM.Route.Shard
open Cut Repair Panel Machine Machine.Code
noncomputable section

abbrev Query := ℕ × Instance
def assemble (g d : ℕ) (x : Query) : Pile :=
  x.2.2.1.head?.elim [] (fun _ => solve g d (x.1,build d x.2))

structure Decomposed (p : Rule) (d θ : ℕ) (w : List ℕ) (l : List Edge) (q : Pile) : Prop where
  blocks : ∀ a ∈ q, Stable p d θ l.toFinset a
  perm : (listed q).Perm w
  length : q.length ≤ w.length
  mass : total active q ≤ 2*(w.length+2*l.length)
  cross : ∃ k, total (kept l.toFinset) q+k = l.length ∧
      ratio p*k ≤ 2*logOf p*(w.length+2*l.length)

def cost (p : Rule) (g d θ : ℕ) :=
  changeFee p g d + 4*factor p g d θ*logOf p + 4*(Panel.price p g d+200) +22*d+500
namespace P
def run (g d : ℕ) : Code ℝ (fun x : Query => Shard.solve g d (x.1,Shard.build d x.2)) :=
  (arg.fst.pair (arg.snd.seq (build d))).seq (solve g d)
def assemble (g d : ℕ) : Code ℝ (Shard.assemble g d) :=
  caseOpt (arg.snd.snd.fst.unary .head?) (atom .nil) (arg.fst.seq (run g d))

theorem assemble_time (g d : ℕ) (a : Query) :
    (assemble g d).time a ≤ (run g d).time a+25 := by
  rw [assemble,time_caseOpt]
  cases a.2.2.1.head? <;> simp only [Option.elim] <;> scalar_time <;> omega
end P

variable {p : Rule} {g d θ : ℕ} {w : List ℕ} {l : List Edge}

theorem assemble_spec (hp : Rules p g d θ) (h : Data p w l) :
    Decomposed p d θ w l (assemble g d (θ,p,w,l)) ∧
    (P.assemble g d).time (θ,p,w,l) ≤ cost p g d θ*(w.length+l.length+1) := by
  by_cases he : w = []
  · subst w
    have hl : l=[] := by
      by_contra hn
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil l hn
      have := (h.closed _ (List.mem_toFinset.mpr he)).1
      simp at this
    subst l
    refine ⟨⟨by simp [assemble],by simp [assemble,listed],le_rfl,le_rfl,⟨0,rfl,Nat.zero_le _⟩⟩,?_⟩
    rw [P.assemble,time_caseOpt]; simp only [List.head?_nil,Option.elim_none]
    unfold cost; scalar_time; simp only [List.length_nil]; omega
  obtain ⟨hx,hb⟩ := build_spec hp h he
  obtain ⟨ho,ht⟩ := solve_spec hp hx
  have ha : assemble g d (θ,p,w,l) = solve g d (θ,build d (p,w,l)) := by
    cases w <;> simp_all only [not_true_eq_false,assemble,List.head?_cons,Option.elim_some]
  have he' := hx.ok.size
  rw [base_volume h.closed,initialVol,List.toFinset_card_of_nodup h.points,
    List.toFinset_card_of_nodup h.edges] at he'
  change active _ = _ at he'
  have hs : integral (build d (p,w,l)) ≤ logOf p*(w.length+2*l.length) := by
    rw [← he']
    exact reserve_bound (logOf p) (active (build d (p,w,l))) (by rw [active,hx.ok.size]; have := hx.fit; omega)
  rw [ha]
  have hperm := List.perm_of_nodup_nodup_toFinset_eq hx.points.1 h.points hx.points.2
  refine ⟨⟨ho.blocks,ho.perm.trans hperm,ho.length.trans hperm.length_eq.le,?_,?_⟩,?_⟩
  · exact (ho.mass hp hx).trans (Nat.mul_le_mul_left _ he'.le)
  · obtain ⟨k,hk,hu,_⟩ := ho.supply
    rw [kept,hx.points.2,induced_eq h.closed,List.toFinset_card_of_nodup h.edges] at hk
    exact ⟨k,hk,hu.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs)⟩
  · have := Nat.mul_le_mul_left (factor p g d θ*2) hs
    rw [amount,he',add_zero] at ht
    apply (P.assemble_time _ _ _).trans
    unfold P.run cost; scalar_time; ring_nf at *; omega

end
end WM.Route.Shard
