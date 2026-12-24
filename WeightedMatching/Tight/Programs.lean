import WeightedMatching.Tight.Optimal
namespace WM.Tight.P
open Machine Machine.Code
variable {W : Type} [AddCommGroup W] [LinearOrder W] [One W] [Mul W] [Div W]

def tight : Code W (fun s : Stage W => Tight.tight s) :=
  (arg.fst.snd.filter (arg.snd.snd.fst.binary (atom .zero) .le)).map arg.snd.fst
def prepare : Code W (@Tight.prepare W _ _ _) :=
  (((atom (.flag true)).pair Program.bonus).pair arg).seq Program.prepare
def outer : Code W (fun x : ℕ × Stage W => iterate (Algo.round x.1) (x.1-1) x.2) :=
  loop (arg.fst.binary (atom .oneI) .minusI) arg.snd
    ((arg.fst.fst.pair arg.snd).seq Program.round)
def search : Code W (fun x : ℕ × Stage W => Tight.search x.1 x.2) :=
  caseSum outer (arg.snd.seq tight) arg.snd
def reduce : Code W (fun x : Input W => Tight.reduce x) :=
  (Program.fuel.pair (arg.snd.seq prepare)).seq search

theorem tight_time (s : Stage W) : tight.time s ≤ 120*s.1.2.length+20 := by
  unfold tight
  apply le_trans (map_le _ _ _ 5 (by intros; scalar_time; omega))
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (filter_le _ _ _ 12 (by intros; scalar_time; omega)) _) _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_filter_le _ _)) _) _)
  scalar_time; omega

theorem prepare_time (l : Edges W) : prepare.time l ≤ 270*l.length+56 := by
  have := Program.prepare_time (true,Algo.bonus l) l
  have := Program.bonus_time l
  unfold prepare; scalar_time; omega

variable [IsOrderedAddMonoid W] {G : Instance W} {s : Stage W} {c : Edge W → W}

theorem outer_time (h : Algo.Ready G.edges c s) :
    outer.time (G.cap+1,s) ≤ 640*(G.m+1)*(G.cap+1)^2 := by
  unfold outer
  apply le_trans (loop_le _ _ _ _ (Algo.Ready G.edges c)
    (600*(G.m+1)*(G.cap+1)+24) h ?_)
  · scalar_time; rw [Nat.add_sub_cancel]; ring_nf; omega
  · intro t ht
    refine ⟨?_,fun u hu => ?_⟩
    · have := Program.round_time ht
      scalar_time; omega
    · have hs := Algo.round_spec ht (Nat.lt_succ_of_le ht.matching.length_le_cap)
      rw [hu] at hs; exact hs.1

section
noncomputable section
variable {G : Instance ℝ} {M : Edges ℝ}

theorem search_time (hp : Perfect G M) :
    search.time (G.cap+1,Tight.prepare G.edges) ≤ 640*(G.m+1)*(G.cap+1)^2+120*G.m+30 := by
  obtain ⟨t,he,⟨p,F,_,hb⟩,_⟩ := completed hp
  have hu : Algo.Ready G.edges (score G.edges) (Tight.prepare G.edges) := Algo.seed_ready .. 
  have := outer_time hu
  have ht := tight_time t
  have hl : t.1.2.length=G.m := by rw [hb]; exact List.length_map _
  rw [hl] at ht
  unfold search; scalar_time; rw [he]; simp only [Sum.elim]; omega

theorem reduce_time (hp : Perfect G M) :
    reduce.time G.input ≤ 1200*(G.m+1)^3 := by
  have hs := search_time hp
  have ht := prepare_time G.edges
  have hu := Program.fuel_time G.input
  have hc : G.cap≤G.m := Nat.min_le_left _ _
  have hh := Nat.mul_le_mul_left (640*(G.m+1)) (Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) 2)
  have he : Program.budget G.input=G.cap+1 := rfl
  unfold reduce; scalar_time; rw [he]
  change Program.fuel.time G.input + (3+prepare.time G.edges+1)+1+
    search.time (G.cap+1,Tight.prepare G.edges)+1≤_
  change Program.fuel.time G.input≤15*G.m+40 at hu
  change prepare.time G.edges ≤ 270*G.m+56 at ht
  ring_nf at hh hs ⊢; omega
end
end
end WM.Tight.P
