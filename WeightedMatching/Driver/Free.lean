import WeightedMatching.Mirror.Decode
import WeightedMatching.Driver.Rate

/-! The free-size maximum-weight and minimum-cost perfect answers are
returned together. The second invocation may reuse the first one's RAM. -/
namespace WM.Driver
open Machine Machine.Code
open Mirror (layout originals project)

abbrev Memory (σ : Type) (W : Type := ℝ) := Mirror.Map × Mirror.Originals W × σ

section
variable {σ W : Type} [AddCommGroup W]
variable (g : Effect σ (Input W) (Option (Edges W)))

def free (i : Input W) (s : Memory σ W) :=
  let saved := originals i.2 s.2.1
  let b := Mirror.built i.2 s.1
  let t := g b.1 s.2.2
  (t.1.elim [] (fun X => project 0 saved X),b.2,saved,t.2)

def both (i : Input W) (s : Memory σ W) :=
  let t := g i s.2.2
  let r := free g i (s.1,s.2.1,t.2)
  ((t.1,r.1),r.2)

def bothBound (b : Bound) : Bound :=
  fun n m => b n m + b (2*n) (4*m) + 3000*(m+1)

variable {g} [One W] [Mul W] [Div W] [LinearOrder W]

namespace P

def free (p : Cmd W g) : Cmd W (Driver.free g) :=
  (Cmd.onInput arg.snd Mirror.P.originals.left.right).before <|
    (Cmd.onInput arg.snd Mirror.P.built.left).seq <|
      p.right.right.seq Mirror.P.decode.left.right

def both (p : Cmd W g) : Cmd W (Driver.both g) :=
  p.right.right.bind <|
    (Cmd.onInput arg.fst (free p)).bind <|
      .pure (arg.fst.snd.pair arg.snd)

end P
end

noncomputable section
variable {σ : Type} {g : PerfFn σ}

variable {p : Cmd ℝ g} {b : Bound}

theorem free_spec (h : SolvesPerfect p b) (hb : Increasing b)
    (G : Instance ℝ) (s : Memory σ) :
    Best G.edges wt (free g G.input s).1 ∧
      (P.free p).time G.input s ≤ b (2*G.n) (4*G.m)+2200*G.m+280 := by
  let a := layout G.edges s.1
  have ha : Mirror.Layout G a := Mirror.layout_spec G s.1
  have hs := Mirror.stored G s.2.1
  obtain ⟨ho,ht⟩ := h ha.graph s.2.2
  refine ⟨ha.free hs ho,?_⟩
  have h₁ := Mirror.P.originals_time G.edges s.2.1
  have h₂ := Mirror.P.built_time G s.1
  have h₃ := (Mirror.P.decode_time ho (originals G.edges s.2.1)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ha.graph_size) _)
  have h₄ := ht.trans (hb _ _ _ _ ha.graph_vertices ha.graph_size)
  change p.time (Mirror.built G.edges s.1).1 s.2.2 ≤ _ at h₄
  change Mirror.P.decode.time (g (Mirror.built G.edges s.1).1 s.2.2).1 (originals G.edges s.2.1) ≤ _ at h₃
  change Mirror.P.originals.time G.edges s.2.1 ≤ 50*G.m+5 at h₁
  unfold P.free Cmd.onInput
  ram_time
  simp only [Instance.input]
  omega

theorem both_spec (h : SolvesPerfect p b) (hb : Increasing b) :
    Solves (P.both p) (bothBound b) := by
  intro G s
  obtain ⟨ho,ht⟩ := h G s.2.2
  obtain ⟨hf,hf'⟩ := free_spec h hb G (s.1,s.2.1,(g G.input s.2.2).2)
  refine ⟨(P.both p).run G.input s,⟨rfl,?_,?_⟩,fun _ h => h.1.symm⟩
  · rw [Cmd.value]; exact ⟨ho,hf⟩
  · change (P.both p).time G.input s ≤ _
    unfold P.both Cmd.onInput bothBound
    ram_time
    omega

end
end WM.Driver
