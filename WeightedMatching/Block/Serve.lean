import WeightedMatching.Block.Divide
namespace WM.Route.Block
open Cut Refine Finset Machine Machine.Code
open Repair (bitsOf)
noncomputable section
abbrev Request := (Param × Directory) × Packet
def serve (g d : ℕ) (x : Request) : Packet ⊕ Split :=
  (Shard.step g d (x.1.1.2,x.2.1)).elim (fun y => .inl (y,x.2.2))
    (fun r => .inr (split (bitsOf x.1.1.1) x.1.2 x.2 r.1 r.2))

namespace P
def serve (g d : ℕ) : Code ℝ (Block.serve g d) :=
  caseSum ((arg.fst.fst.snd.pair arg.snd.fst).seq (Shard.P.step g d))
    (arg.snd.pair arg.fst.snd.snd).inl
    ((((arg.fst.fst.fst.fst.seq Repair.P.bitsOf).pair arg.fst.fst.snd).pair
      (arg.fst.snd.pair arg.snd)).seq split).inr
end P

inductive Reply (a : Setup) (z : World) (V : Verts) (x : Packet)
    (t : ℕ) : Packet ⊕ Split → Prop
  | steady {y : Packet} (hy : Record a z V y True)
      (size : Shard.active y.1 = Shard.active x.1)
      (time : t+a.value y ≤ a.value x+Panel.price a.p a.g a.d+80) :
        Reply a z V x t (.inl y)
  | fork {u : Split} {c j : ℕ}
      (hb : Branch a z V x j c u) (time : t ≤ j+80) : Reply a z V x t (.inr u)

variable {a : Setup} {z : World} {s : Owners} {V : Verts} {t : Board} {l : List ℕ}
  {x : Packet} {D : Directory} {p : Prop}

theorem serve_spec (hz : Sized a z) (hi : Index a.n z.X z.r D) (hv : V ⊆ z.V)
    (hx : Record a z V x p) :
    let r := ((a.index,D),x)
    Reply a z V x ((P.serve a.g a.d).time r) (serve a.g a.d r) := by
  obtain ⟨m,h,_⟩ := hx
  have ht := Shard.step_spec a.ok h.shard
  dsimp only [serve,P.serve,Setup.index,time_caseSum]
  cases he : Shard.step a.g a.d (a.θ,x.1) with
  | inl y =>
    rw [he] at ht
    cases ht with
    | steady hy hex hp =>
      refine .steady ⟨m,⟨hy,h.amount,h.guard⟩,fun _ => hex⟩ (hy.ok.size.trans h.shard.ok.size.symm) ?_
      have := hp a.overhead
      unfold Setup.value; scalar_time; simp only [he,Sum.elim_inl]; omega
  | inr r =>
    rw [he] at ht
    cases ht with
    | @split y b w hf hy hb hd ht =>
      have ho := direct (p := (y,b)) h hf hy hb hd ht
      obtain ⟨h1,h2,h3⟩ := oriented hz hv h hf.sub
        (h.amount.partition hf.nodup hf.sub).2 ho
      have hw : w.length ≤ volume m w.toFinset := by
        rw [← List.toFinset_card_of_nodup hf.nodup,← volume_unit]
        exact sum_le_sum fun v hm => h.shard.ok.1.positive v (hf.sub hm)
      have hu := Block.branch (p := (y,b)) hi hv rfl h1 h2 h3 hw hf.nonempty
      refine .fork hu ?_
      unfold Repair.P.bitsOf
      scalar_time; simp only [he,Sum.elim_inr]; unfold Setup.n; omega
end
end WM.Route.Block
