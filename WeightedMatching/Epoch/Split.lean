import WeightedMatching.Epoch.Robust
import WeightedMatching.Epoch.Prune
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE Arc key)
open Oracle (Lists Arcs Scope)
open Atlas (net)
open Scale (Vec)
noncomputable section

abbrev Calendar := (ℕ × ℕ) × ℕ × ℕ
abbrev Parts := List ℕ × Protect.Result × Arcs
def Plan.cal (c : Plan) : Calendar := ((c.n,c.k),c.N,c.j)
def divide (D : ℕ) (a : Calendar × Arcs) : Parts :=
  let vs := Oracle.sites a.1.1.1 a.2
  let z := Sizing.solve D (a.1,vs,a.2)
  (vs,z,prune a.1.1.1 a.2 z.2.1)

structure Split (c : Plan) (E : SetE) (B : Base) (x : Parts) : Prop where
  limits : Ruler.Limits B c.n c.k c.N
  vertices : x.1.toFinset=B.X
  unique : x.1.Nodup
  ordinary : Lists B.E x.2.2
  allowed : c.allowed B.E
  union : B.E ∪ x.2.1.2.1.toFinset=E
  apart : Disjoint B.E x.2.1.2.1.toFinset
  fresh : x.2.1.2.1.Nodup
  small : x.2.1.2.1.length≤c.initialSize
  guard : Guard c B x.2.1.1 x.2.1.2.2 E

namespace P
def divide (D : ℕ) : Code ℝ (Epoch.divide D) :=
  ((arg.fst.fst.fst.pair arg.snd).seq Oracle.P.sites).extend (
    ((arg.fst.fst.pair (arg.snd.pair arg.fst.snd)).seq (Sizing.P.solve D)).extend (
      let n := arg.fst.fst.fst.fst.fst
      let l := arg.fst.fst.snd
      let v := (n.pair (l.pair arg.snd.snd.fst)).seq prune
      arg.fst.snd.pair (arg.snd.pair v)))
theorem divide_time (D : ℕ) (a : Calendar) (l : Arcs) :
    let vs := Oracle.sites a.1.1 l
    let z := Sizing.solve D (a,vs,l)
    (divide D).time (a,l)≤(Sizing.P.solve D).time (a,vs,l)+
      1800*(a.1.1+1)*(l.length+z.2.1.length+1) := by
  have := Oracle.P.sites_time a.1.1 l
  have := prune_time a.1.1 l (Sizing.solve D (a,Oracle.sites a.1.1 l,l)).2.1
  unfold divide; scalar_time; ring_nf at *; omega
end P

variable {c : Plan} {E : SetE} {z : Protect.Result} {vs : List ℕ} {l : Arcs}
theorem split_of_chosen (hc : c.Sound) (hb : c.allowed E) (hl : Lists E l)
    (hv : Scope c.n E vs) (hz : Chosen c E z) :
    ∃ B, Split c E B (vs,z,prune c.n l z.2.1) := by
  let H := E \ z.2.1.toFinset
  have hs : H ⊆ E := sdiff_subset
  have hr := Atlas.Bounded.toRegular hb
  have hu := hr.sub hs
  let B : Base := ⟨vs.toFinset,H,fun e he => hv.cover e (hs he),hu.keys,hu.pos⟩
  have hp := data hc hb hl hv
  have hc' : vs.toFinset.card+H.card≤c.N := by
    rw [List.toFinset_card_of_nodup hv.unique]
    apply le_trans (Nat.add_le_add_left (card_le_card hs) _)
    rw [← hl.length]; exact hp.cover
  have hlim : Ruler.Limits B c.n c.k c.N :=
    ⟨hc',hv.nonempty,hc.max,fun _ he => (hu.data _ he).key,hv.fit,fun _ he => (hu.data _ he).lower,
      fun _ he => (Atlas.Bounded.upper hb (hs he)).trans hc.upper⟩
  exact ⟨B,hlim,rfl,hv.unique,pruned hr hl hz.sub,Atlas.Bounded.sub hb hs,
    sdiff_union_of_subset hz.sub,disjoint_left.mpr (fun _ he => (mem_sdiff.mp he).2),
    hz.nodup,hz.small,⟨hz.baseline.le,hz.all⟩⟩

theorem split_spec (hc : c.Sound) (hb : c.allowed E) (hl : Lists E l) :
    (∃ B, Split c E B (divide c.D (c.cal,l))) ∧
    (P.divide c.D).time (c.cal,l)≤c.priceCost+c.localRate*c.N := by
  let vs := Oracle.sites c.n l
  have hv := Oracle.scope (Atlas.Bounded.toRegular hb) hl
  obtain ⟨hz,ht⟩ := chosen hc hb hl hv
  refine ⟨split_of_chosen hc hb hl hv hz,?_⟩
  have hm : (c.solve vs l).2.1.length ≤ E.card :=
    (List.toFinset_card_of_nodup hz.nodup).symm.le.trans (card_le_card hz.sub)
  apply (P.divide_time c.D c.cal l).trans
  apply Nat.add_le_add ht
  apply Nat.mul_le_mul
  · have := c.localRate_ge; unfold Plan.cal; simp only; omega
  · have := hc.enough; have := Atlas.Bounded.card hb
    change l.length+(c.solve vs l).2.1.length+1 ≤ _
    rw [hl.length]; omega
end
end WM.Epoch
