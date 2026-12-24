import WeightedMatching.Epoch.Batch
import WeightedMatching.Epoch.Split
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Track (Scene)
open Wiring (Log)
open Save (Gains)
open Canopy (height Device Ladder)
noncomputable section

abbrev Request := (ℕ × ℕ) × Gains × Parts
abbrev Draft := ((Fixed × Registry.Book) × Local) × Log × Gains
abbrev SetUp := (Calendar × ℕ) × Gains × Parts
def initFlow (n h : ℕ) (g : Gains) (vs : List ℕ) (y : Device) (l : List ℕ) :=
  Flow.applyAll (Atlas.next n) (Flow.origin n h g vs) (Flow.changes n h [] y.2.2 l)
def draft (D : ℕ) (a : Request) (y : Device) (l : List ℕ) : Draft :=
  let n := a.1.1
  let d := a.1.2
  let z := a.2.2
  let p := z.2.1.1
  let m : Fixed := ((a.1,p),Trie.mask n z.1)
  let t := Priority.refresh n (height D) y.2.2 .empty l
  let u := Wiring.first d ((n,height D),y.2.2,p) z.2.2
  let g := initFlow n (height D) a.2.1 z.1 y l
  (((m,Registry.build n z.2.2),y,t),u,g)
def assemble (D : ℕ) (a : Request) (y : Device) :=
  draft D a y (Notify.gather D a.1.1 y).2.1
def canopy (a : SetUp) : Canopy.Start :=
  (((a.1.1.1,a.1.1.2.1),a.2.2.1,a.2.2.2.2),a.2.1)
def setup (D : ℕ) (a : SetUp) :=
  assemble D ((a.1.1.1.1,a.1.2),a.2) (Canopy.start D (canopy a))

namespace P
abbrev FlowInput := (ℕ × ℕ) × (Gains × List ℕ) × Device × List ℕ
def initFlow : Code ℝ (fun a : FlowInput =>
    Epoch.initFlow a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2) :=
  let g := (arg.fst.pair arg.snd.fst).seq Flow.P.origin
  let z := arg.fst.pair ((atom .nil).pair arg.snd.snd.fst.snd.snd)
  let l := (z.pair arg.snd.snd.snd).seq Flow.P.changes
  ((arg.fst.fst.seq Atlas.P.next).pair (g.pair l)).seq Flow.P.applyAll
def draft (D : ℕ) : Code ℝ (fun a : Request × Device × List ℕ => Epoch.draft D a.1 a.2.1 a.2.2) :=
  let nd := arg.fst.fst
  let n := nd.fst
  let nh := n.pair (nat (height D))
  let z := arg.fst.snd.snd
  let p := z.snd.fst.fst
  let y := arg.snd.fst
  let m := (nd.pair p).pair ((n.pair z.fst).seq Trie.P.mask)
  let r := (n.pair z.snd.snd).seq Registry.P.build
  let t := ((nh.pair y.snd.snd).pair ((atom .empty).pair arg.snd.snd)).seq Priority.P.refresh
  let uv := nh.pair (y.snd.snd.pair p)
  let u := (nd.snd.pair (uv.pair z.snd.snd)).seq Wiring.P.first
  let g := (nh.pair ((arg.fst.snd.fst.pair z.fst).pair arg.snd)).seq initFlow
  ((m.pair r).pair (y.pair t)).pair (u.pair g)
def assemble (D : ℕ) : Code ℝ (fun a : Request × Device => Epoch.assemble D a.1 a.2) :=
  let l := (arg.fst.fst.fst.pair arg.snd).seq (Notify.P.gather D)
  (arg.fst.pair (arg.snd.pair l.snd.fst)).seq (draft D)
def canopy : Code ℝ Epoch.canopy :=
  let u := arg.fst.fst.fst.pair arg.fst.fst.snd.fst
  let z := arg.snd.snd
  (u.pair (z.fst.pair z.snd.snd)).pair arg.snd.fst
def setup (D : ℕ) : Code ℝ (Epoch.setup D) :=
  let a := (arg.fst.fst.fst.fst.pair arg.fst.snd).pair arg.snd
  (a.pair (canopy.seq (Canopy.P.start D))).seq (assemble D)

theorem initFlow_time (g : Gains) (vs : List ℕ) (y : Device) {n h : ℕ} {l : List ℕ}
    (hl : Save.onList (Atlas.grid h n) l) :
    initFlow.time ((n,h),(g,vs),y,l) ≤ 17000*(n+h+1)*(vs.length+l.length+1) := by
  have := Flow.P.origin_time n h g vs
  have := Flow.P.changes_time [] y.2.2 hl
  have hh := Flow.P.applyAll_time (Atlas.next n) (Flow.origin n h g vs) (Flow.changes n h [] y.2.2 l)
  rw [Flow.changes_length] at hh
  unfold initFlow Atlas.P.next; scalar_time; rw [nat_time]; unfold Atlas.next at *; ring_nf at *; omega
theorem draft_time (D n d : ℕ) (g : Gains) (z : Parts) (y : Device) {l : List ℕ}
    (hl : Save.onList (Atlas.grid (height D) n) l) :
    (draft D).time (((n,d),g,z),y,l) ≤
      26000*(n+height D+1)^2*(z.1.length+z.2.2.length+l.length+1) := by
  have := initFlow_time g z.1 y hl
  have := Trie.P.mask_time n z.1
  have := Registry.P.build_time n z.2.2
  have := Priority.P.refresh_time y.2.2 .empty hl
  have hh := Wiring.P.first_time d ((n,height D),y.2.2,z.2.1.1) z.2.2
  unfold draft; scalar_time; simp only [nat_time]; dsimp only at hh; ring_nf at *; omega
end P
end
end WM.Epoch
