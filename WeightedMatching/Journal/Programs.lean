import WeightedMatching.Journal.Share
namespace WM.Route.Journal.P
open Machine Machine.Code Trie
noncomputable section
abbrev Job := ℕ × Log × Edge
abbrev Ins := ℕ × Log × Shipment
abbrev Add := ℕ × Log × Repair.Walks

def empty {A : Type} : Code ℝ (fun _ : A => Journal.empty) :=
  ((atom .zeroI).pair (atom .empty)).pair (atom .empty)
def prep : Code ℝ (fun y : Job => Journal.prep y.1 y.2.1 y.2.2) :=
  arg.snd.fst.fst.pair ((arg.fst.pair (arg.snd.fst.snd.pair
    (arg.snd.snd.fst.pair ((atom .nil).unary .some)))).seq Trie.P.write)

def attach : Code ℝ (fun y : Ins => Journal.attach y.1 y.2.1.2
    (stamp (assign y.2.1 y.2.2)) (steps y.2.2)) :=
  let tag := arg.fst.snd.fst.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.fst.snd.snd.snd.fst)
  backward arg.snd.snd.snd.snd arg.snd.fst.snd
    (((arg.fst.fst.pair (arg.snd.fst.pair arg.snd.snd.fst.fst)).pair tag).seq Trie.P.add)

def push : Code ℝ (fun y : Ins => Journal.push y.1 y.2.1 y.2.2) :=
  ((arg.snd.fst.fst.fst.binary (atom .oneI) .plusI).pair arg.snd.fst.fst.snd).pair attach

def store : Code ℝ (fun y : Add => Journal.store y.1 y.2.1 y.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq push)

def row : Code ℝ (fun y : Job => Journal.row y.1 y.2.1 y.2.2) :=
  (arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd.fst)).seq Trie.P.bucket
def active : Code ℝ (fun y : Job => Journal.active y.1 y.2.1 y.2.2) :=
  row.filter ((((arg.fst.fst.pair (arg.fst.snd.fst.fst.snd.pair arg.snd.fst)).seq Trie.P.get).unary
    .present).unary .negB)
def read : Code ℝ (fun y : Job => Journal.read y.1 y.2.1 y.2.2) :=
  (arg.fst.pair active).seq (Trie.P.unique arg.fst)
def pay : Code ℝ Journal.pay :=
  (arg.map arg.snd.snd.fst).append (arg.map arg.snd.snd.snd)
def cancel : Code ℝ (fun y : (ℕ × Log) × List Tag => Journal.cancel y.1.1 y.1.2 y.2) :=
  (arg.fst.snd.fst.fst.pair
    (scan arg.snd arg.fst.snd.fst.snd
      ((arg.fst.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
        ((atom (.flag true)).unary .some)))).seq Trie.P.write))).pair arg.fst.snd.snd
def withdraw : Code ℝ (fun y : Job => Journal.withdraw y.1 y.2.1 y.2.2) :=
  read.extend
    ((((arg.fst.fst.pair arg.fst.snd.fst).pair arg.snd).seq cancel).pair (arg.snd.seq pay))

theorem prep_time (n : ℕ) (j : Log) (e : Edge) :
    prep.time (n,j,e) ≤ 231*n+105 := by
  have := Trie.P.write_time (W := ℝ) n e.1 j.2 (some [])
  unfold prep; scalar_time; omega

theorem attach_time (n : ℕ) (j : Log) (s : Shipment) :
    attach.time (n,j,s) ≤ (382*n+250)*(steps s).length+27 := by
  apply le_trans (backward_le _ _ _ _ (382*n+225) ?_)
  · scalar_time; unfold steps; ring_nf; omega
  · intro d _ b
    have := Trie.P.add_time n b d.1.1 (stamp (assign j s))
    scalar_time; simp only [stamp,assign,startOf,endOf] at this; omega

theorem push_time (n : ℕ) (j : Log) (s : Shipment) :
    push.time (n,j,s) ≤ (382*n+250)*(steps s).length+55 := by
  have := attach_time n j s
  unfold push; scalar_time; omega

theorem store_time (n : ℕ) (j : Log) (y : Repair.Walks) :
    store.time (n,j,y) ≤ (382*n+250)*mass y+80*y.length+20 := by
  let fee := fun s => (382*n+250)*(steps s).length+74
  have he : (y.map fee).sum = (382*n+250)*mass y+74*y.length := by
    induction y with
    | nil => simp [mass]
    | cons s y ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,mass,mass,List.map_cons,List.sum_cons]
      unfold fee; ring
  apply le_trans (scan_pay _ _ _ _ fee (fun _ => 0) (fun _ => True) trivial ?_)
  · rw [he]; scalar_time; omega
  · intro s _ t _
    have := push_time n t s
    exact ⟨by unfold fee; scalar_time; omega,trivial⟩

end
end WM.Route.Journal.P
