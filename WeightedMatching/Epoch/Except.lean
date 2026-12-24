import WeightedMatching.Epoch.Mark
namespace WM.Epoch
open Stage Machine Machine.Code Finset
open Layer (Base SetE Arc L R)
open Canopy (height Ladder Device)
open Track (Scene)
open Wiring (Log)
noncomputable section

abbrev Write := Wiring.Write
abbrev Patch (σ : Type) := (Data × Store (Core σ)) × Write × Delta.Edits
def ticket (v : Data) (x : Local) (u : Write) (t : Delta.Edits) : Memo :=
  (x,[u],Delta.rename (Atlas.copy (Delta.price v.1.1 v.2)) t,[])
variable {A σ : Type}
def patch (P : Impl A σ) (a : Patch σ) :=
  relay P (a.1.2.1.2,a.1.2.2) (ticket a.1.1 a.1.2.1.1 a.2.1 a.2.2)
def drop (P : Impl A σ) (a : Action σ Arc) :=
  patch P ((a.1.1.1,a.1.2),Wiring.clear a.1.1.1.1.2 a.2,Delta.remove a.2)
def insertCopy (P : Impl A σ) (a : Action σ Arc) :=
  patch P ((a.1.1.1,a.1.2),Wiring.copy a.1.1.1.1.2 a.2,Delta.insertOne a.2)

namespace P
def ticket : Code ℝ (fun a : (Data × Local) × Write × Delta.Edits =>
    Epoch.ticket a.1.1 a.1.2 a.2.1 a.2.2) :=
  let v := arg.fst.fst
  let t := ((v.fst.fst.pair v.snd).pair arg.snd.snd).seq Delta.P.rename
  arg.fst.snd.pair ((arg.snd.fst.binary (atom .nil) .cons).pair (t.pair (atom .nil)))
def patch (P : Impl A σ) : Code ℝ (Epoch.patch P) :=
  let x := arg.fst.snd
  let v := ((arg.fst.fst.pair x.fst.fst).pair arg.snd).seq ticket
  ((x.fst.snd.pair x.snd).pair v).seq (relay P)
def drop (P : Impl A σ) : Code ℝ (Epoch.drop P) :=
  let v := arg.fst.fst.fst
  let q := (v.fst.snd.pair arg.snd).seq Wiring.P.clear
  let t := (arg.snd.binary (atom .nil) .cons).pair (atom .nil)
  ((v.pair arg.fst.snd).pair (q.pair t)).seq (patch P)
def insertCopy (P : Impl A σ) : Code ℝ (Epoch.insertCopy P) :=
  let v := arg.fst.fst.fst
  let q := (v.fst.snd.pair arg.snd).seq Wiring.P.copy
  let t := (atom .nil).pair (arg.snd.binary (atom .nil) .cons)
  ((v.pair arg.fst.snd).pair (q.pair t)).seq (patch P)
theorem ticket_time (v : Data) (x : Local) (u : Write) (t : Delta.Edits) (ht : Delta.cost t=1) :
    ticket.time ((v,x),u,t) ≤ 800*(v.1.1+1) := by
  have hh := Delta.P.rename_time v.1.1 v.2 t; rw [ht] at hh
  unfold ticket; scalar_time; omega
theorem patch_time (P : Impl A σ) (v : Data) (x : Core σ) (l : Log) (u : Write)
    (t : Delta.Edits) (ht : Delta.cost t=1) :
    let e := Delta.rename (Atlas.copy (Delta.price v.1.1 v.2)) t
    (patch P).time ((v,x,l),u,t) ≤
      P.replay.code.time ((x.2,u::l),e,[])+1100*(v.1.1+1) := by
  have := ticket_time v x.1 u t ht
  have hh := relay_time P (x.2,l) (Epoch.ticket v x.1 u t)
  unfold patch; scalar_time
  simp only [Epoch.input,Epoch.ticket,List.length_cons,List.length_nil,
    List.cons_append,List.nil_append] at hh ⊢
  omega
theorem drop_time (P : Impl A σ) (v : Data) (m : Trie.Mask) (x : Core σ) (l : Log) (e : Arc) :
    (drop P).time (((v,m),x,l),e) ≤
      (patch P).time ((v,x,l),Wiring.clear v.1.2 e,Delta.remove e)+200 := by
  have := Wiring.P.clear_time v.1.2 e
  unfold drop; scalar_time; unfold Delta.remove; omega
theorem insertCopy_time (P : Impl A σ) (v : Data) (m : Trie.Mask) (x : Core σ) (l : Log) (e : Arc) :
    (insertCopy P).time (((v,m),x,l),e) ≤
      (patch P).time ((v,x,l),Wiring.copy v.1.2 e,Delta.insertOne e)+230 := by
  have := Wiring.P.copy_time v.1.2 e
  unfold insertCopy; scalar_time; unfold Delta.insertOne; omega
end P
end
end WM.Epoch
