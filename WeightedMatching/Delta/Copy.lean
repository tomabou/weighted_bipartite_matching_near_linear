import WeightedMatching.Delta.Links
import WeightedMatching.Flow.Programs
namespace WM.Delta
open Finset Scale
open Layer (Arc SetE)
open Canopy (Stack)
open Atlas (Chart bridge)
open Node (Snapshot Revision)
open Machine Machine.Code
noncomputable section

abbrev Prices := Trie.T ℝ × Trie.T ℝ
def price (n : ℕ) (p : Prices) : Vec ℕ := Trie.price n p.1 + Trie.price n p.2
def residual (n : ℕ) (p : Prices) (e : Arc) :=
  Atlas.cost e-(price n p (Layer.L e)-price n p (Layer.R e))
def send (n h : ℕ) (x y : Stack) (l : List ℕ) (p : Prices) (d : Edits) :=
  join (links n h x y l) (rename (Atlas.copy (price n p)) d)
variable {C K : Chart} {x y : Stack} {w : Notify.Log} {F H : SetE} {d : Edits}

theorem correct (h : Revision C K x y w) (hf : Valid F H d) (p : Prices) :
    Valid (C.children F (price C.n p)) (K.children H (price K.n p))
      (send C.n C.h x y w.2.2 p d) := by
  rw [h.n]; exact (links_valid h).join (hf.rename (Chart.copy_inj _)) (Chart.copy_disjoint ..)
    (Chart.copy_disjoint ..)
theorem count (n h : ℕ) (x y : Stack) (l : List ℕ) (p : Prices) (d : Edits) :
    cost (send n h x y l p d) ≤ 2*l.length+cost d := by
  rw [send,cost_join,cost_rename,links,cost]
  have := length n h x l; have := length n h y l; simp only; omega

abbrev Context := ℕ × Prices
namespace P
def price : Code ℝ (fun a : Context × ℕ => Delta.price a.1.1 a.1.2 a.2) :=
  let u := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Trie.P.price
  let v := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq Trie.P.price
  u.binary v .plus
def residual : Code ℝ (fun a : Context × Arc => Delta.residual a.1.1 a.1.2 a.2) :=
  let u := (arg.fst.pair arg.snd.fst.snd.fst).seq price
  let v := (arg.fst.pair arg.snd.fst.snd.snd.fst).seq price
  arg.snd.fst.snd.snd.snd.binary (u.binary v .minus) .minus
def copy : Code ℝ (fun a : Context × Arc => Atlas.copy (Delta.price a.1.1 a.1.2) a.2) :=
  let key := ((nat 2).binary arg.snd.fst.fst .mulI).binary (atom .oneI) .plusI
  (key.pair (arg.snd.fst.snd.fst.pair (arg.snd.fst.snd.snd.fst.pair residual))).pair arg.snd.snd

def copies : Code ℝ (fun a : Context × List Arc => a.2.map (Atlas.copy (Delta.price a.1.1 a.1.2))) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq copy)
def rename : Code ℝ (fun a : Context × Edits => Delta.rename (Atlas.copy (Delta.price a.1.1 a.1.2)) a.2) :=
  ((arg.fst.pair arg.snd.fst).seq copies).pair ((arg.fst.pair arg.snd.snd).seq copies)
theorem price_time (n : ℕ) (p : Prices) (v : ℕ) : price.time ((n,p),v) ≤ 310*n+150 := by
  have := Trie.P.price_time n p.1 v; have := Trie.P.price_time n p.2 v
  unfold price; scalar_time; omega
theorem residual_time (n : ℕ) (p : Prices) (e : Arc) : residual.time ((n,p),e) ≤ 620*n+360 := by
  have := price_time n p e.1.2.1; have := price_time n p e.1.2.2.1
  unfold residual; scalar_time; omega
theorem copy_time (n : ℕ) (p : Prices) (e : Arc) : copy.time ((n,p),e) ≤ 620*n+440 := by
  have := residual_time n p e
  unfold copy; scalar_time; rw [nat_time]; omega
theorem copies_time (n : ℕ) (p : Prices) (l : List Arc) :
    copies.time ((n,p),l) ≤ 640*(n+1)*l.length+10 := by
  unfold copies; apply le_trans (map_le _ _ _ (620*n+460) ?_)
  · scalar_time; ring_nf; omega
  · intro e _; have := copy_time n p e; scalar_time; omega
theorem rename_time (n : ℕ) (p : Prices) (d : Edits) :
    rename.time ((n,p),d) ≤ 640*(n+1)*cost d+60 := by
  have := copies_time n p d.1; have := copies_time n p d.2
  unfold rename cost; scalar_time; ring_nf at *; omega
end P
end
end WM.Delta
