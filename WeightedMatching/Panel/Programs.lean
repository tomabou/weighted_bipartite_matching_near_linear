import WeightedMatching.Panel.Update
import WeightedMatching.ScanResult

namespace WM.Trie.P
open Machine Machine.Code
noncomputable section
variable {A : Type}

def store : Code ℝ (fun a : ℕ × T A × ℕ × A => Trie.put a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.unary .some)))).seq write
theorem store_time (n : ℕ) (t : T A) (i : ℕ) (a : A) :
    store.time (n,t,i,a) ≤ 231*n+105 := by
  have := write_time (W := ℝ) n i t (some a)
  unfold store; scalar_time; omega
end
end WM.Trie.P

namespace WM.Route.Panel.P
open Machine Machine.Code Cut Repair Trie
noncomputable section

def start : Code ℝ Panel.start :=
  (Repair.P.bitsOf.pair (((nat 2).binary arg.snd.fst.snd.fst .mulI).pair
    (arg.snd.fst.snd.snd.pair (atom (.flag false))))).pair ((atom .empty).pair (atom .empty))
def create : Code ℝ (fun a : Settings × ℕ => Panel.create a.1 a.2) :=
  arg.fst.fst.pair ((((arg.fst.fst.fst).pair (arg.fst.snd.fst.pair
    (arg.snd.pair (atom .nil)))).seq Trie.P.store).pair arg.fst.snd.snd)
def remove : Code ℝ (fun a : Settings × Edge => Panel.remove a.1 a.2) :=
  arg.fst.fst.pair (arg.fst.snd.fst.pair ((arg.fst.fst.fst.pair
    (arg.fst.snd.snd.pair (arg.snd.fst.pair (atom .none)))).seq Trie.P.write))
def inject : Code ℝ (fun a : Settings × Edge => Panel.inject a.1 a.2) :=
  let n := arg.fst.fst.fst
  let left := ((n.pair (arg.fst.snd.fst.pair arg.snd.snd.fst)).pair
    (arg.snd.pair (atom (.flag true)))).seq Trie.P.add
  let right := ((n.pair (left.pair arg.snd.snd.snd)).pair
    (arg.snd.pair (atom (.flag false)))).seq Trie.P.add
  arg.fst.fst.pair (right.pair ((n.pair (arg.fst.snd.snd.pair (arg.snd.fst.pair arg.snd))).seq Trie.P.store))

def initScene : Code ℝ Panel.initScene :=
  (arg.pair (start.pair ((atom .empty).pair (atom .empty)))).pair Tally.P.zero
def init (d : ℕ) : Code ℝ (Panel.init d) := initScene.pair (Tally.P.zero.seq (Repair.P.newStack d))
def graph : Code ℝ Repair.graph := arg.fst.snd.fst
def setGraph : Code ℝ (fun a : Scene × Settings => Panel.setGraph a.1 a.2) :=
  (arg.fst.fst.fst.pair (arg.snd.pair arg.fst.fst.snd.snd)).pair arg.fst.snd
abbrev Write := Scene × ℕ × ℕ × ℕ × List ℕ
def write : Code ℝ (fun a : Write => Panel.write a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  let n := arg.fst.seq Repair.P.width
  let slots := (n.pair (arg.fst.fst.snd.snd.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.snd))).seq
    Trie.P.store
  let weights := (n.pair (arg.fst.fst.snd.snd.snd.pair (arg.snd.fst.pair arg.snd.snd.snd.fst))).seq
    Trie.P.store
  let bag := (n.pair (arg.fst.snd.pair (arg.snd.fst.pair arg.snd.snd.fst))).seq Tally.P.bump
  (arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair (slots.pair weights))).pair bag

def fresh : Code ℝ (fun a : Scene × ℕ => Panel.fresh a.1 a.2) :=
  let s := (arg.fst.pair (arg.snd.pair ((atom .oneI).pair ((atom .oneI).pair
    ((atom .zeroI).binary (atom .nil) .cons))))).seq write
  (s.pair (((arg.fst.seq graph).pair arg.snd).seq create)).seq setGraph
def boost : Code ℝ (fun a : Scene × ℕ × ℕ => Panel.boost a.1 a.2.1 a.2.2) :=
  let n := arg.fst.seq Repair.P.width
  let b := ((n.pair (arg.fst.snd.pair arg.snd.fst)).seq Tally.P.val).binary arg.snd.snd .plusI
  let l := ((arg.snd.snd.pair (atom .zeroI)).seq replicate).append
    (((arg.fst.seq graph).pair (arg.fst.fst.snd.snd.fst.pair arg.snd.fst)).seq Route.P.slots)
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair (b.pair l)))).seq write
def spawn : Code ℝ (fun a : Part × ℕ => Panel.spawn a.1 a.2) :=
  ((arg.fst.fst.pair arg.snd).seq fresh).pair (((arg.fst.fst.seq Repair.P.width).pair
    (arg.fst.snd.pair (arg.snd.pair (atom .oneI)))).seq Repair.P.raise)
def grow : Code ℝ (fun a : Part × ℕ × ℕ => Panel.grow a.1 a.2.1 a.2.2) :=
  ((arg.fst.fst.pair arg.snd).seq boost).pair (((arg.fst.fst.seq Repair.P.width).pair
    (arg.fst.snd.pair arg.snd)).seq Repair.P.raise)
def delete : Code ℝ (fun a : Part × Edge => Panel.delete a.1 a.2) :=
  ((arg.fst.fst.pair (((arg.fst.fst.seq graph).pair arg.snd).seq remove)).seq setGraph).pair
    (((arg.fst.fst.seq Repair.P.width).pair (arg.fst.snd.pair arg.snd)).seq Repair.P.removeEdge)
def connect : Code ℝ (fun a : Part × Edge => Panel.connect a.1 a.2) :=
  ((arg.fst.fst.pair (((arg.fst.fst.seq graph).pair arg.snd).seq inject)).seq setGraph).pair
    (((arg.fst.fst.seq Repair.P.width).pair (arg.fst.snd.pair arg.snd)).seq Repair.P.insertEdge)
def link : Code ℝ (fun a : Part × Edge => Panel.link a.1 a.2) :=
  let l := (arg.fst.pair (arg.snd.snd.fst.pair (atom .oneI))).seq grow
  let r := (l.pair (arg.snd.snd.snd.pair (atom .oneI))).seq grow
  (r.pair arg.snd).seq connect

theorem create_time (x : Settings) (v : ℕ) : create.time (x,v) ≤ 231*bits x+180 := by
  have := Trie.P.store_time (bits x) x.2.1 v []
  unfold create; scalar_time; unfold bits at *; omega
theorem remove_time (x : Settings) (e : Edge) : remove.time (x,e) ≤ 231*bits x+145 := by
  have := Trie.P.write_time (W := ℝ) (bits x) e.1 x.2.2 none
  unfold remove; scalar_time; unfold bits at *; omega
theorem inject_time (x : Settings) (e : Edge) : inject.time (x,e) ≤ 1000*(bits x+1) := by
  have := Trie.P.store_time (bits x) x.2.2 e.1 e
  have := Trie.P.add_time (bits x) x.2.1 e.2.1 (e,true)
  have := Trie.P.add_time (bits x) (add (bits x) x.2.1 e.2.1 (e,true)) e.2.2 (e,false)
  unfold inject; scalar_time; unfold bits at *; omega
theorem write_time (s : Scene) (v i b : ℕ) (u : List ℕ) :
    write.time (s,v,i,b,u) ≤ 1000*(width s+1) := by
  have := Trie.P.store_time (width s) (reserve s) v u
  have := Trie.P.store_time (width s) (Repair.weight s) v b
  have := Tally.P.bump_time (width s) s.2 v i
  unfold write Repair.P.width Repair.P.law Repair.P.bitsOf; scalar_time
  unfold width law bitsOf Repair.weight reserve at *; omega

end
end WM.Route.Panel.P
