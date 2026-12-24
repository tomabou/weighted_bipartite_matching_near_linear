import WeightedMatching.Cut.Scan

namespace WM.Route.Cut.Scan.P
open Machine Machine.Code Trie
noncomputable section

def mass : Code ℝ (fun x : Data × ℕ => Scan.mass x.1 x.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq Route.P.read).binary (atom .oneI) .getD

def rank : Code ℝ (fun x : (Data × Bool) × ℕ => Scan.rank x.1.1 x.1.2 x.2) :=
  ((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair arg.snd)).seq Route.P.ht).extend
    (branch arg.fst.fst.snd
      ((arg.fst.fst.fst.fst.fst.snd.fst.binary (atom .oneI) .plusI).binary arg.snd .minusI)
      arg.snd)

def check : Code ℝ (fun x : Probe × ℕ => Scan.check x.1 x.2) :=
  (((arg.fst.fst.fst.fst.fst.pair arg.fst.fst.snd).pair arg.snd).seq rank).binary arg.fst.snd .leI

def vertices : Code ℝ Scan.vertices := arg.fst.fst.fst.snd.fst.filter check

def crossing : Code ℝ (fun x : Probe × Edge => Scan.crossing x.1 x.2) :=
  (((arg.fst.pair arg.snd.snd.fst).seq check).pair
    ((arg.fst.pair arg.snd.snd.snd).seq check)).seq
    ((arg.fst.binary (arg.snd.unary .negB) .andB).binary
      ((arg.fst.unary .negB).binary arg.snd .andB) .orB)

def count : Code ℝ Scan.count := (arg.fst.fst.fst.snd.snd.filter crossing).len

def size : Code ℝ (fun x : Data × List ℕ => Scan.size x.1 x.2) :=
  (arg.snd.map ((arg.fst.fst.pair arg.snd).seq mass)).seq sumI

def weight : Code ℝ Scan.weight := (arg.fst.fst.fst.fst.pair vertices).seq size

def good : Code ℝ Scan.good := (arg.fst.fst.snd.fst.binary count .mulI).binary weight .leI

def first : Code ℝ Scan.first :=
  ((arg.fst.snd.snd.seq range).pick good).binary (atom .zeroI) .getD

def run : Code ℝ Scan.run := first.extend vertices

def direction : Code ℝ Scan.direction :=
  ((((arg.pair (atom (.flag true))).pair arg.snd.snd).seq weight)).extend
    ((arg.snd.binary arg.snd .plusI).binary
      ((arg.fst.fst.fst.pair arg.fst.fst.snd.fst).seq size) .leI)

def both : Code ℝ Scan.both := direction.extend run

theorem mass_time (p : Data) (i : ℕ) : mass.time (p,i) ≤ 151*bits p.1+80 := by
  have := Route.P.read_time p.1 p.2.2 i
  unfold mass; scalar_time; omega

theorem rank_time (p : Data) (o : Bool) (i : ℕ) :
    rank.time ((p,o),i) ≤ 302*bits p.1+240 := by
  have := Route.P.ht_time p.1 p.2.1 i
  unfold rank; scalar_time; split <;> omega

theorem check_time (q : Probe) (i : ℕ) :
    check.time (q,i) ≤ 302*bits q.1.1.1.1.1+275 := by
  have := rank_time q.1.1.1.1 q.1.2 i
  unfold check; scalar_time; omega

theorem vertices_time (q : Probe) :
    vertices.time q ≤ (302*bits q.1.1.1.1.1+324)*q.1.1.1.2.1.length+17 := by
  apply le_trans (filter_le _ _ _ _ (fun i _ => check_time q i))
  scalar_time; simp only [Nat.add_mul]; omega

theorem crossing_time (q : Probe) (e : Edge) :
    crossing.time (q,e) ≤ 604*bits q.1.1.1.1.1+605 := by
  have := check_time q e.2.1
  have := check_time q e.2.2
  unfold crossing; scalar_time; omega

theorem count_time (q : Probe) :
    count.time q ≤ (604*bits q.1.1.1.1.1+669)*q.1.1.1.2.2.length+20 := by
  apply le_trans (len_le _ _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (filter_le _ _ _ _ (fun e _ => crossing_time q e)) _) _)
  have := List.length_filter_le (fun e => Scan.crossing q e) q.1.1.1.2.2
  scalar_time; simp only [Nat.add_mul]; omega

theorem size_time (p : Data) (a : List ℕ) :
    size.time (p,a) ≤ (151*bits p.1+177)*a.length+17 := by
  rw [size,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (map_le _ _ _ (151*bits p.1+96) ?_) (sumI_time _)) _)
  · scalar_time; rw [List.length_map]; simp only [Nat.add_mul]; omega
  · intro i _
    have := mass_time p i
    scalar_time; omega

theorem weight_time (q : Probe) :
    weight.time q ≤ (453*bits q.1.1.1.1.1+501)*q.1.1.1.2.1.length+48 := by
  have := vertices_time q
  have := size_time q.1.1.1.1 (Scan.vertices q)
  have hl : (Scan.vertices q).length ≤ q.1.1.1.2.1.length := List.length_filter_le _ _
  have := Nat.mul_le_mul_left (151*bits q.1.1.1.1.1+177) hl
  unfold weight; scalar_time; ring_nf at *; omega

end
end WM.Route.Cut.Scan.P
