import WeightedMatching.Pricing.Align
namespace WM.Pricing.P
open Machine Machine.Code Trie
noncomputable section
abbrev Info := ℕ × Book
abbrev Locals := Info × Arcs
abbrev Final := ((ℕ × List ℕ) × Book) × ℕ × T ℝ
abbrev Align := (ℕ × List ℕ × Arcs) × Book

def page : Code ℝ Pricing.index :=
  arg.fst.map (arg.snd.pair ((((arg.fst.fst.unary .head?).binary (atom .zeroI) .getD)).pair arg.fst.snd))
def book : Code ℝ (fun x : ℕ × List Page => Pricing.book x.1 x.2) :=
  (arg.fst.pair (arg.snd.flatMap (arg.snd.seq page))).seq Trie.P.table

def fetch : Code ℝ (fun x : Info × ℕ => Pricing.fetch x.1.1 x.1.2 x.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq Trie.P.get).binary
    ((atom .zeroI).pair (atom .empty)) .getD
def tag : Code ℝ (fun x : Info × ℕ => Pricing.tag x.1.1 x.1.2 x.2) := fetch.fst
def quoteAt : Code ℝ (fun x : Info × ℕ => Pricing.quoteAt x.1.1 x.1.2 x.2) :=
  (arg.fst.fst.pair (fetch.snd.pair arg.snd)).seq Trie.P.price
def change : Code ℝ (fun x : Info × Arc => (number x.2,Pricing.tag x.1.1 x.1.2 (src x.2),
    Pricing.tag x.1.1 x.1.2 (dst x.2),red (Pricing.quoteAt x.1.1 x.1.2) x.2)) :=
  let a := arg.fst.pair arg.snd.snd.fst
  let b := arg.fst.pair arg.snd.snd.snd.fst
  arg.snd.fst.pair ((a.seq tag).pair ((b.seq tag).pair
    (arg.snd.snd.snd.snd.binary ((a.seq quoteAt).binary (b.seq quoteAt) .minus) .minus)))
def reprice : Code ℝ (fun x : Locals => Pricing.reprice x.1.1 x.1.2 x.2) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq change)

def line : Code ℝ (fun x : Final × ℕ =>
    (x.2,Pricing.quoteAt x.1.1.1.1 x.1.1.2 x.2 +
      price x.1.2.1 x.1.2.2 (Pricing.tag x.1.1.1.1 x.1.1.2 x.2))) :=
  let a := (arg.fst.fst.fst.fst.pair arg.fst.fst.snd).pair arg.snd
  arg.snd.pair ((a.seq quoteAt).binary
    ((arg.fst.snd.fst.pair (arg.fst.snd.snd.pair (a.seq tag))).seq Trie.P.price) .plus)
def liftPrice : Code ℝ (fun x : Final =>
    Pricing.liftPrice x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) :=
  (arg.fst.fst.fst.pair (arg.fst.fst.snd.map line)).seq Trie.P.table

def align : Code ℝ (fun x : Align =>
    Pricing.align x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let n := arg.fst.fst
  let l := (((n.pair arg.snd).pair arg.fst.snd.snd).seq reprice)
  (((n.pair arg.fst.snd.fst).pair arg.snd).pair
    ((n.seq bits).pair ((n.pair l).seq small))).seq liftPrice

theorem page_time (a : Page) : page.time a ≤ 75*a.1.length+9 := by
  unfold page; apply le_trans (map_le _ _ _ 32 (by intros; scalar_time; omega)); scalar_time; omega

theorem book_time (n : ℕ) (l : List Page) :
    book.time (n,l) ≤ 300*(n+1)*((l.flatMap Prod.fst).length+l.length+1) := by
  have he : (l.flatMap Pricing.index).length = (l.flatMap Prod.fst).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih,Pricing.index,List.length_map]
  have hh := Trie.P.table_time (W := ℝ) n (l.flatMap Pricing.index)
  rw [he] at hh
  rw [book,time_seq]; apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left hh _) _)
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (flatMap_pay _ _ _ 15 75 ?_) _) _) _) _)
  · scalar_time
    rw [show (l.flatMap (fun a => Pricing.index a)).length = _ from he]; ring_nf; omega
  · intro a _
    have := page_time a; scalar_time; rw [Pricing.index,List.length_map]; omega

theorem fetch_time (a : Info) (i : ℕ) : fetch.time (a,i) ≤ 151*a.1+68 := by
  have := Trie.P.get_time (W := ℝ) a.1 i a.2
  unfold fetch; scalar_time; omega
theorem quoteAt_time (a : Info) (i : ℕ) : quoteAt.time (a,i) ≤ 302*a.1+140 := by
  have := fetch_time a i
  have := Trie.P.price_time a.1 (Pricing.fetch a.1 a.2 i).2 i
  unfold quoteAt; scalar_time; omega
theorem change_time (a : Info) (e : Arc) : change.time (a,e) ≤ 950*(a.1+1) := by
  have := quoteAt_time a e.2.1
  have := quoteAt_time a e.2.2.1
  have := fetch_time a e.2.1
  have := fetch_time a e.2.2.1
  unfold change tag; scalar_time; omega
theorem reprice_time (a : Info) (l : Arcs) :
    reprice.time (a,l) ≤ 1050*(a.1+1)*l.length+9 := by
  unfold reprice
  apply le_trans (map_le _ _ _ (950*(a.1+1)+15) ?_)
  · scalar_time; ring_nf; omega
  · intro e _; have := change_time a e; scalar_time; omega
theorem line_time (a : Final) (v : ℕ) : line.time (a,v) ≤ 500*(a.1.1.1+a.2.1+1) := by
  have := quoteAt_time (a.1.1.1,a.1.2) v
  have := fetch_time (a.1.1.1,a.1.2) v
  have := Trie.P.price_time a.2.1 a.2.2 (Pricing.tag a.1.1.1 a.1.2 v)
  unfold line tag; scalar_time; omega

theorem liftPrice_time (a : Final) : liftPrice.time a ≤ 800*(a.1.1.1+a.2.1+1)*a.1.1.2.length+30 := by
  rw [liftPrice,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (map_le _ _ _ _ (fun v _ => line_time a v)) _) _)
    (Trie.P.table_time _ _)) _)
  rw [List.length_map]; scalar_time; ring_nf; omega

theorem align_time {n : ℕ} {b : Book} {l : Arcs} {X : Finset ℕ} (w : List ℕ)
    (h : Fits n X (Pricing.reprice n b l)) :
    align.time ((n,w,l),b) ≤ 6000*(n+1)*(w.length+l.length+1) + 100000*(n+1)^2*(X.card^2+1)^4 := by
  have hs := small_time h
  rw [show (Pricing.reprice n b l).length = l.length from List.length_map _] at hs
  have ht := reprice_time (n,b) l
  unfold align; rw [time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (liftPrice_time _) _) _)
  unfold bits; scalar_time; ring_nf at *; omega

end
end WM.Pricing.P
