import WeightedMatching.Trie.Programs
import Mathlib.Data.Real.Basic

/-! Finite maps keyed by individually bounded natural indices. -/
namespace WM.Trie
open Machine
variable {A W : Type} {n i : ℕ}

def put (n : ℕ) (t : T A) (a : ℕ × A) := set first n t a.1 (some a.2)
def table (n : ℕ) (l : List (ℕ × A)) : T A := l.foldl (put n) .empty
def tabulate (n : ℕ) (l : List ℕ) (f : ℕ → A) := table n (l.map fun i => (i,f i))
def price [Zero W] (n : ℕ) (t : T W) (i : ℕ) := lookup n t i 0

def Fits (n : ℕ) (l : List ℕ) := ∀ i ∈ l, i < 2^n

theorem table_eq {l : List (ℕ × A)} (hf : ∀ a ∈ l, a.1 < 2^n)
    {a : A} (hi : (i,a) ∈ l) (hc : ∀ b ∈ l, i = b.1 → b.2 = a) :
    get n (table n l) i = some a := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l b ih =>
    rw [table,List.foldl_append,List.foldl_cons,List.foldl_nil,put,get_set _
      _ _ (hf b (by simp)) (hf _ hi)]
    split
    · next hh => rw [hc b (by simp) hh]
    · next hh =>
      refine ih (fun _ hu => hf _ (by simp [hu])) ?_ fun _ hu => hc _ (by simp [hu])
      simpa [Prod.ext_iff,hh] using hi

theorem tabulate_eq {l : List ℕ} (hf : Fits n l) (f : ℕ → A) (hi : i ∈ l) :
    get n (tabulate n l f) i = some (f i) := by
  refine table_eq ?_ (List.mem_map.mpr ⟨i,hi,rfl⟩) ?_
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact hf _ hj
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact fun h => congrArg f h.symm

theorem price_eq [Zero W] {l : List ℕ} (hf : Fits n l) (f : ℕ → W) (hi : i ∈ l) :
    price n (tabulate n l f) i = f i := by
  rw [price,lookup,tabulate_eq hf f hi]; rfl

namespace P
open Machine.Code
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def table : Code W (fun x : ℕ × List (ℕ × A) => Trie.table x.1 x.2) :=
  scan arg.snd (atom .empty)
    ((arg.fst.fst.pair (arg.snd.fst.pair
      (arg.snd.snd.fst.pair (arg.snd.snd.snd.unary .some)))).seq write)

def price : Code W (fun x : ℕ × T W × ℕ => Trie.price x.1 x.2.1 x.2.2) :=
  get.binary (atom .zero) .getD

theorem table_time (n : ℕ) (l : List (ℕ × A)) :
    table.time (W := W) (n,l) ≤ (231*n+110)*l.length + 6 := by
  unfold table
  apply le_trans (scan_le _ _ _ _ (231*n+104) ?_)
  · scalar_time; rw [show 6+(231*n+104) = 231*n+110 by omega]; omega
  · intro a _ t
    have := write_time (W := W) n a.1 t (some a.2)
    scalar_time; omega

theorem price_time (n : ℕ) (t : T W) (i : ℕ) : price.time (n,t,i) ≤ 151*n+46 := by
  have := get_time (W := W) n i t
  unfold price; scalar_time; omega

end P
end WM.Trie
