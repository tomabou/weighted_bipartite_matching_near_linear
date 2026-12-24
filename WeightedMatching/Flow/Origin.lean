import WeightedMatching.Flow.Move
namespace WM.Flow
open Scale Finset Node
open Atlas (Chart chart root)
open Canopy (Stack Ladder height)
open Save (Gains)
noncomputable section

def clear (n : ℕ) (g : Gains) (vs : List ℕ) := vs.foldl (fun a v => Gain.put n a v 0) g
def extend (n : ℕ) (g : Gains) (vs : List ℕ) := clear (Atlas.next n) (Gain.pad (3*n) g) vs
def origin (n h : ℕ) (g : Gains) (vs : List ℕ) :=
  Save.addGain (Atlas.next n) (extend n g vs) (root h n) (Save.sum n g vs)

variable {v n h D k : ℕ} {vs : List ℕ} {X : Route.Verts} {B : Layer.Base} {g : Gains}
theorem cleared (hf : Trie.Fits n vs) (hv : v<2^n) (g : Gains) :
    Gain.price n (clear n g vs) v=if v ∈ vs then 0 else Gain.price n g v := by
  induction vs generalizing g with
  | nil => simp [clear]
  | cons u vs ih =>
    change Gain.price n (clear n (Gain.put n g u 0) vs) v=_
    rw [ih (fun _ hm => hf _ (List.mem_cons_of_mem _ hm)),Gain.price_put (hf _ List.mem_cons_self) hv]
    by_cases he : v=u
    · simp [he]
    · simp [he]
theorem extended (hf : Trie.Fits n vs) (hv : v<2^Atlas.next n) (g : Gains) :
    Gain.price (Atlas.next n) (extend n g vs) v=
      if v ∈ range (2^n) \ vs.toFinset then Gain.price n g v else 0 := by
  have hm : Trie.Fits (Atlas.next n) vs := fun _ he => (hf _ he).trans_le (Atlas.next_ge _)
  rw [extend,cleared hm hv]
  have hh : Atlas.next n=n+3*n := by unfold Atlas.next; omega
  rw [hh] at hv ⊢
  rw [Gain.price_pad hv]
  by_cases he : v ∈ vs <;> simp [he]
theorem gain_extend (hf : Trie.Fits n vs) (g : Gains) (q : Vec ℕ) :
    gain (Atlas.next n) (extend n g vs) q=extra n vs.toFinset g q := by
  have hs : range (2^n) \ vs.toFinset ⊆ range (2^Atlas.next n) :=
    fun _ he => mem_range.mpr ((mem_range.mp (mem_sdiff.mp he).1).trans_le (Atlas.next_ge _))
  rw [gain,dot,extra]
  refine Eq.trans (sum_subset hs ?_).symm (sum_congr rfl (fun v hv => ?_))
  · intro v hv hn; rw [extended hf (mem_range.mp hv),if_neg hn,mul_zero]
  · rw [extended hf (mem_range.mp (hs hv)),if_pos hv]

theorem gain_origin (hf : Trie.Fits n vs) (hn : vs.Nodup)
    (hr : root h n < 2^Atlas.next n) (g : Gains) :
    gain (Atlas.next n) (origin n h g vs)=base n vs.toFinset g (root h n) := by
  funext q
  rw [origin,plus_one hr,gain_extend hf,Save.sum_eq _ _ hn]; rfl

theorem carries_seed (hf : Route.Tally.Fit n B.X) (he : vs.toFinset=B.X) (hn : vs.Nodup)
    (hr : root (height D) n<2^Atlas.next n) (k : ℕ) (g : Gains) :
    Carries (chart B D n k (Track.Scene.initial B g) (Canopy.seed vs))
      (origin n (height D) g vs) := by
  rw [Carries,initial]
  have hs : Trie.Fits n vs := fun _ hm => hf _ (he ▸ List.mem_toFinset.mpr hm)
  simpa only [he] using gain_origin hs hn hr g

end
end WM.Flow
