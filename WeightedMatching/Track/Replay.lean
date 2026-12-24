import WeightedMatching.Track.Agree
namespace WM.Track
open Route.Refine Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Partition (Config)
noncomputable section

def push (u : Config) (y : Result) (b : Notice) : Result :=
  let w := split u y.1 b
  (w.1,combine w.2 y.2)
def replay (u : Config) (y : Result) (l : List Notice) := l.foldl (push u) y

namespace P
def combineResult : Code ℝ (fun a : Log × Result => (a.2.1,Track.combine a.2.2 a.1)) :=
  arg.snd.fst.pair ((arg.snd.snd.pair arg.fst).seq combine)
def push : Code ℝ (fun a : Config × Result × Notice => Track.push a.1 a.2.1 a.2.2) :=
  (arg.snd.fst.snd.pair ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq split)).seq combineResult
def replay : Code ℝ (fun a : Config × Result × List Notice => Track.replay a.1 a.2.1 a.2.2) := push.traverse

theorem push_time (B : Base) (u : Config) (y : Result) (b : Notice) :
    push.time (u,y,b) ≤ split.time (u,y.1,b)+40*size B (Track.split u y.1 b).2+200 := by
  have := combine_time B (Track.split u y.1 b).2 y.2
  unfold push combineResult; scalar_time; omega
end P

variable {B : Base} {k n N : ℕ} {a d : Scene} {p q : Place} {y : Result} {r : Owners}
  {l : List Notice} {u : Config}

theorem replay_spec (hb : Ruler.Limits B n k N) (hu : Context B n a u)
    (ht : Trace B.X n q.r l r) (h : Valid B k n a q y.1) (hf : Frame B n d p a q y.2) :
    let w := replay u y l
    ∃ c, Valid B k n a ⟨r,c⟩ w.1 ∧ Frame B n d p a ⟨r,c⟩ w.2 ∧
      P.replay.time (u,y,l)+250*size B w.2+score B n ⟨r,c⟩ ≤ 250*size B y.2+score B n q+12 ∧
      small w.2+credit B k n a ⟨r,c⟩ ≤ small y.2+credit B k n a q := by
  generalize he : q.r=s at ht
  induction ht generalizing q y with
  | nil hw =>
    subst_vars
    refine ⟨q.c,h.agree hw,h.same hw hf,?_,?_⟩
    · simp only [replay,List.foldl_nil,P.replay,traverse_nil,score,funds,
        reserve_same (Partition.weight B) hw]; omega
    · simp only [replay,List.foldl_nil,credit,Save.risk,reserve_same _ hw,le_refl]
  | @cons s t r b l hc _ ih =>
    subst s
    obtain ⟨c,hs⟩ := h.split hb hu hc
    let z := push u y b
    have hv : Valid B k n a ⟨t,c⟩ z.1 := hs.valid
    have hm : Frame B n d p a ⟨t,c⟩ z.2 := hf.trans hs.frame
    obtain ⟨c',hv',hm',hy,hj⟩ := ih hv hm rfl
    refine ⟨c',hv',hm',?_,?_⟩
    · rw [P.replay,traverse_cons,replay,List.foldl_cons]
      have := hs.localCost
      have := P.push_time B u y b
      rw [show z.2=combine (split u y.1 b).2 y.2 from rfl,size_combine] at hy
      simp only [P.replay,replay,z] at hy this ⊢; omega
    · have := hs.childCost
      rw [show z.2=combine (split u y.1 b).2 y.2 from rfl,small_combine] at hj
      simp only [replay,List.foldl_cons,z,mul_zero] at hj this ⊢; omega

end
end WM.Track
