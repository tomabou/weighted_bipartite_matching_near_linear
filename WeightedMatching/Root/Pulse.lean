import WeightedMatching.Root.Oracle
import WeightedMatching.Round.Programs

/-! The two scalar tests are made on the returned numbers. Neither
implicit vector of the query is materialized by this program. -/
namespace WM.Root
open Scale Finset
open Batch (Tick Motion)
open Cable (Wave Scene Output Legal decode)
open Atlas (net)
open Forest (colors message)
noncomputable section

def choose (K : ℝ) (y : Output) : ℝ × Wave :=
  if decide (delta K*y.1.2.2.1 ≤ y.1.2.1) then (0-eta K/y.1.2.2.1,y.2.2)
  else (eta K/y.1.1,y.2.1)

def sent (r b : ℕ) (s : Scene) (z : ℝ × Wave) : Batch.ArrayT Item ℕ :=
  fun e => message b s z.1 z.2 (loc r e)

variable {G : Graph} {n w L M K b h : ℕ} {S : State} {s : Scene}
  {q : Oracle.Q} {y : Output} {z : ℝ × Wave}

structure Transfers (G : Graph) (K b w h : ℕ) (s : Scene) (S : State) (q : Oracle.Q)
    (z : ℝ × Wave) : Prop where
  legal : Legal w 0 h z.2
  motion : ∃ x, Motion (net (image G.r S)) x (eta K)
      (Batch.times z.1 (Cable.read (decode b 0 s z.2))) ∧
    ∀ e ∈ S.live, x (paint G.r S e)=target (bipartite G) K S (view q) e

theorem choose_length (K : ℝ) (y : Output) : (choose K y).2.length≤Cable.length y := by
  unfold choose Cable.length; split <;> dsimp only <;> omega

theorem Response.choose (hr : Response G K S q y.1) (hd : Cable.Delivers b w 0 h s (image G.r S) q y)
    (hk : (1:ℝ)≤K) (hp : 0<q.gamma) :
    Transfers G K b w h s S q (choose K y) := by
  simp only [Root.choose,hr.value,hr.cost,hr.gain,decide_eq_true_eq,zero_sub]
  split
  · next hh =>
    refine ⟨hd.second,_,hd.cut.2.normalize_neg (eta_pos hk).le hr.answer.cut.pos,fun e _ => ?_⟩
    simp only [target,view,if_pos hh]; rfl
  · next hh =>
    refine ⟨hd.first,_,hd.price.2.normalize (eta_pos hk).le hp,fun e _ => ?_⟩
    simp only [target,view,if_neg hh]; rfl

theorem Transfers.pulse (ht : Transfers G K b w h s S q z)
    (hs : Simple G) (hv : S.live ⊆ (bipartite G).edges) (hb : 0<b) (M : ℕ) :
    Batch.Pulse (bipartite G) M K (colors b h) S (view q) (sent G.r b s z) := by
  obtain ⟨x,hm,he⟩ := ht.motion
  let D := Batch.times z.1 (Cable.read (decode b 0 s z.2))
  have heq (e : Item) : Tick.total (colors b h) (sent G.r b s z e)=D (paint G.r S e) :=
    Forest.message_total hb ht.legal s z.1 _
  refine ⟨fun _ _ _ _ => Forest.message_good ..,?_,?_⟩
  · have hc := hm.spent
    change (∑ a ∈ image G.r S, a.2*(D a).mass) ≤ _ at hc
    rw [image,sum_image (injective hs hv)] at hc
    simpa only [Batch.load,dot,heq,paint,arc] using hc
  · have hz : l1 S.live (fun e => (Tick.total (colors b h) (sent G.r b s z e)).net -
        target (bipartite G) K S (view q) e)=0 := by
      apply sum_eq_zero
      intro e hu
      have ha : (D (paint G.r S e)).net=x (paint G.r S e) :=
        hm.val _ (mem_image_of_mem _ hu)
      simp only [heq,ha,he _ hu,sub_self,abs_zero]
    rw [hz,tol]; positivity

namespace P
open Machine Machine.Code

def choose : Code ℝ (fun x : ℝ × Output => Root.choose x.1 x.2) :=
  let u := arg.snd.fst.snd.snd.fst
  let t := arg.fst.seq Direct.P.eta
  branch (((arg.fst.seq Direct.P.delta).binary u .times).binary arg.snd.fst.snd.fst .le)
    (((atom .zero).binary (t.binary u (.quotient (div_zero (G₀ := ℝ)))) .minus).pair arg.snd.snd.snd)
    ((t.binary arg.snd.fst.fst (.quotient (div_zero (G₀ := ℝ)))).pair arg.snd.snd.fst)

theorem choose_time (k : ℝ) (x : Output) : choose.time (k,x)≤630 := by
  unfold choose Direct.P.eta Direct.P.delta
  simp only [time_castFun,constant_time,powW_time,arg,fst,snd,binary,time_seq,time_pair,
    time_atom,WM.Machine.Op.steps,time_branch]
  split <;> omega
end P
end
end WM.Root
