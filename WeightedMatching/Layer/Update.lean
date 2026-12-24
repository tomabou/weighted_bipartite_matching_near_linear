import WeightedMatching.Layer.Replay

namespace WM.Layer
open Route.Refine Route.Cut Finset Machine Machine.Code
noncomputable section
abbrev Removal := Task × Arc × List Notice

def update (g d : ℕ) (u : Removal) : Step :=
  replay g d (u.1.1,removeOne g d (u.1,u.2.1),u.2.2)

namespace P
def update (g d : ℕ) : Code ℝ (Layer.update g d) :=
  (arg.fst.fst.pair (((arg.fst.pair arg.snd.fst).seq (removeOne g d)).pair arg.snd.snd)).seq
    (replay g d)
theorem update_time (g d : ℕ) (u : Removal) :
    (update g d).time u ≤ (removeOne g d).time (u.1,u.2.1)+
      (replay g d).time (u.1.1,Layer.removeOne g d (u.1,u.2.1),u.2.2)+35 := by
  unfold update; scalar_time; omega
end P

structure Stats where
  s : Owners
  d : ℕ
  f : ℕ
  w : ℕ

def cap (G : Model) (N : ℕ) := (G.cost+300)*(rate G*N)+100*N
def balance (G : Model) (N : ℕ) (r : Owners) (x : State) (u : Stats) :=
  G.funds x+(cap G N-stamp G (u.s ∘ r) u.w)
def Stable (G : Model) (N : ℕ) (H : SetE) (r : Owners) (x : State) (u : Stats) :=
  Account G N H r u.s u.d u.f u.w x
def ChangeOf (G : Model) (N : ℕ) (H : SetE) (r q : Owners) (e : Arc) (u : Stats) (y : Step)
    (v : Stats) :=
  Stable G N (H.erase e) q y.1 v ∧ Trace G.X G.a.n (u.s ∘ r) y.2 (v.s ∘ q) ∧
  v.d=u.d+lost G.copies r e ∧ v.f=u.f+lost G.copies (u.s ∘ r) e

variable {G : Model} {H : SetE} {r q s v : Owners} {I : Index} {l : List Notice}
  {N d f w : ℕ} {x : State} {u : Stats} {e : Arc}

theorem Stable.cap (a : Stable G N H r x u) (h : Budget G N) :
    stamp G (u.s ∘ r) u.w ≤ Layer.cap G N :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Account.work a h))
    (Nat.mul_le_mul_left _ ((names_size _ _).trans ((Nat.le_add_right _ _).trans h.cover)))

theorem update_spec (h : Budget G N) (he : e ∈ H)
    (ht : Current G.toBase G.a.n (H.erase e) I) (ha : Stable G N H r x u)
    (hi : small G N (H.erase e) q (u.d+lost G.copies r e)) (hl : Trace G.X G.a.n r l q) :
    let input := ((G.env I,x),e,l)
    let y := update G.a.g G.a.d input
    ∃ v, ChangeOf G N H r q e u y v ∧
      (P.update G.a.g G.a.d).time input+balance G N q y.1 v ≤ balance G N r x u := by
  let a := removeOne G.a.g G.a.d ((G.env I,x),e)
  obtain ⟨⟨s,hs,ho⟩,hk⟩ := remove_step ha h he I
  obtain ⟨t,k,hk',ho',hp⟩ := replay_spec (a:=a) h ht hs ho hi hl
  let v : Stats := ⟨t,u.d+lost G.copies r e,u.f+lost G.copies (u.s ∘ r) e,k⟩
  let input : Removal := ((G.env I,x),e,l)
  have hv : Stable G N (H.erase e) q (update G.a.g G.a.d input).1 v := hk'
  refine ⟨v,⟨hv,ho',rfl,rfl⟩,?_⟩
  have hm := ho.size
  have ht' := P.update_time G.a.g G.a.d input
  unfold balance
  have hc := hv.cap h
  have hd := ha.cap h
  simp only [input,v,stamp,update,a] at hc hd hp ht' ⊢
  ring_nf at hc hd hk hp ⊢; omega

end
end WM.Layer
