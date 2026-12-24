import WeightedMatching.Block.Orient
namespace WM.Route.Block
open Cut Refine Finset Machine Machine.Code
noncomputable section

abbrev Split := Duo × List ℕ × List ℕ
def report (n : ℕ) (d : Directory) (u : Choice) : Split :=
  (u.1,u.2,collect n d u.2)
def split (n : ℕ) (d : Directory) (x : Packet) (p : Shard.Both) (w : List ℕ) :=
  report n d (divide n x p w)

structure Branch (a : Setup) (z : World) (V : Verts) (x : Packet) (t c : ℕ)
    (u : Split) : Prop where
  size : Shard.active u.1.1.1+Shard.active u.1.2.1 = Shard.active x.1+2*a.θ*c
  pot : 2*(Shard.integral u.1.1.1+Shard.integral u.1.2.1)+Repair.ratio a.p*c ≤ 2*Shard.integral x.1
  time : t+a.value u.1.1+a.value u.1.2+a.pending+1800*(a.n+1)+250*(a.n+1)*u.2.1.length ≤ a.value x
  left : Record a z (V \ u.2.1.toFinset) u.1.1 False
  right : Record a z u.2.1.toFinset u.1.2 False
  cut : (induced z.J (V \ u.2.1.toFinset)).card+(induced z.J u.2.1.toFinset).card+c=(induced z.J V).card
  sub : u.2.1.toFinset ⊆ V
  nodup : u.2.2.Nodup
  atoms : u.2.2.toFinset = pre z.X z.r u.2.1.toFinset
  ne : u.2.2.toFinset.Nonempty
  light : 2*u.2.2.toFinset.card ≤ volume z.A V

namespace P
abbrev Input := (ℕ × Directory) × Packet × Shard.Both × List ℕ
def report : Code ℝ (fun a : (ℕ × Directory) × Choice => Block.report a.1.1 a.1.2 a.2) :=
  arg.snd.fst.pair (arg.snd.snd.pair
    ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd)).seq Refine.P.collect))
def split : Code ℝ (fun a : Input => Block.split a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) :=
  (arg.fst.pair ((arg.fst.fst.pair arg.snd).seq divide)).seq report
theorem split_time (n : ℕ) (d : Directory) (x : Packet) (p : Shard.Both) (w : List ℕ) :
    split.time ((n,d),x,p,w) ≤ divide.time (n,x,p,w) +
      Refine.P.collect.time (n,d,(Block.divide n x p w).2)+60 := by
  unfold split report; scalar_time; omega
end P
variable {a : Setup} {z : World} {V S : Verts} {m : Mass} {x y b : Packet}
  {o : Duo} {w : List ℕ} {p : Shard.Both} {t c v : ℕ} {d : Directory}

theorem oriented (hz : Sized a z) (hv : V ⊆ z.V) (h : Ready a z V m x)
    (hsub : w.toFinset ⊆ V) {m' : Mass}
    (hr : Tally.Rep a.n (Tally.partition a.n x.2 w).2 w.toFinset z.A)
    (hb : let r := Tally.partition a.n x.2 w
      Both a z V m' x c (volume m w.toFinset) t ((p.1,r.1),(p.2,r.2))) :
    let y := (divide a.n x p w).1
    Both a z V m' x c (volume m w.toFinset) t y ∧ y.2.2.1 ≤ y.1.2.1 ∧
      y.2.2.1 ≤ volume m w.toFinset := by
  have hh := hr.size.trans_le (sum_le_sum (fun v hv' => h.lower hz hv _ (hsub hv')))
  simp only [divide,pack,orient,decide_eq_true_eq]
  split
  · next he => exact ⟨hb,he,hh⟩
  · next he => exact ⟨Both.flip hb,(le_of_not_ge he),(le_of_not_ge he).trans hh⟩

theorem expenses (n u v l k t s cost cash pay : ℕ) (hp : 0 < v)
    (hu : u ≤ v) (hl : l ≤ v) (hk : k ≤ v)
    (ht : t ≤ 920*(n+1)*(u+k)+200) (hs : s ≤ 1000*(n+1)*(l+k+1))
    (hc : cost+(pay+9000*(n+1))*v ≤ cash) :
    cost+(t+s+60)+pay+1800*(n+1)+250*(n+1)*l ≤ cash := by
  have := Nat.le_mul_of_pos_right pay hp
  have := Nat.le_mul_of_pos_right (n+1) hp
  have := Nat.mul_le_mul_left (n+1) hu
  have := Nat.mul_le_mul_left (n+1) hl
  have := Nat.mul_le_mul_left (n+1) hk
  ring_nf at *; omega

theorem branch (hi : Index a.n z.X z.r d) (hv : V ⊆ z.V)
    (ho : o = (divide a.n x p w).1) (hb : Both a z V m x c v t o)
    (hl : o.2.2.1 ≤ o.1.2.1) (hk : o.2.2.1 ≤ v)
    (hw : w.length ≤ v) (hp : 0 < v) :
    Branch a z V x (t+P.split.time ((a.n,d),x,p,w)) c (split a.n d x p w) := by
  obtain ⟨S,hS,h1,h2,he⟩ := hb.rows
  have hpos : ∀ i ∈ S, 0 < z.A i := fun _ hv' => count_pos (hv (hS hv'))
  let l := Tally.keys a.n o.2.2
  obtain ⟨hn,hf⟩ := h2.amount.keys hpos
  have hs : l.toFinset ⊆ z.V := hf ▸ (hS.trans hv)
  have hs' : l.length ≤ v := by
    rw [← List.toFinset_card_of_nodup hn,hf]
    exact le_trans (show S.card ≤ volume z.A S from by rw [← volume_unit]; exact sum_le_sum hpos)
      (h2.amount.size.symm.trans_le hk)
  obtain ⟨hnd,hat⟩ := hi.collect hn hs
  have hx : (collect a.n d l).length = o.2.2.1 := by
    rw [← List.toFinset_card_of_nodup hnd,hat,← pre_sum,hf,h2.amount.size]; rfl
  have hu := Refine.P.collect_time hi hs
  rw [hx] at hu
  have hdiv : divide a.n x p w = (o,l) := by unfold l; rw [ho]; rfl
  have hd := P.divide_time a.n x p w (by rw [← ho]; exact h2.amount.toValid)
  rw [← ho] at hd
  have ht := P.split_time a.n d x p w
  rw [hdiv] at ht
  have hpay := hb.time
  rw [split,hdiv]
  refine ⟨hb.size,hb.pot,?_,?_,?_,?_,?_,hnd,hat,?_,?_⟩
  · have e := expenses a.n _ v _ _ _ _ (t+a.value o.1+a.value o.2) _ _ hp hw hs' hk hd hu
      (by rw [← Setup.overhead]; exact hpay : t+a.value o.1+a.value o.2+
        (a.pending+9000*(a.n+1))*v ≤ a.value x)
    simp only [report] at ht ⊢; omega
  · simp only [report]; rw [show l.toFinset=S from hf]
    exact ⟨m,h1,False.elim⟩
  · simp only [report]; rw [show l.toFinset=S from hf]
    exact ⟨m,h2,False.elim⟩
  · simp only [report]; rw [show l.toFinset=S from hf]; exact he
  · exact hf ▸ hS
  · exact card_pos.mp (by
      change 0 < (collect a.n d l).toFinset.card
      rw [List.toFinset_card_of_nodup hnd,hx,h2.amount.size]
      exact volume_pos hpos Subset.rfl h2.shard.ne)
  · change 2*(collect a.n d l).toFinset.card ≤ _
    rw [List.toFinset_card_of_nodup hnd,hx]
    rw [h1.amount.size,h2.amount.size] at hl
    rw [h2.amount.size]
    have := volume_sub z.A hS; omega

end
end WM.Route.Block
