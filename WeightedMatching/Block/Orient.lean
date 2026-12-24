import WeightedMatching.Block.State
namespace WM.Route.Block
open Cut Refine Finset Machine Machine.Code
noncomputable section
abbrev Duo := Packet × Packet
abbrev Bags := Tally.Bag × Tally.Bag
abbrev Choice := Duo × List ℕ

def orient (p : Shard.Both) (r : Bags) : Duo :=
  if decide (r.2.1 ≤ r.1.1) then ((p.1,r.1),(p.2,r.2)) else ((p.2,r.2),(p.1,r.1))
def pack (n : ℕ) (o : Duo) : Choice := (o,Tally.keys n o.2.2)
def divide (n : ℕ) (x : Packet) (p : Shard.Both) (w : List ℕ) :=
  pack n (orient p (Tally.partition n x.2 w))

namespace P
def orient : Code ℝ (fun r : Shard.Both × Bags => Block.orient r.1 r.2) :=
  let a := arg.fst.fst.pair arg.snd.fst
  let b := arg.fst.snd.pair arg.snd.snd
  branch (arg.snd.snd.fst.binary arg.snd.fst.fst .leI) (a.pair b) (b.pair a)
def pack : Code ℝ (fun x : ℕ × Duo => Block.pack x.1 x.2) :=
  arg.snd.pair ((arg.fst.pair arg.snd.snd.snd).seq Tally.P.keys)
def divide : Code ℝ (fun u : ℕ × Packet × Shard.Both × List ℕ =>
    Block.divide u.1 u.2.1 u.2.2.1 u.2.2.2) :=
  (arg.fst.pair ((arg.snd.snd.fst.pair ((arg.fst.pair (arg.snd.fst.snd.pair
    arg.snd.snd.snd)).seq Tally.P.partition)).seq orient)).seq pack

theorem divide_time (n : ℕ) (x : Packet) (p : Shard.Both) (w : List ℕ)
    (h : Tally.Valid n (Block.divide n x p w).1.2.2) :
    divide.time (n,x,p,w) ≤ 920*(n+1)*(w.length+(Block.divide n x p w).1.2.2.1)+200 := by
  have := Tally.P.partition_time n x.2 w
  have := Tally.P.keys_time h
  have ho : orient.time (p,Tally.partition n x.2 w) ≤ 60 := by
    unfold orient; scalar_time; split <;> omega
  unfold divide pack Block.divide Block.pack at *
  dsimp only at *; scalar_time; rw [mul_add]; omega
end P

variable {a : Setup} {z : World} {V S : Verts} {m m' : Mass} {x y b : Packet}
  {o : Duo} {w : List ℕ} {p : Shard.Both} {t c v : ℕ}
structure Both (a : Setup) (z : World) (V : Verts) (m : Mass) (x : Packet) (c v t : ℕ)
    (o : Duo) : Prop where
  size : Shard.active o.1.1+Shard.active o.2.1 = Shard.active x.1+2*a.θ*c
  pot : 2*(Shard.integral o.1.1+Shard.integral o.2.1)+Repair.ratio a.p*c ≤ 2*Shard.integral x.1
  time : t+a.value o.1+a.value o.2+a.overhead*v ≤ a.value x
  rows : ∃ S ⊆ V, Ready a z (V \ S) m o.1 ∧ Ready a z S m o.2 ∧
    (induced z.J (V \ S)).card+(induced z.J S).card+c=(induced z.J V).card

theorem Both.flip (h : Both a z V m x c v t (y,b)) : Both a z V m x c v t (b,y) := by
  obtain ⟨S,hs,hy,hb,he⟩ := h.rows
  refine ⟨by have := h.size; dsimp only at *; omega,
    by have := h.pot; dsimp only at *; omega,by have := h.time; dsimp only at *; omega,
    V \ S,sdiff_subset,?_⟩
  rw [sdiff_sdiff_eq_self hs]
  exact ⟨hb,hy,by omega⟩

theorem direct (h : Ready a z V m x)
    (hf : Scan.Found V (induced z.J V) m (Repair.ratio a.p) w)
    (ha : Shard.Ready a.p a.d a.θ z.J (V \ w.toFinset)
      (Shard.charged m a.θ (border (induced z.J V) w.toFinset)) p.1)
    (hb : Shard.Ready a.p a.d a.θ z.J w.toFinset
      (Shard.charged m a.θ (border (induced z.J V) w.toFinset)) p.2)
    (hd : 2*(Shard.integral p.1+Shard.integral p.2)+volume m w.toFinset ≤ 2*Shard.integral x.1)
    (ht : ∀ z', t+Shard.amount a.p a.g a.d a.θ z' p.1+Shard.amount a.p a.g a.d a.θ z' p.2+
        z'*volume m w.toFinset ≤ Shard.amount a.p a.g a.d a.θ z' x.1) :
    let r := Tally.partition a.n x.2 w
    Both a z V (Shard.charged m a.θ (border (induced z.J V) w.toFinset)) x
      (cut (induced z.J V) w.toFinset) (volume m w.toFinset) t ((p.1,r.1),(p.2,r.2)) := by
  obtain ⟨h1,h2⟩ := h.amount.partition hf.nodup hf.sub
  obtain ⟨hl,hr⟩ := h.guard.split hf.sub
  refine ⟨?_,by exact le_trans (Nat.add_le_add_left hf.sparse _) hd, ht _,
    w.toFinset,hf.sub,⟨ha,h1,hl⟩,⟨hb,h2,hr⟩,?_⟩
  · obtain ⟨hu,hv⟩ := Shard.side_mass (induced_closed z.J V) w.toFinset
    simp only [Shard.active,ha.ok.size,hb.ok.size,h.shard.ok.size,
      Shard.volume_charged,hu,hv]
    have := volume_sub m hf.sub; ring_nf; omega
  · have he := Shard.edge_split (induced_closed z.J V) w.toFinset
    rw [Shard.induced_twice z.J hf.sub,Shard.induced_twice z.J (show V \ w.toFinset ⊆ V from sdiff_subset)] at he
    omega

end
end WM.Route.Block
