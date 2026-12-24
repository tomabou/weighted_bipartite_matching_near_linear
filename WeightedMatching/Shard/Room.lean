import WeightedMatching.Shard.Adjust
namespace WM.Route.Shard
open Cut Repair Panel Finset

structure Rules (p : Rule) (g d θ : ℕ) : Prop extends Repair.Rules p g d where
  factor : 1 ≤ θ
  small : 4*logOf p*θ ≤ Repair.ratio p

structure Ready (p : Rule) (d θ : ℕ) (J : Edges) (V : Verts) (m : Mass) (x : Panel.Part) : Prop where
  ok : Panel.Valid p d V (induced J V) m x
  ne : V.Nonempty
  fit : 2*volume m V < 2^logOf p
  cover : Covers J V θ m

def factor (p : Rule) (g d θ : ℕ) :=
  4*Panel.price p g d+2*addCost p g d θ+7000*(bitsOf p+1)
def integral (x : Panel.Part) := reserveCost (size x.1)
def amount (p : Rule) (g d θ z : ℕ) (x : Panel.Part) :=
  balance p g d x + (factor p g d θ + z)*2*integral x

variable {p : Rule} {V S : Verts} {E J : Edges} {m : Mass} {g d θ z v k b : ℕ}
  {x y a c : Panel.Part} {w : List ℕ}

theorem limit_split (u v c θ k b : ℕ) (h : 4*k*θ ≤ b) (hk : 1 ≤ k)
    (hs : b*c ≤ v) (hv : v ≤ u) (hf : 2*(u+v) < 2^k) :
    2*(u+θ*c) < 2^k ∧ 2*(v+θ*c) < 2^k ∧
      2*(reserveCost (u+θ*c)+reserveCost (v+θ*c)) + v ≤ 2*reserveCost (u+v) := by
  have hc := (Nat.mul_le_mul_right c h).trans hs
  rw [mul_assoc,mul_assoc] at hc
  have := Nat.le_mul_of_pos_left (θ*c) hk
  have hu := reserve_grow u (θ*c) k (by omega)
  have hh := reserve_grow v (θ*c) k (by omega)
  have := reserve_split u v hv
  omega

theorem derived (hp : Rules p g d θ)
    (h : Ready p d θ J V m x) (hf : Scan.Found V (induced J V) m (ratio p) w)
    (ha : Panel.Valid p d (V \ w.toFinset) (induced (induced J V) (V \ w.toFinset))
      (charged m θ (border (induced J V) w.toFinset)) a)
    (hc : Panel.Valid p d w.toFinset (induced (induced J V) w.toFinset)
      (charged m θ (border (induced J V) w.toFinset)) c) :
    let m' := charged m θ (border (induced J V) w.toFinset)
    Ready p d θ J (V \ w.toFinset) m' a ∧ Ready p d θ J w.toFinset m' c ∧
    2*(integral a+integral c)+volume m w.toFinset ≤ 2*integral x := by
  rw [induced_twice J (show V \ w.toFinset ⊆ V from sdiff_subset)] at ha
  rw [induced_twice J hf.sub] at hc
  have hh := volume_sub m hf.sub
  have hlight := hf.light
  have hs := hf.nonempty
  have hk : 1 ≤ logOf p := (le_trans (by decide : 1 ≤ 2) hp.game.log)
  have hx := limit_split (volume m (V \ w.toFinset)) (volume m w.toFinset) (cut (induced J V) w.toFinset) θ _ _ hp.small hk hf.sparse
    (by omega) (by rw [hh]; exact h.fit)
  obtain ⟨hu,hv⟩ := side_mass (induced_closed J V) w.toFinset
  obtain ⟨h1,h2⟩ := h.cover.split hf.sub
  refine ⟨⟨ha,?_,?_,h1⟩,⟨hc,?_,?_,h2⟩,?_⟩
  · by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0,show volume m ∅ = 0 by simp [volume]] at hh; omega
  · rw [volume_charged,hu]; exact hx.1
  · by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hs; simp [volume] at hs
  · rw [volume_charged,hv]; exact hx.2.1
  · unfold integral; rw [ha.size,hc.size,h.ok.size,volume_charged,volume_charged,hu,hv,← hh]
    exact hx.2.2

theorem sunk {t : ℕ} (h : t+balance p g d a+balance p g d c ≤
      balance p g d x+factor p g d θ*v)
    (hi : 2*(integral a+integral c)+v ≤ 2*integral x) :
    t+amount p g d θ z a+amount p g d θ z c + z*v ≤ amount p g d θ z x := by
  have := Nat.mul_le_mul_left (factor p g d θ+z) hi
  unfold amount; ring_nf at *; omega

end WM.Route.Shard
