import WeightedMatching.Forest.Dispatch
/-! A single colour. The additional layer at height h stores the
direct inputs at the deepest level. No path reads its outgoing links. -/
namespace WM.Forest
open Batch Cable
noncomputable section

abbrev Tree (h : ℕ) := Wire.Bank ℝ (h+1)
abbrev Raws := Wire.Values ℝ
abbrev Table := ArrayT ℕ ℕ
abbrev Raw := Wire.Raw ℝ
def config (b : ℕ) (s : Scene) (c : ℕ) := Wire.select b (fan s 0) c
def tag (t : Tick) : Wire.Tag ℝ := (t.net,t.mass)
def base : Scene := fun _ => Wiring.blank
def digit (b c d : ℕ) := (c/b^d)%b
def shift (b : ℕ) (s : Scene) (a : ℝ) (p : Tap) :=
  Wire.pulse b (fan s 0) p.1 (impulse p.2.1 (a*p.2.2))
def clears (D : Table) (i : ℕ) : Table := fun j => if j=i then 0 else D j

structure Sync (n b h c : ℕ) (s : Scene) (R : Raws) (D : Table) (t : Tree h) : Prop where
  valid : Wire.Rep n t R
  links : ∀ k<h, ∀ j<2^n, Wire.ports n t k j=config b s c k j
  counts : ∀ j<2^n, Wire.atNode n t j=tag (D j c)

variable {n b h c i : ℕ} {s : Scene} {R : Raws} {D : Table} {t : Tree h}

def rewire (n b c : ℕ) (t : Tree h) (r : Raw) (p : Wiring.Write) : Tree h :=
  Wire.go n p.1 (h+1) t p.2.1 (.inr (some (port p.2.2 (digit b c p.1)))) r

def receive (n b c : ℕ) (t : Tree h) (r : Raw) (a : ℝ) (p : Tap) : Tree h :=
  if decide (b^p.1 ≤ c) then t
  else Wire.go n p.1 (h+1) t p.2.1 (.inl (a*p.2.2)) r

def clear (n : ℕ) (t : Tree h) (i : ℕ) (r : Raw) : Tree h :=
  Wire.edit n t i (.inr none) r

theorem Sync.empty (n b h c : ℕ) :
    Sync n b h c base (fun _ => none) 0 (Wire.blank ℝ (h+1)) := by
  refine ⟨Wire.initial _ _,fun k _ j _ => ?_,fun j _ => Wire.zero_counter ..⟩
  rw [Wire.route_blank]
  simp [config,Wire.select,fan,base,Wiring.blank,port,Machine.slot,idle]

theorem config_eq (b c k j : ℕ) (s : Scene) : config b s c k j=port (s k j) (digit b c k) := by
  simp [config,Wire.select,fan,digit]

theorem Sync.rewire (ht : Sync n b h c s R D t) {p : Wiring.Write}
    (hd : p.1<h) (hi : p.2.1<2^n) (hr : Fits n b p.2.2) :
    Sync n b h c (Wiring.change p s) R D (rewire n b c t (R p.2.1) p) := by
  have hh := hd.trans (Nat.lt_succ_self _)
  refine ⟨ht.valid.preserve hi hh ?_,?_,fun j hj => (ht.valid.rewire hi hh hj _ _).trans
    (ht.counts j hj)⟩
  · intro u x he
    change Ok n (u,x)
    exact (show port p.2.2 (digit b c p.1)=(u,x) from Option.some.inj (Sum.inr.inj he)) ▸
      hr.port_ok _
  · intro k hk j hj
    rw [Forest.rewire,Wire.ports_go t hi hh _ _ _ hj,config_eq]
    split
    · next he =>
      rw [he.1,he.2,Wiring.at_same]
      rfl
    · next he =>
      rw [Wiring.at_other _ (not_and_or.mp he),ht.links _ hk _ hj,config_eq]

theorem Sync.receive (ht : Sync n b h c s R D t) {p : Tap}
    (hd : p.1≤h) (hi : p.2.1<2^n) (a : ℝ) :
    Sync n b h c s R (D+shift b s a p) (receive n b c t (R p.2.1) a p) := by
  simp only [Forest.receive,decide_eq_true_eq]
  by_cases hc : b^p.1≤c
  · rw [if_pos hc]
    refine ⟨ht.valid,ht.links,fun j hj => ?_⟩
    simp only [Pi.add_apply,shift,Wire.pulse,if_neg (not_lt.mpr hc),Tick.zero_eq,add_zero,
      ht.counts _ hj]
  rw [if_neg hc]
  have hh := Nat.lt_succ_of_le hd
  refine ⟨ht.valid.preserve hi hh (by intro u x he; cases he),?_,?_⟩
  · intro k hk j hj
    rw [Wire.ports_go _ hi hh _ _ _ hj,ht.links _ hk _ hj]
    split <;> rfl
  · intro j hj
    rw [ht.valid.receive hi hh hj,ht.valid.routes hj (hd.trans (Nat.le_succ _))
      (fun k hk => ht.links _ (hk.trans_le hd)),ht.counts j hj]
    simp only [Pi.add_apply,shift,Wire.pulse,if_pos (lt_of_not_ge hc),Wire.travel,impulse]
    change (if (Wire.route (config b s c) p.1 j).1=p.2.1 then _ else _) =
      tag (_ + Tick.mul (Wire.route (config b s c) p.1 j).2
        (if p.2.1=(Wire.route (config b s c) p.1 j).1 then _ else _))
    split
    · next he => rw [if_pos he.symm,Tick.scale_single]; rfl
    · next he => rw [if_neg (Ne.symm he),Tick.scale_zero,add_zero]

theorem Sync.clear (ht : Sync n b h c s R D t) (hi : i<2^n) (r : Raw) :
    Sync n b h c s (Wire.patch R i r) (clears D i) (clear n t i r) := by
  refine ⟨ht.valid.edit hi (by intro u x he; cases he) _,?_,?_⟩
  · intro k hk j hj
    rw [Forest.clear,Wire.ports_edit t hi _ _ _ hj,ht.links _ hk _ hj]
    split <;> rfl
  · intro j hj
    rw [Forest.clear,Wire.clear t hi hj,clears]
    split
    · rfl
    · exact ht.counts _ hj

end
end WM.Forest
