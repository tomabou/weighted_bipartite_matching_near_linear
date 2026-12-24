import WeightedMatching.Patch.Step
namespace WM.Route.Patch
open Cut Block Refine Finset Trie Machine Machine.Code
noncomputable section
def only (i : ℕ) : Owners := fun _ => i
def seed (d : ℕ) (p : Repair.Rule) (i k u : ℕ) : Packet :=
  (Panel.grow (Panel.spawn (Panel.init d p) i) i u,Tally.change (Repair.bitsOf p) Tally.zero i k)
def wrap (n : ℕ) (x : Packet) : Board := (1,.empty,put n .empty (0,x))
def start (d : ℕ) (p : Repair.Rule) (i k u : ℕ) := wrap (Repair.bitsOf p) (seed d p i k u)
def startup (a : Setup) := tariff a + 3000*(a.n+a.d+1)
namespace P
abbrev Init := Repair.Rule × ℕ × ℕ × ℕ
def seed (d : ℕ) : Code ℝ (fun x : Init => Patch.seed d x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let j := arg.snd.fst
  ((((arg.fst.seq (Panel.P.init d)).pair j).seq Panel.P.spawn).pair
    (j.pair arg.snd.snd.snd)).seq Panel.P.grow |>.pair
      (((arg.fst.seq Repair.P.bitsOf).pair (Tally.P.zero.pair (j.pair arg.snd.snd.fst))).seq Tally.P.change)
def wrap : Code ℝ (fun x : ℕ × Packet => Patch.wrap x.1 x.2) :=
  (atom .oneI).pair ((atom .empty).pair
    ((arg.fst.pair ((atom .empty).pair ((atom .zeroI).pair arg.snd))).seq Trie.P.store))
def start (d : ℕ) : Code ℝ (fun x : Init => Patch.start d x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.seq Repair.P.bitsOf).pair (seed d)).seq wrap
theorem time (a : Setup) (i k u : ℕ) :
    (start a.d).time (a.p,i,k,u) ≤ Panel.P.spawn.time (Panel.init a.d a.p,i)+
      Panel.P.grow.time (Panel.spawn (Panel.init a.d a.p) i,i,u)+1000*(a.n+a.d+1) := by
  have := Panel.P.init_time a.p a.d
  have := Tally.P.change_time a.n Tally.zero i k
  have := Trie.P.store_time a.n .empty 0 (Patch.seed a.d a.p i k u)
  unfold start wrap seed Repair.P.bitsOf Tally.P.zero; scalar_time
  unfold Patch.seed Setup.n at *; omega
end P
variable {a : Setup} {z : World} {i u : ℕ} {x : Packet}
theorem zero_fit (n : ℕ) : 0 < 2^n := pow_pos (by decide) _
theorem get_wrap (a : Setup) (x : Packet) : a.get (wrap a.n x) 0 = x := by
  simp [Setup.get,wrap,lookup,put]
theorem total_wrap (a : Setup) (x : Packet) (f : Packet → ℕ) :
    a.total (wrap a.n x) f=f x := by
  change (∑ i ∈ range 1, f (a.get (wrap a.n x) i))=_
  simp [get_wrap]
theorem trivial_expansion (i : ℕ) (E : Edges) (m : Mass) (c : ℕ) :
    Expands {i} E m c := by
  intro S hs
  by_cases hi : i ∈ S
  · have he : S={i} := Subset.antisymm hs (singleton_subset_iff.mpr hi)
    subst S; simp [volume]
  · have he : S=∅ := eq_empty_of_forall_notMem (by
      intro v hv; exact hi (mem_singleton.mp (hs hv) ▸ hv))
    subst S; simp [volume]

theorem only_names (X : Verts) (hn : X.Nonempty) (i : ℕ) : names X (only i)={i} := by
  obtain ⟨v,hv⟩ := hn
  ext j; simp [only]; grind

theorem record (h : Sized a z) (he : z.V={i}) (hj : z.J=∅)
    (hu : z.pad i ≤ 1+u) (hf : 2*(1+u)<2^a.b) :
    let x := seed a.d a.p i (z.A i) u
    Record a z {i} x True ∧ Shard.active x.1=1+u ∧
    (P.start a.d).time (a.p,i,z.A i,u)+a.value x ≤ startup a*(1+u) := by
  have hi := h.support i (he.symm ▸ mem_singleton_self _)
  obtain ⟨h₀,b₀⟩ := Panel.valid_init a.ok.toRules (fun _ => 0)
  obtain ⟨h₁,b₁⟩ := h₀.spawn a.ok.toRules hi (by simp)
  obtain ⟨h₂,b₂⟩ := h₁.grow a.ok.toRules (mem_insert_self _ _) u
  let m := Panel.increase (Panel.addOne (fun _ => 0) i) i u
  have hs : volume m {i} = 1+u := by simp [volume,m,Panel.increase,Panel.addOne]
  have hsize : Shard.active (seed a.d a.p i (z.A i) u).1 = 1+u := h₂.size.trans hs
  have hg : Protected a z {i} m := by
    intro v hv; rw [mem_singleton.mp hv]
    simpa [m,Panel.increase,Panel.addOne,Shard.full,Shard.external,hj,degree,induced] using hu
  refine ⟨⟨m,⟨⟨?_,singleton_nonempty _,by rw [hs]; exact hf,fun v hv =>
    (Nat.le_add_left _ _).trans (hg v hv)⟩,?_,hg⟩,fun _ => trivial_expansion _ _ _ _⟩,hsize,?_⟩
  · rw [hj,show induced ∅ {i}=∅ by simp [induced]]; exact h₂
  · exact reset_mass (X := ∅) (Tally.rep_zero (by simp [Tally.Fit])) hi _ (by simp)
  · have hg' : Panel.P.grow.time (Panel.spawn (Panel.init a.d a.p) i,i,u) ≤
        3000*(a.n+1)*(a.d+1)+56*u := Panel.P.grow_time h₁ i u
    have := Panel.P.spawn_time h₀ i
    have := P.time a i (z.A i) u
    have hi' : Shard.integral (seed a.d a.p i (z.A i) u).1 ≤ a.b*(1+u) :=
      by change Panel.reserveCost (Shard.active (seed a.d a.p i (z.A i) u).1) ≤ _; rw [hsize]; exact Panel.reserve_bound _ _ (by omega)
    have hh := Nat.mul_le_mul_left ((Shard.factor a.p a.g a.d a.θ+a.overhead)*2) hi'
    unfold Setup.value Shard.amount startup tariff due Panel.changeFee Panel.edit
    simp only [seed,Setup.n,Panel.edit] at *
    ring_nf at *; omega

theorem start_spec (h : Sized a z) (he : z.V={i}) (hj : z.J=∅)
    (hu : z.pad i ≤ 1+u) (hf : 2*(1+u)<2^a.b) :
    let t := start a.d a.p i (z.A i) u
    Block.Valid a z (only 0) t [] ∧ a.volume t=1+u ∧ a.potential t ≤ 2*a.b*(1+u) ∧
    (P.start a.d).time (a.p,i,z.A i,u)+a.bank t ≤ startup a*(1+u) := by
  let x := seed a.d a.p i (z.A i) u
  obtain ⟨ho,hs,ht⟩ := record h he hj hu hf
  change Block.Valid a z (only 0) (wrap a.n x) [] ∧ _
  refine ⟨⟨?_,?_,by simp,?_⟩,?_,?_,?_⟩
  · intro v _; simp [wrap,Refine.read,lookup,only]
  · rw [only_names _ (by rw [he]; simp)]; simp [wrap]
  · intro j hj
    have hh : j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    rw [get_wrap,show z.partOf (only 0) 0={i} by simp [World.partOf,fiber,only,he]]
    simpa [x] using ho
  · exact (total_wrap a x (fun x => Shard.active x.1)).trans hs
  · apply (total_wrap a x (fun x => 2*Shard.integral x.1)).trans_le
    change 2*Panel.reserveCost (Shard.active (seed a.d a.p i (z.A i) u).1) ≤ _
    rw [hs,mul_assoc]; exact Nat.mul_le_mul_left _ (Panel.reserve_bound _ _ (by omega))
  · change _ + a.total (wrap a.n x) a.value ≤ _
    rw [total_wrap]; exact ht

end
end WM.Route.Patch
