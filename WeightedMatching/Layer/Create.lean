import WeightedMatching.Layer.Move
namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route.Patch (need Transition Extension NewPoint)
noncomputable section
variable {G : Model} {H : SetE} {r q s : Owners} {b : Notice} {j v : ℕ}
  {l k : List Route.Edge}

def bonus (G : Model) (H : SetE) (r s : Owners) (b : Notice) :=
  G.a.θ*volume G.weight (moved b) +
    2*(1+G.a.θ)*mass (active (touch H (moved b)) (s ∘ r)) G.copies
def born (G : Model) (H : SetE) (r s : Owners) (b : Notice) : NewPoint :=
  (b.1,b.2.1,b.2.2.length,bonus G H r s b)

theorem active_touch (H : SetE) (r : Owners) (S : Route.Verts) :
    active (touch H S) r=touch (active H r) S := by
  ext e; simp; tauto

variable (h : Change G.X G.a.n r b q)
include h

theorem degree_born (hs : H ⊆ G.E) (p : Arc → ℕ) :
    degree H p q b.2.1 ≤ 2*mass (touch H (moved b)) p := by
  have hn (v : ℕ) (hv : v ∈ G.X) : q v=b.2.1 ↔ v ∈ moved b := by
    rw [← h.fresh,mem_fiber]; simp [hv]
  rw [mass,touch,sum_filter,mul_sum]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hu,hv⟩ := G.ends _ (hs he)
  rw [hits]
  simp only [hn _ hu,hn _ hv]
  by_cases hl : L e ∈ moved b <;> by_cases hr : R e ∈ moved b <;> simp [hl,hr] <;> omega

theorem extension (hs : H ⊆ G.E) (s : Owners) :
    Extension G.a (G.world r H) (region G r s (s b.1)) (G.world q H)
      (region G q (up s b) (s b.1)) (some (born G H r s b)) := by
  refine .more (mem_fiber.mpr ⟨h.old,rfl⟩) (fun hx => h.new (mem_fiber.mp hx).1) h.fit
    (region_new h s) ?_ ?_ ?_ ?_
  · change count G.X q b.1+b.2.2.length=count G.X r b.1
    simpa only [moved,List.toFinset_card_of_nodup h.distinct] using h.split_count
  · change count G.X q b.2.1=b.2.2.length
    rw [count,h.fresh,moved,List.toFinset_card_of_nodup h.distinct]
  · intro i hi hne
    have hn : i ≠ b.2.1 := fun he => h.new (he ▸ (mem_fiber.mp hi).1)
    exact congrArg card (h.other hne hn)
  · change need _ _ ((G.world q H).partOf (up s b) (s b.1)) b.2.1 ≤ 1+bonus G H r s b
    have he : up s b b.2.1=s b.1 := by simp [up]
    rw [← he,Model.need hs,active_up h hs,Model.pad,h.fresh,bonus,active_touch]
    have hh := Nat.mul_le_mul_left (1+G.a.θ) (degree_born h ((active_sub H (s ∘ r)).trans hs) G.copies)
    ring_nf at *; omega

theorem move (hs : H ⊆ G.E) (hf : Route.Tally.Fit G.a.n (names G.X r))
    (hl : ListOf G r s (s b.1) (touch H (moved b)) l)
    (hk : ListOf G q (up s b) (s b.1) (touch H (moved b)) k) :
    Transition G.a (G.world r H) s (G.world q H) (up s b) (s b.1)
      (some (born G H r s b),l,k) :=
  (delta h hs s).transfer hl hk (extension h hs s) (smaller h hs s) (name s h.old)
    (fun _ ht => labels h s hf ht) (fun _ hj => region_other h hj)

def payMove (G : Model) (H : SetE) (r s q : Owners) (S : Route.Verts) :=
  4*G.a.θ*volume G.weight S +
    3*mass (touch (active H q) S) G.copies +
    4*G.a.θ*mass (touch (active H (s ∘ r)) S) G.copies

theorem move_work (hs : H ⊆ G.E) (hl : ListOf G r s (s b.1) (touch H (moved b)) l)
    (hk : ListOf G q (up s b) (s b.1) (touch H (moved b)) k) :
    Route.Patch.work (some (born G H r s b),l,k) ≤ payMove G H r s q (moved b) := by
  have hf := (touch_sub H (moved b)).trans hs
  have h1 := (hl.le hf).trans (mass_mono _ (active_next h hf))
  have h2 := hk.le hf
  rw [active_touch] at h1 h2
  have hp := G.a.ok.factor
  have hh := Nat.mul_pos hp (volume_pos (fun v _ => G.positive v) h.subX h.nonempty)
  have he := Nat.le_mul_of_pos_left (mass (touch (active H (s ∘ r)) (moved b)) G.copies) hp
  simp only [Route.Patch.work,Route.Patch.increase,Route.Patch.credit,born,bonus,Option.elim_some,
    payMove,active_touch]
  ring_nf at *; omega
end
end WM.Layer
