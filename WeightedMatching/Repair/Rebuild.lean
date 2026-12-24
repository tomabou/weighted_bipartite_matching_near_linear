import WeightedMatching.Repair.Invariant

namespace WM.Route.Repair
open Cut Finset

variable {V U S : Verts} {E F : Edges} {m γ r : Mass} {b k c a z : ℕ}
  {l y : Walks} {x : Settings} {t : Slots} {q p : Source}
  {d : Transfer.Plan} {e : Game.Env} {s : Transfer.Trace} {j n : ℕ}

theorem top (h : Transfer.Valid e d E m j n) (hs : Transfer.result e d E m (.inl s)) :
    Certificate (Transfer.vertices d) E m m (2*Game.rounds e) (4*Game.rate e)
      (Game.rounds e*capacity (Transfer.config d)) (freq s.2.1) s.2.2 := by
  obtain ⟨hr,hu⟩ := h.success hs
  refine ⟨fun _ hv => h.roll.sub _ (hr.inside _ (List.mem_append_right _ hv)),hr.routes,?_,?_⟩
  · intro v hv
    have := hr.degree v hv
    rw [degree,add_comm,this]; exact le_of_eq (by ring)
  · intro S hh hl
    exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans (hu _ hh hl)

theorem valid_ends (h : Success x V E q t z p y) (hq : Within V q) : Located V y :=
  located fun _ hs => ⟨hq _ (h.supply.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem hs))),
    h.inside _ (List.mem_map_of_mem hs)⟩

theorem gap (h : Success x V E q t z p y) (S : Verts) :
    volume (freq q) S ≤ volume (freq p) S + volume (freq (y.map endOf)) S + boundary y S := by
  rw [← freq_perm h.supply,Transfer.freq_hits,Transfer.freq_hits,Transfer.freq_hits,
    List.map_append]
  have hh := (Game.hits_cost (Game.realized y) S).1
  rw [Game.left_real,Game.right_real] at hh
  rw [Game.hits,List.filter_append,List.length_append,← Game.hits,← Game.hits]
  unfold Greedy.starts Greedy.ends at hh
  unfold boundary
  omega

theorem loss (k a u r w c p : ℕ) (hk : 1 ≤ k) (ha : 2*(2*k) ≤ a)
    (h : u ≤ k*(w+r)) (hg : a*r ≤ p+u+c) :
    u ≤ (2*k)*(w+c+p) := by
  by_cases hh : 2*k*r ≤ u
  · have hu := Nat.mul_le_mul_left 2 h
    ring_nf at *; omega
  · have hl := (Nat.mul_le_mul_right r ha).trans hg
    have hm := Nat.le_mul_of_pos_left (p+c) hk
    ring_nf at *; omega

theorem lower (h : Certificate V E m γ b k c r l) (hq : Within V q)
    (hs : ∀ v ∈ V, freq q v = a*r v)
    (ht : ∀ v ∈ V, free x t v = m v)
    (hk : 1 ≤ k) (ha : 2*(2*k) ≤ a)
    (hu : Success x V E q t z p y) :
    Certificate V E m γ (a*b+1) (2*k) (c+capacity x) (freq p) (l++y) := by
  refine ⟨h.inside.append (valid_ends hu hq),Transfer.append_routes h.paths hu.routes,?_,?_⟩
  · intro v hv
    have hl := hs v hv
    rw [← freq_perm hu.supply,freq_append] at hl
    have hd := (hu.used v hv).trans (ht v hv).le
    have he := Nat.mul_le_mul_left a (h.bound _ hv)
    have hm := Nat.le_mul_of_pos_left (degree l v) (show 0 < a by omega)
    rw [degree_append,show degree y v = freq (Transfer.ends y) v from rfl,Transfer.ends,freq_append]
    ring_nf at *; omega
  · intro S hx hg
    have hl := gap hu S
    have he : volume (freq q) S = a*volume r S := by
      rw [volume,volume,mul_sum]; exact sum_congr rfl fun v hv => hs v (hx hv)
    have hd : volume (freq (y.map endOf)) S ≤ volume m S :=
      sum_le_sum fun v hv => (hu.used _ (hx hv)).trans (ht _ (hx hv)).le
    rw [he] at hl
    rw [boundary_append]
    exact loss _ a _ _ _ _ _ hk ha (h.cut _ hx hg) (by omega)

end WM.Route.Repair
