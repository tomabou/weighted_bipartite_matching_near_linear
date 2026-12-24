import WeightedMatching.Pricing.UnitCode
namespace WM.Pricing
open Machine Machine.Code Trie Route
open Route.Shard (Pile points active)
noncomputable section

def stepRate (c : Config) (g d : ℕ) :=
  3*Shard.cost (rule c) g d (factor c)+8*partRate c g+16000*(widthH c+1)
def staticRate (c : Config) (g d j : ℕ) := j*stepRate c g d+1

variable {c : Config} {g d j : ℕ} {l : Arcs} {u : Pile} {q : T ℝ}
theorem Session.count (h : Session c g d l u) : u.length ≤ 2*l.length :=
  h.parts.length.trans h.input.small
theorem Session.mass (h : Session c g d l u) : Shard.total active u ≤ 8*l.length := by
  have hh := h.parts.mass
  rw [Game.length_numbered,links,List.length_map] at hh
  have := h.input.small; omega

theorem Session.entries_time (h : Session c g d l u) (q : T ℝ) :
    (P.entries g).time ((c,q),u) ≤ (8*partRate c g+120)*l.length+9 := by
  unfold P.entries
  apply le_trans (map_pay _ _ _ (fun a => 14+partRate c g*Shard.active a) ?_)
  · rw [List.sum_map_add,List.sum_map_mul_left,List.map_const',List.sum_replicate,smul_eq_mul]
    have := Nat.mul_le_mul_left (partRate c g) h.mass
    have := h.count
    unfold Shard.total at *
    scalar_time; ring_nf at *; omega
  · intro a ha; have := cluster_time h.tuned (h.stable ha) q
    scalar_time; omega

theorem Session.compile_time (h : Session c g d l u) (q : T ℝ) :
    (P.compile g).time ((c,q),u) ≤
      (8*partRate c g+1400*(widthH c+1))*(l.length+1) := by
  have ht := P.book_time (widthH c) (u.map fun a => (points a,partPrice g c q a))
  have he : (u.map fun a => (points a,partPrice g c q a)).flatMap Prod.fst = Shard.listed u := by
    rw [List.flatMap_map]; rfl
  rw [he,h.parts.perm.length_eq,List.length_map] at ht
  have := Nat.mul_le_mul_left (300*(widthH c+1)) h.count
  have := Nat.mul_le_mul_left (300*(widthH c+1)) h.input.small
  rw [P.compile,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (h.entries_time q) _) _) ht) _)
  unfold P.widthH; scalar_time; ring_nf at *; omega

theorem pile_time (h : Input c l) (hc : Tuned c g d) :
    (P.pile g d).time (c,l) ≤
      3*Shard.cost (rule c) g d (factor c)*(l.length+1)+1100*(widthH c+1)*l.length+210 := by
  have ht := (Shard.assemble_spec hc.params h.data).2
  rw [Game.length_numbered,links,List.length_map] at ht
  have := Nat.mul_le_mul_left (Shard.cost (rule c) g d (factor c)) h.small
  rw [P.pile,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (P.ground_time c l) ht) _)
  ring_nf at *; omega

theorem packet_time (h : Input c l) (hc : Tuned c g d) :
    (P.packet g d).time (c,l) ≤
      (3*Shard.cost (rule c) g d (factor c)+8*partRate c g+3500*(widthH c+1))*(l.length+1) := by
  have ht := (h.session hc).compile_time (costs (widthH c) l)
  rw [P.packet,time_seq,time_pair,time_pair,time_seq _ P.costs]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.add_le_add_left (P.costs_time (widthH c) l) _) _) _) _)
      (pile_time h hc)) _) ht) _)
  unfold P.widthH; scalar_time; ring_nf; omega

theorem expansion_time (h : Input c l) (b : Book) (q : T ℝ) :
    P.expand.time ((((widthH c),l),b),q) ≤ 4200*(widthH c+1)*(l.length+1) := by
  have := P.used_time (widthH c) l
  have := Nat.mul_le_mul_left (800*(widthH c+widthH c+1)) h.small
  rw [P.expand,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (P.liftPrice_time _) _) _)
  scalar_time; ring_nf at *; omega

theorem one_step (h : Input c l) (hc : Tuned c g d) (j : ℕ) :
    (P.static g d (j+1)).time (c,l) ≤ stepRate c g d*(l.length+1) +
      (P.static g d j).time (c,next g d c l) := by
  have := packet_time h hc
  have := P.next_time c (packet g d c l) l
  have := expansion_time h (packet g d c l) (static g d j (c,next g d c l))
  rw [P.static,Code.extend,time_seq,time_pair,P.run,time_seq _ P.expand]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left this _) _) _) _)
  unfold P.widthH; scalar_time
  unfold next stepRate; ring_nf at *; omega

theorem static_time (h : Input c l) (hc : Tuned c g d) (j : ℕ) :
    (P.static g d j).time (c,l) ≤ staticRate c g d j*(l.length+1) := by
  induction j generalizing l with
  | zero => rw [P.static,time_atom,staticRate]; simp only [WM.Machine.Op.steps]; simp
  | succ j ih =>
    apply (one_step h hc j).trans
    have hh : Input c (next g d c l) := (h.session hc).following
    have hu := Nat.mul_le_mul_left (staticRate c g d j)
      (Nat.add_le_add_right (contract_le (widthH c) (packet g d c l) l) 1)
    apply (Nat.add_le_add_left ((ih hh).trans hu) _).trans
    unfold staticRate; exact le_of_eq (by ring)

end
end WM.Pricing
