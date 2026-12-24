import WeightedMatching.Transfer.Control
namespace WM.Route.Transfer
open Machine Machine.Code Cut
open Game (Finder Message Split Action Finds Active Ready)
noncomputable section

def perRound (x : Game.Env) (d : Plan) (c : ℕ) :=
  130000*(effort d + Game.bits x+1) + 2*Game.price x c

variable {x : Game.Env} {d : Plan} {E : Edges} {m : Mass} {k j n i c B : ℕ}
  {r : Roll} {p : Greedy.Pair} {b : Message} {s : Trace} {q : Delivery}
  {F : Finder} {f : Code ℝ F}

theorem Roster.offered {V : Verts} (hr : Roster V m n k r) (hs : Split r.2.toFinset p) :
    Offered V m (assign r.1 p.1) ∧ Offered V m (assign r.1 p.2) := by
  obtain ⟨ha,hb,hc,hd⟩ := hr.bounds hs
  have he := hr.halves hs
  exact ⟨⟨ha,he.1,hc⟩,⟨hb,he.2,hd⟩⟩

theorem unit_ge (d : Plan) (m : Mass) : (bits (config d)+1)*(volume m (vertices d)+1) ≤ unit d m :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

namespace P

theorem runRound_spec (g : Setup d E m j)
    (hr : Roster (vertices d) m (bits (config d)) k r)
    (hs : Split r.2.toFinset b.1) :
    Answer d E m (Transfer.assign r.1 b.1.1) (Transfer.assign r.1 b.1.2)
      (Transfer.runRound d r.1 b) ∧
    runRound.time ((d,r.1),b) ≤ 115000*unit d m := by
  obtain ⟨hl,hf⟩ := hr.offered hs
  refine ⟨g.answer hl hf,?_⟩
  have := search_time g hl hf
  have ha := assign_time r.1 b.1.1
  have hb := assign_time r.1 b.1.2
  obtain ⟨hl',hr'⟩ := hr.halves hs
  simp only [Transfer.assign,List.length_map] at hl' hr'
  rw [hl',hr.book] at ha
  rw [hr',hr.book] at hb
  have := unit_ge d m
  unfold runRound; scalar_time; ring_nf at *; omega

theorem register
    (hr : Roster (vertices d) m (Game.bits x) (Game.lg x) r)
    (ha : Action x r.2 i s.1 b) (h : Active x r.2.toFinset i s.1)
    (ht : Record d E m r i s)
    (hq : Sent d E (Transfer.assign r.1 b.1.1) (Transfer.assign r.1 b.1.2) q) :
    Meets x d E m r (i+1) (.inl (Transfer.add x s b q)) ∧
    add.time ((x,s),b,q) ≤ 3000*(Game.bits x+1)*(volume m (vertices d)+1) := by
  have hs := ha.legal.1
  obtain ⟨hu,hv⟩ := ha.tell ⟨hr.proper,h⟩ (hq.response hs)
  refine ⟨⟨hu.2,ht.step hr hs hq _⟩,(add_time _ _ _ _).trans ?_⟩
  have he := hq.equal hs
  have hl := hq.left.length_eq
  rw [List.length_append,List.length_map,(hr.halves hs).1] at hl
  rw [hr.size] at hv
  ring_nf at *; omega

theorem respond_spec (g : Setup d E m j) (hn : Game.bits x = bits (config d))
    (hr : Roster (vertices d) m (Game.bits x) (Game.lg x) r)
    (ha : Action x r.2 i s.1 b) (h : Active x r.2.toFinset i s.1)
    (ht : Record d E m r i s) :
    Meets x d E m r (i+1) (Transfer.respond ((x,d),r) s b) ∧
    respond.time ((((x,d),r),s),b) ≤
      115000*unit d m+3100*(Game.bits x+1)*(volume m (vertices d)+1) := by
  have hr' := hr
  rw [hn] at hr'
  obtain ⟨hh,hc⟩ := runRound_spec g hr' ha.legal.1
  unfold respond Transfer.respond; scalar_time
  cases he : Transfer.runRound d r.1 b with
  | inl q =>
    rw [he] at hh
    obtain ⟨hu,hv⟩ := register hr ha h ht hh
    exact ⟨hu,by simp only [Sum.elim]; ring_nf at *; omega⟩
  | inr u =>
    rw [he] at hh
    exact ⟨hh,by simp only [Sum.elim]; ring_nf at *; omega⟩

theorem turn_spec (g : Setup d E m j) (hn : Game.bits x = bits (config d))
    (hr : Roster (vertices d) m (Game.bits x) (Game.lg x) r)
    (hb : r.2.length ≤ B) (hf : Finds f x B c)
    (hi : i < Game.rounds x) (t : Running) (h : Meets x d E m r i t) :
    Meets x d E m r (i+1) (Transfer.turn F ((x,d),r) t) ∧
    (turn f).time (((x,d),r),t) ≤ perRound x d c*(volume m (vertices d)+1) := by
  cases t with
  | inr =>
    refine ⟨h,?_⟩
    unfold turn perRound; scalar_time; simp only [Sum.elim]; ring_nf; omega
  | inl s =>
    change Active _ _ _ _ ∧ Record _ _ _ _ _ _ at h
    obtain ⟨ha,ht⟩ := hf.ask ⟨hr.proper,h.1⟩ hb hi
    obtain ⟨he,hc⟩ := respond_spec g hn hr ha h.1 h.2
    refine ⟨he,?_⟩
    rw [hr.size] at ht
    unfold turn perRound; scalar_time; simp only [Sum.elim]
    unfold unit at hc; ring_nf at *; omega

end P
end
end WM.Route.Transfer
