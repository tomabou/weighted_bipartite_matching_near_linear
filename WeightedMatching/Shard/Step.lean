import WeightedMatching.Shard.Room
namespace WM.Route.Shard
open Cut Repair Panel Finset Machine Machine.Code
noncomputable section

def post (θ : ℕ) (s : Scene) (r : Both × List ℕ) :=
  (adjust θ r.1 (sides s r.2),r.2)
def step (g d : ℕ) (a : ℕ × Panel.Part) : Response :=
  (process g d a.2).elim Sum.inl (fun r => .inr (post a.1 a.2.1 r))

inductive Progress (p : Rule) (g d θ : ℕ) (J : Edges) (V : Verts) (m : Mass)
    (x : Panel.Part) (t : ℕ) : Response → Prop
  | steady {y : Panel.Part} (ok : Ready p d θ J V m y)
      (exp : Expands V (induced J V) m (quality p d))
      (time : ∀ z, t+amount p g d θ z y ≤ amount p g d θ z x+Panel.price p g d+20) :
      Progress p g d θ J V m x t (.inl y)
  | split {a b : Panel.Part} {w : List ℕ}
      (found : Scan.Found V (induced J V) m (ratio p) w)
      (left : Ready p d θ J (V \ w.toFinset) (charged m θ (border (induced J V) w.toFinset)) a)
      (right : Ready p d θ J w.toFinset (charged m θ (border (induced J V) w.toFinset)) b)
      (decrease : 2*(integral a+integral b)+volume m w.toFinset ≤ 2*integral x)
      (time : ∀ z, t+amount p g d θ z a+amount p g d θ z b+z*volume m w.toFinset ≤ amount p g d θ z x) :
      Progress p g d θ J V m x t (.inr ((a,b),w))

namespace P
def post : Code ℝ (fun a : (ℕ × Panel.Part) × Both × List ℕ =>
    Shard.post a.1.1 a.1.2.1 a.2) :=
  ((arg.fst.fst.pair (arg.snd.fst.pair ((arg.fst.snd.fst.pair arg.snd.snd).seq sides))).seq
    adjust).pair arg.snd.snd
def step (g d : ℕ) : Code ℝ (Shard.step g d) :=
  caseSum (arg.snd.seq (Panel.P.process g d)) arg.snd.inl post.inr
theorem post_time (θ : ℕ) (x : Panel.Part) (q : Both) (w : List ℕ) :
    post.time ((θ,x),q,w) ≤ sides.time (x.1,w)+adjust.time (θ,q,Shard.sides x.1 w)+50 := by
  unfold post; scalar_time; omega
end P

variable {p : Rule} {V : Verts} {J : Edges} {m : Mass} {g d θ : ℕ}
  {x : Panel.Part}

theorem step_spec (hp : Rules p g d θ) (h : Ready p d θ J V m x) :
    Progress p g d θ J V m x ((P.step g d).time (θ,x)) (step g d (θ,x)) := by
  have ho := process_spec hp.toRules h.ok h.ne h.fit
  rw [step,P.step,time_caseSum,time_seq]
  dsimp only
  cases he : process g d x with
  | inl y =>
    rw [he] at ho
    cases ho with
    | steady hy hx ht =>
      refine .steady ⟨hy,h.ne,h.fit,h.cover⟩ hx ?_
      intro z
      simp only [Sum.elim_inl]
      unfold amount integral; rw [hy.size,h.ok.size]; scalar_time; omega
  | inr r =>
    rw [he] at ho
    cases ho with
    | @divided a b w hf ha hb ht =>
      have hu := P.sides_time h.ok.1 hf.nodup hf.sub
      have hl := pairing h.ok.1 hf.sub
      obtain ⟨h1,h2,hw⟩ := adjust_spec hp.toRules ha hb hl θ
      obtain ⟨ha',hb',hd⟩ := derived hp h hf h1 h2
      refine .split hf ha' hb' hd ?_
      intro z
      apply sunk _ hd
      have := P.post_time θ x (a,b) w
      have hc : cut (induced J V) w.toFinset ≤ volume m w.toFinset :=
        (Nat.le_mul_of_pos_left _ hp.ratio).trans hf.sparse
      have := Nat.mul_le_mul_left (2*addCost p g d θ) hc
      have := Nat.le_mul_of_pos_right (Panel.price p g d) hf.nonempty
      have := Nat.le_mul_of_pos_right (bitsOf p+1) hf.nonempty
      simp only [Sum.elim_inr,time_inr]
      unfold factor; scalar_time; ring_nf at *; omega

end
end WM.Route.Shard
