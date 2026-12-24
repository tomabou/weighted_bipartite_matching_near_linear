import WeightedMatching.Game.Pad

/-! A fixed-round interface to the bisection strategy. Once a
certificate for the whole graph is obtained, any further responses
retain it. -/
namespace WM.Route.Game
open Greedy (Pair)
open Finset

abbrev Env := (ℕ × ℕ) × ℕ × ℕ
def bits (x : Env) := x.1.1
def lg (x : Env) := x.1.2
def groups (x : Env) := x.2.1
def rate (x : Env) := x.2.2
def rounds (x : Env) := 21*lg x + 1
def radius (x : Env) := 3200*rounds x*lg x
def load (x : Env) := (32*100*radius x + 1)*lg x
def jump (x : Env) := 16*rounds x*load x
def child (x : Env) : Env := (x.1,groups x,rate x/jump x)

abbrev Proposal := List ℕ ⊕ Phase
abbrev Survey := Env × List ℕ × Links
abbrev Finder := Survey → Proposal
abbrev State := Links × Option Phase
abbrev Input := Env × List ℕ × State
abbrev Message := Pair × Option Phase
abbrev Reply := (Env × State) × Message × Links

def blank : State := ([],none)

def present (n : ℕ) (w : List ℕ) (p : Proposal) : Message :=
  p.elim (fun a => (pad n w a,none)) (fun v => (pad n w (force v),some v))

def request (F : Finder) (u : Input) :=
  let a := u.2.2.2.elim (F (u.1,u.2.1,u.2.2.1)) Sum.inr
  present (bits u.1) u.2.1 a

def respond (a : Reply) : State :=
  (a.2.2 ++ a.1.2.1, a.2.1.2.elim none (fun p => some (revise (bits a.1.1) (rate a.1.1) p a.2.2)))

inductive History (V : Verts) : ℕ → Links → Prop where
  | nil : History V 0 []
  | add {j : ℕ} {g l : Links} :
    History V j g → Covers V l → History V (j+1) (l++g)

structure Ordinary (V : Verts) (g : Links) (a : List ℕ) : Prop where
  valid : Accepts V a
  large : V.card ≤ 4*a.length
  sparse : 100*cost g a.toFinset ≤ V.card

def Prepared (x : Env) (V : Verts) (g : Links) (p : Proposal) : Prop :=
  p.elim (Ordinary V g) fun w => Stage V g (rate x) (rate x) w ∧ w.2.2 = 1

structure Finishing (x : Env) (V : Verts) (i : ℕ) (g : Links) (p : Phase) : Prop where
  stage : Stage V g (rate x) (rate x) p
  time : Expansion V g (4*rate x) ∨ ∃ t ≤ lg x,
    p.2.2 = 2^t ∧ i ≤ 20*lg x+t ∧ (p.2.1 ≠ [] → p.2.2 ≤ p.2.1.length)

structure Active (x : Env) (V : Verts) (i : ℕ) (s : State) : Prop where
  history : History V i s.1
  mode : s.2.elim (Account V (lg x) i s.1) (Finishing x V i s.1)

def Enabled (x : Env) (V : Verts) (i : ℕ) (s : State) (p : Proposal) :=
  p.elim (fun a => Account V (lg x) i s.1 ∧ Ordinary V s.1 a) (Finishing x V i s.1)

def Legal (x : Env) (V : Verts) (i : ℕ) (s : State) (m : Message) :=
  Split V m.1 ∧ ∀ l, Response m.1 l → Active x V (i+1) (respond ((x,s),m,l))

variable {x : Env} {V : Verts} {i : ℕ} {s : State} {g l : Links} {p : Phase}
  {w : List ℕ} {r : Pair}

theorem History.inside (h : History V i g) : Inside V g := by
  induction h with
  | nil => simp [Inside]
  | add _ hc ih =>
    intro e he
    exact (List.mem_append.mp he).elim (hc.inside _) (ih _)

theorem History.size (h : History V i g) : 2*g.length = i*V.card := by
  induction h with
  | nil => simp
  | add _ hc ih => rw [List.length_append,mul_add,hc.length,ih,add_comm,Nat.succ_mul]

theorem initial_state (x : Env) (V : Verts) : Active x V 0 blank :=
  ⟨.nil,zero_account V _⟩

theorem Finishing.finished (h : Finishing x V i g p) (hi : rounds x ≤ i) :
    Expansion V g (4*rate x) := by
  rcases h.time with hh|⟨t,ht,_,hh,_⟩
  · exact hh
  · unfold rounds at hi; omega

theorem Active.finished (h : Active x V i s) (hk : 2 ≤ lg x) (hi : rounds x ≤ i) :
    Expansion V s.1 (4*rate x) := by
  have hm := h.mode
  cases he : s.2 with
  | none =>
    rw [he,Option.elim_none] at hm
    have := hm.rounds hk
    unfold rounds at hi; omega
  | some p =>
    rw [he,Option.elim_some] at hm
    exact hm.finished hi

theorem Finishing.next (h : Finishing x V i g p) (hg : Inside V g) (hf : Fit (bits x) V)
    (hk : V.card < 2^lg x) (hs : Split V r) (hr : Response r l)
    (hw : (force p).toFinset ⊆ r.1.toFinset) :
    Finishing x V (i+1) (l++g) (revise (bits x) (rate x) p l) := by
  by_cases hm : more (rate x) p
  · obtain ⟨ha,hb,hc⟩ := h.stage.continue hf hs hr hw hm
    refine ⟨ha,?_⟩
    rcases h.time with hh|⟨t,ht,he,hi,hz⟩
    · exact .inl (hh.add _)
    have hl := hz (more_iff.mp hm).2
    have hu := h.stage.space
    have ht' : t < lg x := by
      by_contra! hf
      have hh := pow_le_pow_right₀ (show 1 ≤ (2:ℕ) by decide) hf
      omega
    exact .inr ⟨t+1,ht',by rw [hc,he,pow_succ'],by omega,fun _ => by omega⟩
  · have hh := h.stage.final hg hs hr hw hm
    rw [revise,if_neg hm]
    have hp := h.stage
    refine ⟨{ hp with bound := ?_ },.inl hh⟩
    intro S U hu
    have he := hp.bound S hu
    rw [cost_append]
    apply he.trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _

end WM.Route.Game
