import WeightedMatching.HK.Reset

/-! One transition of the bounded-label search. -/
namespace WM.HK

variable {W : Type}

abbrev Config := Mode × List ℕ
abbrev Active (W : Type) := ℕ × Control W
abbrev Result (W : Type) := Event W × RAM W

def todo (a : Active W) : Control W := (a.1::a.2.1,a.2.2)

def skip (a : Active W) (s : RAM W) : Result W := (.inl (todo a),cut s a.1)

def push (m : Mode) (a : Active W) (e f : Edge W) (s : RAM W) : Result W :=
  (.inl (src f::a.2.1,a.2.2.1,(e,f)::a.2.2.2),enter m (occupy (cut s a.1) e) (src f))

def success (x : Config) (a : Active W) (e : Edge W) (s : RAM W) : Result W :=
  (.inl (a.2.1,a.2.2.1,[]),restart x.1 x.2 a.2.1 (occupy (cut s a.1) e))

def explore (x : Config) (a : Active W) (e : Edge W) (s : RAM W) : Result W :=
  (s.2 (dst e)).elim
    (if decide (label s a.1 ≤ 0) then skip a s else success x a e s)
    (fun f => if decide (label s a.1 ≤ label s (src f)) then skip a s else push x.1 a e f s)

def pop (m : Mode) (a : Active W) (f : Frame W) (s : RAM W) : Result W :=
  (.inl (src f.1::a.2.1,a.2.2.1,a.2.2.2.tail),occupy (retreat m s a.1) f.2)

def back (m : Mode) (a : Active W) (s : RAM W) : Result W :=
  (a.2.2.2.head?).elim
    (if m.1 then (.inr (a.1::a.2.1),s) else (.inl (todo a),raise s a.1))
    (fun f => pop m a f s)

def visit (x : Config) (a : Active W) (s : RAM W) : Result W :=
  if (!x.1.1 && decide (x.1.2 ≤ label s a.1)) then
    (.inl (a.2.1,a.1::a.2.2.1,[]),s)
  else
    (rest s a.1).head?.elim (back x.1 a s) (fun e => explore x a e s)

def tick (x : Config) (c : Control W) (s : RAM W) : Result W :=
  c.1.head?.elim (.inr c.2.1,s) (fun u => visit x (u,c.1.tail,c.2) s)

/-- A left-vertex scan is done only when a root is covered in the final
pass. This analytical charge is not part of the algorithm. -/
def fee (l : ℕ) (m : Mode) (c : Control W) (r : Event W) : ℕ :=
  r.elim (fun d => if m.1 ∧ d.1.length < c.1.length then l+1 else 1) (fun _ => 1)

def weight (G : Instance W) (m : Mode) : ℕ :=
  if m.1 then 2*initialCredit G.m G.l m.2 + G.l + 1 else 1

def potential (G : Instance W) (m : Mode) (c : Control W) (s : RAM W) : ℕ :=
  2*credit G s m.2 + c.2.2.length + c.1.length*weight G m + 1

def Transition (G : Instance W) (m : Mode) (c : Control W) (s : RAM W) (r : Result W) : Prop :=
  r.1.elim (fun d => Phase G m d r.2 ∧
    fee G.l m c r.1 + potential G m d r.2 ≤ potential G m c s)
    (fun us => Ended G m us r.2 ∧ 1 ≤ potential G m c s)

def config (G : Instance W) (m : Mode) : Config := (m,List.range G.l)

variable {G : Instance W} {s t : RAM W} {m : Mode} {M : Edges W}
variable {us fs : List ℕ} {u : ℕ} {p : Stack W}

theorem same_size {v : ℕ} {q : Stack W}
    (h : Live G m (v::us,fs,q) t M)
    (hc : 2*credit G t m.2 + q.length < 2*credit G s m.2 + p.length) :
    Transition G m (u::us,fs,p) s (.inl (v::us,fs,q),t) := by
  refine (show Phase G m _ _ ∧ _ from ⟨⟨M,h⟩,?_⟩)
  simp only [fee,Sum.elim,List.length_cons,lt_self_iff_false,and_false,if_false,potential]
  omega

theorem ended_pay {xs : List ℕ} (h : Ended G m xs t) (c : Control W) :
    Transition G m c s (.inr xs,t) :=
  show Ended G m xs t ∧ 1 ≤ potential G m c s from ⟨h,Nat.le_add_left _ _⟩

theorem Live.walking (h : Live G m (u::us,fs,p) s M) : Walking G s m M u p := h.track
theorem Live.source (h : Live G m (u::us,fs,p) s M) : u < G.l ∧ u ∉ M.map src :=
  h.free.first

end WM.HK
