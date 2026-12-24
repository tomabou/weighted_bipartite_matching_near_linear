import WeightedMatching.Cable.Time
namespace WM.Wiring
open Cable
open Layer (Arc SetE key)
open Oracle (Arcs)
noncomputable section

abbrev Write := ℕ × ℕ × Cable.Row
abbrev Log := List Write
def blank : Board := fun _ => []
def change (p : Write) (s : Scene) : Scene :=
  Function.update s p.1 (Function.update (s p.1) p.2.1 p.2.2)
def applyLog (l : Log) (s : Scene) := l.foldr change s
def flush (d : ℕ) (keys : List ℕ) : Log := keys.map fun i => (d,out i,[])
def fill (d : ℕ) (l : Arcs) (f : Arc → Cable.Row) : Log := l.map fun e => (d,axis e,f e)
def clear (d : ℕ) (e : Arc) : Write := (d,axis e,[])
def copy (d : ℕ) (e : Arc) : Write := (d,axis e,copies (key e))
def Clean (s : Scene) (d m : ℕ) := ∀ j, d≤j → j<m → s j=blank
def Above (s t : Scene) (d : ℕ) := ∀ j, d≤j → s j=t j
def Single (d : ℕ) (l : Log) := ∀ p ∈ l, p.1=d
def Safe (w b d m : ℕ) (l : Log) :=
  ∀ p ∈ l, d≤p.1 ∧ p.1<m ∧ p.2.1<2^w ∧ Fits w b p.2.2
def Fine (w b d : ℕ) (l : Log) :=
  ∀ p ∈ l, p.1=d ∧ p.2.1<2^w ∧ Fits w b p.2.2

variable {s t : Scene} {d w b m i j : ℕ} {l r : Log} {p : Write}
@[simp] theorem nil (s : Scene) : applyLog [] s=s := rfl
@[simp] theorem cons (p : Write) (l : Log) (s : Scene) :
    applyLog (p::l) s=change p (applyLog l s) := rfl
@[simp] theorem append (l r : Log) (s : Scene) :
    applyLog (l++r) s=applyLog l (applyLog r s) := List.foldr_append
theorem at_same (p : Write) (s : Scene) : change p s p.1 p.2.1=p.2.2 := by simp [change]
theorem at_other (s : Scene) (h : i≠p.1 ∨ j≠p.2.1) : change p s i j=s i j := by
  by_cases he : i=p.1
  · subst i; exact (congrFun (Function.update_self _ _ _) j).trans (Function.update_of_ne (h.resolve_left (not_not.mpr rfl)) _ _)
  · simp [change,he]
theorem outside (s : Scene) (h : ∀ p ∈ l, i≠p.1 ∨ j≠p.2.1) : applyLog l s i j=s i j := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [cons,at_other _ (h _ List.mem_cons_self)]
    exact ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
theorem same (he : p ∈ l) (h : ∀ q ∈ l, p.1=q.1 → p.2.1=q.2.1 → p.2.2=q.2.2) (s : Scene) :
    applyLog l s p.1 p.2.1=p.2.2 := by
  induction l with
  | nil => contradiction
  | cons q l ih =>
    rw [cons]
    by_cases hx : p.1=q.1 ∧ p.2.1=q.2.1
    · rw [hx.1,hx.2,h _ List.mem_cons_self hx.1 hx.2,at_same]
    rw [at_other _ (not_and_or.mp hx)]
    exact ih ((List.mem_cons.mp he).resolve_left fun e => hx (by rw [e]; simp))
      (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
theorem nil_fit (w b : ℕ) : Fits w b [] := ⟨Nat.zero_le _,by simp⟩
theorem Fine.single (h : Fine w b d l) : Single d l := fun _ hm => (h _ hm).1
theorem Fine.above (h : Fine w b d l) (s : Scene) : Above s (applyLog l s) (d+1) := by
  intro i hi; funext j; exact (outside s fun p hp => .inl (by rw [h.single _ hp]; omega)).symm
theorem Fine.safe (h : Fine w b d l) (hd : d<m) : Safe w b d m l :=
  fun p hp => ⟨(h.single p hp).ge,(h.single p hp).trans_lt hd,(h _ hp).2⟩
theorem Fine.empty (w b d : ℕ) : Fine w b d [] := by simp [Fine]
theorem Fine.cons (h : Fine w b d l) (hi : i<2^w) {y : Cable.Row} (hy : Fits w b y) :
    Fine w b d ((d,i,y)::l) := by
  intro p hp; rcases List.mem_cons.mp hp with rfl|hp
  · exact ⟨rfl,hi,hy⟩
  · exact h p hp
theorem Safe.append (h : Safe w b d m l) (hr : Safe w b d m r) : Safe w b d m (l++r) :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (hr p)
theorem Safe.empty (w b d m : ℕ) : Safe w b d m [] := by simp [Safe]
theorem Safe.lower (h : Safe w b (d+1) m l) : Safe w b d m l :=
  fun p hp => ⟨Nat.le_of_succ_le (h p hp).1,(h p hp).2⟩
theorem Safe.under (h : Safe w b d m l) (s : Scene) (hi : i<d) : applyLog l s i=s i := by
  funext j; exact outside s fun p hp => .inl (ne_of_lt (hi.trans_le (h p hp).1))

end
end WM.Wiring
