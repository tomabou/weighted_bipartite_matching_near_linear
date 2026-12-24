import WeightedMatching.RAM.Each

/-! Derived scans for read-only table lookups. -/
namespace WM.Machine

abbrev Reading (σ Γ A : Type) := Γ → σ → A
def reading {σ Γ A : Type} (f : Reading σ Γ A) : Effect σ Γ A := fun x s => (f x s,s)

namespace Cmd
open Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {σ Γ A B : Type} {l : Γ → List A} {b : Reading σ (Γ × A) B}
variable {test : Reading σ (Γ × A) Bool}

def readMap (ls : Code W l) (body : Cmd W (reading b)) :
    Cmd W (reading fun x s => (l x).map fun a => b (x,a) s) :=
  ((Cmd.scan ls (atom .nil)
    (f := fun x : Γ × List B × A => fun s => (b (x.1,x.2.2) s :: x.2.1,s))
    ((onInput (arg.fst.pair arg.snd.snd) body).bind
      (Cmd.pure (arg.snd.binary arg.fst.snd.fst .cons)))).seq
        (Cmd.pure arg.rev)).changeFun (by
    intro x s
    have hh (r : List A) (t : List B) :
        r.foldl (fun (a : List B × σ) e => (b (x,e) a.2 :: a.1, a.2)) (t,s) =
          ((r.map (fun a => b (x,a) s)).foldl (fun a e => e::a) t,s) := by
      induction r generalizing t with
      | nil => rfl
      | cons e r ih => exact ih _
    simp only [effSeq,effScan,reading,hh,foldCons,List.reverse_reverse])

def readFilter (ls : Code W l) (body : Cmd W (reading test)) :
    Cmd W (reading fun x s => (l x).filter fun a => test (x,a) s) :=
  ((Cmd.scan ls (atom .nil)
    (f := fun x : Γ × List A × A => fun s =>
      ((if test (x.1,x.2.2) s then x.2.2 :: x.2.1 else x.2.1),s))
    ((onInput (arg.fst.pair arg.snd.snd) body).bind
      (Cmd.pure (.branch arg.snd (arg.fst.snd.snd.binary arg.fst.snd.fst .cons) arg.fst.snd.fst)))).seq
        (Cmd.pure arg.rev)).changeFun (by
    intro x s
    have hh (r t : List A) :
        r.foldl (fun (a : List A × σ) e =>
          ((if test (x,e) a.2 then e::a.1 else a.1), a.2)) (t,s) =
          ((r.filter (fun a => test (x,a) s)).foldl (fun a e => e::a) t,s) := by
      rw [List.foldl_filter]
      induction r generalizing t with
      | nil => rfl
      | cons e r ih => exact ih _
    simp only [effSeq,effScan,reading,hh,foldCons,List.reverse_reverse])

theorem readMap_le (ls : Code W l) (body : Cmd W (reading b)) (x : Γ) (s : σ) (k : ℕ)
    (h : ∀ a ∈ l x, ∀ t, body.time (x,a) t ≤ k) :
    (readMap ls body).time x s ≤ ls.time x + (65+k)*(l x).length + 12 := by
  unfold readMap
  rw [time_changeFun,Cmd.time_seq,time_pure]
  have hlen (r : List A) (t : List B × σ) :
      (r.foldl (fun (a : List B × σ) e => (b (x,e) a.2 :: a.1, a.2)) t).1.length =
        r.length+t.1.length := by
    induction r generalizing t with
    | nil => simp
    | cons e r ih => rw [List.foldl_cons,ih]; simp only [List.length_cons]; omega
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (scan_le _ _ _ _ _ (37+k) ?_) (Nat.add_le_add_right (rev_le _ _) _)) _)
  · simp only [effScan,hlen,List.length_nil,arg,Code.time_atom,WM.Machine.Op.steps,Nat.add_mul]
    omega
  · intro a ha t v
    have := h a ha v
    rw [Cmd.time_bind,time_onInput,time_pure]
    scalar_time
    omega

theorem readFilter_le (ls : Code W l) (body : Cmd W (reading test)) (x : Γ) (s : σ) (k : ℕ)
    (h : ∀ a ∈ l x, ∀ t, body.time (x,a) t ≤ k) :
    (readFilter ls body).time x s ≤ ls.time x + (75+k)*(l x).length + 12 := by
  unfold readFilter
  rw [time_changeFun,Cmd.time_seq,time_pure]
  have hlen (r : List A) (t : List A × σ) :
      (r.foldl (fun (a : List A × σ) e =>
        ((if test (x,e) a.2 then e::a.1 else a.1), a.2)) t).1.length ≤
        r.length+t.1.length := by
    induction r generalizing t with
    | nil => simp
    | cons e r ih =>
      rw [List.foldl_cons]
      apply (ih _).trans
      simp only [List.length_cons]
      split <;> simp
      omega
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (scan_le _ _ _ _ _ (47+k) ?_) (Nat.add_le_add_right (rev_le _ _) _)) _)
  · have hl := hlen (l x) ([],s)
    simp only [effScan,List.length_nil,arg,Code.time_atom,WM.Machine.Op.steps,Nat.add_mul] at hl ⊢
    omega
  · intro a ha t v
    have := h a ha v
    rw [Cmd.time_bind,time_onInput,time_pure]
    scalar_time
    split <;> omega

end Cmd
end WM.Machine
