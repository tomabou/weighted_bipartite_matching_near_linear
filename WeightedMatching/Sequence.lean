import WeightedMatching.FlatPay
import WeightedMatching.Index

namespace WM.Machine.Code
variable {Γ A B W : Type} [Field W] [LinearOrder W] {l : Γ → List A}

def sumI : Code W (fun l : List ℕ => l.sum) :=
  (backward arg (atom .zeroI) (arg.snd.snd.binary arg.snd.fst .plusI)).castFun
    (by intro l; induction l <;> simp_all)

def sumW : Code W (fun l : List W => l.sum) :=
  (backward arg (atom .zero) (arg.snd.snd.binary arg.snd.fst .plus)).castFun
    (by intro l; induction l <;> simp_all)

theorem sumI_time (l : List ℕ) : sumI.time (W := W) l ≤ 38*l.length+7 := by
  rw [sumI,time_castFun]
  apply le_trans (backward_le _ _ _ _ 13 (by intros; scalar_time; omega))
  scalar_time; omega

theorem sumW_time (l : List W) : sumW.time l ≤ 38*l.length+7 := by
  rw [sumW,time_castFun]
  apply le_trans (backward_le _ _ _ _ 13 (by intros; scalar_time; omega))
  scalar_time; omega

def pick {p : Γ × A → Bool} (ls : Code W l) (v : Code W p) :
    Code W (fun x => (l x).find? fun a => p (x,a)) :=
  (backward ls (atom .none) (branch ((arg.fst.pair arg.snd.snd).seq v)
    (arg.snd.snd.unary .some) arg.snd.fst)).castFun (by
      intro x
      induction l x with
      | nil => rfl
      | cons a r ih => simp only [List.foldr_cons,List.find?_cons,ih]; cases p (x,a) <;> rfl)

theorem pick_le {p : Γ × A → Bool} (ls : Code W l) (v : Code W p) (x : Γ) (k : ℕ)
    (h : ∀ a ∈ l x, v.time (x,a) ≤ k) :
    (ls.pick v).time x ≤ ls.time x + (50+k)*(l x).length+6 := by
  rw [pick,time_castFun]
  apply le_trans (backward_le _ _ _ _ (25+k) ?_)
  · rw [time_atom,show 25+(25+k) = 50+k by omega]; simp only [WM.Machine.Op.steps]; omega
  · intro a ha b
    have := h a ha
    scalar_time; split <;> omega

def tie (s : List B × List (A × B)) (a : A) :=
  (s.1.tail,s.1.head?.elim s.2 (fun b => (a,b)::s.2))

theorem tie_spec (l : List A) (r : List B) (z : List (A × B)) :
    l.foldl tie (r,z) = (r.drop l.length,(l.zip r).reverse ++ z) := by
  induction l generalizing r z with
  | nil => simp
  | cons a l ih =>
    cases r with
    | nil => simpa [tie] using ih [] z
    | cons b r =>
      rw [List.foldl_cons,show tie (b::r,z) a = (r,(a,b)::z) by rfl,ih]
      simp

def zip : Code W (fun x : List A × List B => x.1.zip x.2) :=
  ((scan arg.fst (arg.snd.pair (atom .nil))
    (f := fun x => tie x.2.1 x.2.2)
    ((arg.snd.fst.fst.unary .tail).pair
      (caseOpt (arg.snd.fst.fst.unary .head?) arg.snd.fst.snd
        ((arg.fst.snd.snd.pair arg.snd).binary arg.fst.snd.fst.snd .cons)))).snd.rev).castFun
    (by intro x; simp [tie_spec])

theorem zip_time (l : List A) (r : List B) :
    zip.time (W := W) (l,r) ≤ 90*l.length+20 := by
  rw [zip,time_castFun]
  apply le_trans (rev_le _ _)
  simp only [tie_spec,List.append_nil,List.length_reverse,List.length_zip,snd,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (scan_le _ _ _ _ 58 ?_) _) _) _) _)
  · scalar_time; omega
  · intro a ha t
    scalar_time; cases t.1.head? <;> simp only [Option.elim] <;> omega

def enum : Code W (fun l : List A => (List.range l.length).zip l) :=
  ((arg.len.seq range).pair arg).seq zip

theorem enum_time (l : List A) :
    enum.time (W := W) l ≤ 140*l.length+45 := by
  have := len_le (W := W) arg l
  have := range_time (W := W) l.length
  have hh := zip_time (W := W) (List.range l.length) l
  rw [List.length_range] at hh
  unfold enum; simp only [arg,time_seq,time_atom,WM.Machine.Op.steps,time_pair] at *; omega

end WM.Machine.Code
