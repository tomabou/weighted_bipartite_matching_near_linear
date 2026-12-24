import WeightedMatching.Sorting.Merge
import WeightedMatching.Pay

namespace WM.Sorting
open Machine Machine.Code
variable {A W : Type} (s : A → A → Bool)
abbrev Runs (A : Type) := List (List A)
abbrev State (A : Type) := Runs A × Option (List A)

def pass : Runs A → Runs A
  | [] => []
  | [a] => [a]
  | a::b::l => a.merge b s :: pass l

def collect (x : State A) (a : List A) : State A :=
  x.2.elim (x.1,some a) fun b => (b.merge a s :: x.1,none)

def finish (x : State A) := (x.2.elim x.1 fun b => b::x.1).reverse

theorem pass_eq (l t : Runs A) :
    finish (l.foldl (collect s) (t,none)) = t.reverse ++ pass s l := by
  induction l using pass.induct generalizing t with
  | case1 => simp [finish,pass]
  | case2 a => simp [finish,collect,pass]
  | case3 a b l ih =>
    simp only [List.foldl_cons,collect,Option.elim_none,Option.elim_some]
    rw [ih,pass]
    simp

variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {s} (cmp : Code W (fun x : A × A => s x.1 x.2))

def body : Code W (fun x : Runs A × State A × List A => collect s x.2.1 x.2.2) :=
  caseOpt arg.snd.fst.snd
    (arg.snd.fst.fst.pair (arg.snd.snd.unary .some))
    ((((arg.snd.pair arg.fst.snd.snd).seq (merge cmp)).binary arg.fst.snd.fst.fst .cons).pair
      (.atom .none))

def passCode : Code W (pass s) :=
  ((scan arg ((atom .nil).pair (atom .none)) (body cmp)).seq
    (caseOpt arg.snd arg.fst (arg.snd.binary arg.fst.fst .cons)).rev).castFun
    (fun x => by simpa using pass_eq s x [])

variable {k : ℕ}

def credit (k : ℕ) (x : State A) := x.2.elim 0 (fun a => (140+k)*a.length)

theorem body_le (h : ∀ x, cmp.time x ≤ k) (l : Runs A) (t : State A) (a : List A) :
    (body cmp).time (l,t,a) + credit k (collect s t a) ≤ (140+k)*a.length + 80 + credit k t := by
  rcases t with ⟨t,_|b⟩ <;> unfold body credit collect <;> scalar_time <;>
    simp only [Option.elim_none,Option.elim_some]
  · omega
  · have := merge_le cmp h (b,a)
    simp only [Nat.mul_add] at this
    omega

theorem charge_eq (l : Runs A) :
    (l.map (fun a => (140+k)*a.length + 80)).sum =
      (140+k)*l.flatten.length + 80*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatten_cons,List.length_append,
      ih,Nat.mul_add]
    omega

theorem halve (l : Runs A) : (pass s l).length = (l.length+1)/2 := by
  induction l using pass.induct with
  | case1 => simp [pass]
  | case2 => simp [pass]
  | case3 a b l ih => rw [pass,List.length_cons,ih,List.length_cons,List.length_cons]; omega

theorem pass_le (h : ∀ x, cmp.time x ≤ k) (l : Runs A) :
    (passCode cmp).time l ≤ (140+k)*l.flatten.length + 105*l.length + 50 := by
  unfold passCode
  rw [time_castFun,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (scan_pay _ _ _ _ (fun a => (140+k)*a.length + 80) (credit k)
      (fun _ => True) trivial (fun a _ t _ => ⟨body_le cmp h _ t a,trivial⟩))
    (rev_le _ _)) _)
  rw [charge_eq]
  have he := congrArg List.length (pass_eq s l [])
  simp only [finish,List.reverse_nil,List.nil_append,List.length_reverse,halve] at he
  rw [he]
  scalar_time
  simp only [credit,Option.elim_none]
  generalize (List.foldl (collect s) ([],none) l).2 = o
  cases o <;> simp only [Option.elim_none,Option.elim_some] <;> omega

end WM.Sorting
