import WeightedMatching.Tree.Programs
import WeightedMatching.ScanTime

namespace WM.Tree
open Machine Machine.Code

variable {W : Type}
theorem keys_length (I : KernelIn W) : (K.keys I).length = 2*I.1.length+I.2.length := by
  suffices ∀ (l : List (Arc W)) (v : List ℕ),
      (l.foldl (fun a e => src e.1 :: dst e.1 :: a) v).length = 2*l.length+v.length by
    rw [K.keys,this,List.length_map]
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro v
    rw [List.foldl_cons,ih]
    simp only [List.length_cons]
    omega

variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

omit [Mul W] [Div W] [LinearOrder W] in
@[simp] theorem connect_length (o : Option ℕ) (t : Records W) (e : Arc W) :
    (K.connect o t e).length = t.length := by
  unfold K.connect K.attach
  split <;> simp

omit [Mul W] [Div W] [LinearOrder W] in
@[simp] theorem build_length (l : List (Arc W)) (v : List ℕ) (o : Option ℕ) :
    (K.build l v o).length = v.length := by
  induction l using List.reverseRecOn with
  | nil => simp [K.build,K.blank]
  | append_singleton l e ih =>
    unfold K.build at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,connect_length,ih]

namespace P

theorem keys_time (I : KernelIn W) :
    keys.time I ≤ 55*I.1.length+50*I.2.length+20 := by
  unfold keys
  apply le_trans (scan_le _ _ _ _ 49 ?_)
  · apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (map_le _ _ _ 7 ?_) _) _) _)
    · scalar_time; omega
    · intros; scalar_time; omega
  · intros; scalar_time; omega

theorem blank_time (v : List ℕ) :
    (blank (W := W)).time v ≤ 55*v.length+7 := by
  unfold blank
  apply le_trans (map_le _ _ _ 12 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem lookup_time (t : Records W) (i : ℕ) :
    lookup.time (t,i) ≤ 34*t.length+10 := by
  unfold lookup
  apply le_trans (scan_le _ _ _ _ 28 ?_)
  · scalar_time; omega
  · intros; scalar_time; split <;> omega

theorem val_time (t : Records W) (i : ℕ) :
    val.time (t,i) ≤ 34*t.length+12 := by
  unfold val
  have := lookup_time t i
  scalar_time
  omega

theorem attach_time (x : Link W) :
    attach.time x ≤ 145*x.1.length+40 := by
  have h : (map arg.fst update).time x ≤ _ :=
    map_le _ _ x 102 (by intros; unfold update; scalar_time; split <;> omega)
  unfold attach
  scalar_time
  simp only [arg,fst,time_seq,time_atom,WM.Machine.Op.steps] at h
  split <;> omega

theorem data_time (o : Option ℕ) (e : Arc W) :
    data.time (o,e) ≤ 30 := by
  unfold data
  scalar_time
  cases o <;> simp only [Option.elim]
  · omega
  · split <;> omega

theorem connect_time (o : Option ℕ) (t : Records W) (e : Arc W) :
    connect.time (o,t,e) ≤ 213*t.length+160 := by
  have h₁ := lookup_time t (src e.1)
  have h₂ := lookup_time t (dst e.1)
  have h₃ := data_time o e
  have h₄ := attach_time (t,(K.lookup t (src e.1),K.lookup t (dst e.1)),K.data o e)
  unfold connect
  scalar_time
  unfold src dst at *
  dsimp only at h₄
  omega

theorem build_time (l : List (Arc W)) (v : List ℕ) (o : Option ℕ) :
    build.time (l,v,o) ≤ (213*v.length+180)*l.length+55*v.length+20 := by
  unfold build
  apply le_trans (scan_inv _ _ _ _ (213*v.length+174)
    (fun _ t => t.length = v.length) (by simp [K.blank]) ?_)
  · have := blank_time (W := W) v
    scalar_time
    simp only [Nat.add_mul]
    omega
  · intro e _ _ _ t ht
    refine ⟨?_, by simp only [connect_length,ht]⟩
    have := connect_time o t e
    scalar_time
    omega

end P
end WM.Tree
