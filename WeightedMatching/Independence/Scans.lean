import WeightedMatching.RAM.Read

/-! Comparing two executions. These are purely relational lemmas, used
to show that observable answers and running times are independent of the
initial values of untouched cells. -/
namespace WM.Machine
variable {σ Γ A B : Type}

theorem scan_equiv (body : B → A → Run B) (R : B → B → Prop) {l : List A} {x y : B}
    (hi : R x y)
    (hs : ∀ a ∈ l, ∀ x y, R x y →
      (body x a).time = (body y a).time ∧ R (body x a).val (body y a).val) :
    (runScan body l x).time = (runScan body l y).time ∧
      R (runScan body l x).val (runScan body l y).val := by
  induction l generalizing x y with
  | nil => exact ⟨rfl,hi⟩
  | cons a l ih =>
    obtain ⟨h,h'⟩ := hs a List.mem_cons_self x y hi
    obtain ⟨b,b'⟩ := ih h' (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    exact ⟨by simp only [runScan,h,b],b'⟩

namespace Cmd
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {l : Γ → List A} {z : Γ → B} {s t : σ}

theorem scan_eq {d : Effect σ (Γ × B × A) B}
    (ls : Code W l) (init : Code W z) (body : Cmd W d) (x : Γ) (R : σ → σ → Prop)
    (hi : R s t)
    (hs : ∀ a ∈ l x, ∀ b s t, R s t →
       body.time (x,b,a) s = body.time (x,b,a) t ∧
       (d (x,b,a) s).1 = (d (x,b,a) t).1 ∧ R (d (x,b,a) s).2 (d (x,b,a) t).2) :
    (scan ls init body).time x s = (scan ls init body).time x t ∧
      (effScan l z d x s).1 = (effScan l z d x t).1 ∧
      R (effScan l z d x s).2 (effScan l z d x t).2 := by
  rw [← value (scan ls init body) x s,← value (scan ls init body) x t]
  simp only [time,run,Code.value]
  let f (v : B × σ) (a : A) : Run (B × σ) :=
    ⟨(body.run (x,v.1,a) v.2).val,(body.run (x,v.1,a) v.2).time+3⟩
  have h := scan_equiv f (fun a b : B × σ => a.1=b.1 ∧ R a.2 b.2)
    (x:=(z x,s)) (y:=(z x,t)) (l:=l x) ⟨rfl,hi⟩
  suffices hh : (runScan f (l x) (z x,s)).time = (runScan f (l x) (z x,t)).time ∧
      (runScan f (l x) (z x,s)).val.1 = (runScan f (l x) (z x,t)).val.1 ∧
      R (runScan f (l x) (z x,s)).val.2 (runScan f (l x) (z x,t)).val.2 from
    ⟨congrArg (fun n => (ls.run x).time + (init.run x).time + n + 2) hh.1,hh.2⟩
  apply h
  rintro a ha ⟨b,u⟩ ⟨c,v⟩ ⟨rfl,h⟩
  obtain ⟨hh,h'⟩ := hs a ha b u v h
  simp only [f,value]
  exact ⟨congrArg (·+3) hh,h'⟩

theorem each_time_eq {d : Effect σ (Γ × A) B} (ls : Code W l) (body : Cmd W d)
    (x : Γ) (R : σ → σ → Prop) (hi : R s t)
    (hs : ∀ a ∈ l x, ∀ s t, R s t →
      body.time (x,a) s = body.time (x,a) t ∧ R (d (x,a) s).2 (d (x,a) t).2) :
    (each ls body).time x s = (each ls body).time x t := by
  rw [each,time_changeFun,time_changeFun]
  refine (scan_eq _ _ _ x R hi ?_).1
  intro a ha b u v h
  have := hs a ha u v h
  simp only [time_seq,time_pure,this.1]
  exact ⟨rfl,trivial,this.2⟩

theorem each_const {d : Effect σ (Γ × A) B} (ls : Code W l) (body : Cmd W d)
    (x : Γ) (s t : σ)
    (hs : ∀ a ∈ l x, ∀ s t, body.time (x,a) s = body.time (x,a) t) :
    (each ls body).time x s = (each ls body).time x t :=
  each_time_eq ls body x (fun _ _ => True) trivial (fun _ ha _ _ _ => ⟨hs _ ha _ _,trivial⟩)

theorem scan_then {d : Effect σ (Γ × B × A) B} {g : B → B}
    (ls : Code W l) (init : Code W z) (body : Cmd W d) (endp : Code W g) (x : Γ)
    (hs : ∀ a ∈ l x, ∀ b,
       body.time (x,b,a) s = body.time (x,b,a) t ∧ (d (x,b,a) s).1 = (d (x,b,a) t).1 ∧
        (d (x,b,a) s).2=s ∧ (d (x,b,a) t).2=t) :
    ((scan ls init body).seq (.pure endp)).time x s =
      ((scan ls init body).seq (.pure endp)).time x t := by
  have hh := scan_eq ls init body x (fun u v => u=s ∧ v=t) (s:=s) (t:=t) ⟨rfl,rfl⟩
    (fun a ha b u v h => by obtain ⟨rfl,rfl⟩ := h; exact hs a ha b)
  simp only [time_seq, time_pure,hh.1,hh.2.1]

theorem readMap_eq {b : Reading σ (Γ × A) B}
    (ls : Code W l) (body : Cmd W (reading b)) (x : Γ)
    (h : ∀ a ∈ l x, b (x,a) s = b (x,a) t ∧ body.time (x,a) s = body.time (x,a) t) :
    (readMap ls body).time x s = (readMap ls body).time x t := by
  rw [readMap,time_changeFun,time_changeFun]
  apply scan_then
  intro a ha y
  obtain ⟨he,ht⟩ := h a ha
  simp only [time_bind,time_onInput,time_pure,reading,he,ht]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem readFilter_eq {b : Reading σ (Γ × A) Bool}
    (ls : Code W l) (body : Cmd W (reading b)) (x : Γ)
    (h : ∀ a ∈ l x, b (x,a) s = b (x,a) t ∧ body.time (x,a) s = body.time (x,a) t) :
    (readFilter ls body).time x s = (readFilter ls body).time x t := by
  rw [readFilter,time_changeFun,time_changeFun]
  apply scan_then
  intro a ha y
  obtain ⟨he,ht⟩ := h a ha
  simp only [time_bind,time_onInput,time_pure,reading,he,ht]
  exact ⟨trivial,trivial,trivial,trivial⟩

end Cmd
end WM.Machine
