import WeightedMatching.Save.Billing
namespace WM.Save
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route (Verts)
noncomputable section
variable {X : Verts} {n i j v u : ℕ} {c : Cache} {g : Gains} {s : Shelf} {l : Edits}
  {a : Response} {e : Edit} {m : Mass}

theorem work_cons (m : Mass) (e : Edit) (l : Edits) :
    work m (e::l)=work m [e]+work m l := work_append m [e] l

theorem traverse_spec (ha : Legal X n c l) (hr : Rep X n g c a.1) (hw : onList X a.2) :
    let y := l.foldl (doOne n g) a
    Rep X n g (applyEdits c l) y.1 ∧ onList X y.2 ∧
    (∀ v ∈ X, v ∉ y.2 → v ∉ a.2 ∧ tag n y.1 v=tag n a.1 v) ∧
    (∀ m, bill m y.2 + bank n m (applyEdits c l) = bill m a.2+bank n m c+2*work m l) ∧
    P.one.traverse.time ((n,g),a,l)+1700*(n+1)*a.2.length ≤
      1700*(n+1)*(y.2.length+l.length+1) := by
  induction ha generalizing a with
  | nil =>
    refine ⟨hr,hw,fun v _ hv => ⟨hv,rfl⟩,fun _ => by simp [work],?_⟩
    rw [traverse_nil]; simp only [List.foldl_nil,List.length_nil]; ring_nf; omega
  | @cons c e l he _ ih =>
    let b := doOne n g a e
    have hb : Rep X n g (change c e) b.1 := hr.one he a.2
    obtain ⟨hp,hx,hy,hj,hm⟩ := ih hb ((hr.touch_sub he).append hw)
    refine ⟨hp,hx,?_,?_,?_⟩
    · intro v hv hn
      obtain ⟨ho,ht⟩ := hy v hv hn
      obtain ⟨hl,hr'⟩ := not_or.mp (mt List.mem_append.mpr (show v ∉ touch n a.1 e++a.2 from ho))
      exact ⟨hr',ht.trans (hr.tag_same he hv hl a.2)⟩
    · intro m; rw [List.foldl_cons,apply_cons,work_cons]
      have hh := hj m
      rw [show b.2=touch n a.1 e++a.2 from rfl,bill_append] at hh
      have := hr.touch_pay he m
      change bill m (l.foldl (doOne n g) b).2+_ = _
      omega
    · rw [traverse_cons,List.foldl_cons,List.length_cons]
      have := P.one_time n g a e
      rw [show b.2=touch n a.1 e++a.2 from rfl,List.length_append] at hm
      unfold b at hm; ring_nf at hm this ⊢; omega

structure Receipt (X : Verts) (n : ℕ) (g : Gains) (c : Cache) (s : Shelf) (l : Edits)
    (y : Response) : Prop where
  rep : Rep X n g (applyEdits c l) y.1
  sub : onList X y.2
  same : ∀ v ∈ X, v ∉ y.2 → tag n y.1 v=tag n s v
  bill : ∀ m, Save.bill m y.2+bank n m (applyEdits c l)=bank n m c+2*work m l

theorem process_spec (h : Rep X n g c s) (ha : Legal X n c l) :
    let y := process n g s l
    Receipt X n g c s l y ∧
      P.process.time ((n,g),s,l) ≤ 1800*(n+1)*(y.2.length+l.length+1) := by
  obtain ⟨hr,hx,hy,hj,ht⟩ := traverse_spec (a:=(s,[])) ha h (by simp [onList])
  refine ⟨⟨hr,hx,fun v hv hn => (hy v hv hn).2,fun m => by simpa [process] using hj m⟩,?_⟩
  unfold P.process; scalar_time
  simp only [process,List.length_nil] at ht ⊢; ring_nf at ht ⊢; omega

end
end WM.Save
