import WeightedMatching.Tower.Programs

namespace WM.Tower
open Layer Route.Refine Finset Machine Machine.Code
open Route.Patch (only)
noncomputable section
def overhead (G : Model) (h : ℕ) := (h+1)*(14*G.a.θ+250)
def initialCost (G : Model) (N h : ℕ) := h*(G.unitCost*N)+overhead G h
def zeroes (h : ℕ) := List.replicate h (only 0)
variable {G J : Model} {H : SetE} {N f d i v h : ℕ} {e : Arc} {q r : Owners}
  {I : Layer.Index} {vs : List ℕ} {l : List Notice} {rs : Profile} {xs : Stack}

theorem Next.start (hn : Next G J) (t : Layer.Index) (i : ℕ) (vs : List ℕ)
    (l : List Notice) (y : Step) :
    upper ((G.env t,i,vs,G.E.card),l) y=((J.env t,0,vs,J.E.card),y.2) := by
  rw [upper,hn.env,hn.base]

theorem begin_spec (a : Plan N G h) (ht : Current G.toBase G.a.n G.E I)
    (hv : Listing G vs i) (hi : small G N G.E q 0) (hl : Trace G.X G.a.n (only i) l q) :
    let input := ((G.env I,i,vs,G.E.card),l)
    let y := beginAll G.a.g G.a.d h input
    ∃ rs v, Held N G.E G h q 0 y.1 rs v ∧ Changes G.X G.a.n (zeroes h) y.2 rs ∧
      (P.beginAll G.a.g G.a.d h).time input+v ≤ initialCost G N h := by
  induction a generalizing q i l with
  | top hd =>
    refine ⟨[],0,.top hd (hd.empty Subset.rfl hi),.nil,?_⟩
    simp only [P.beginAll,initialCost,overhead,time_pair,time_atom,WM.Machine.Op.steps]; omega
  | @push G J h hb hn _ ih =>
    let input : Opening := ((G.env I,i,vs,G.E.card),l)
    let y := launch G.a.g G.a.d input
    obtain ⟨u,hu,hd,hf,ho,hk⟩ := launch_spec hb ht hv hi hl
    have hu' : small J N J.E (u.s ∘ q) 0 := by
      rw [hn.base]; exact hn.input Subset.rfl hb.cover (Account.output hu hb) (Nat.zero_le _)
    have ht' : Current J.toBase J.a.n J.E I := by rw [hn.base,hn.setup]; exact ht
    obtain ⟨ps,w,hr,he,hp⟩ := ih ht' (hn.listing hv) hu' (l:=y.2)
      (by rw [hn.base,hn.setup]; exact ho)
    rw [hn.base] at hr he
    rw [hn.setup] at he hr
    rw [hn.setup] at hp
    have eq := hn.start I i vs l y
    rw [hn.base] at eq
    have hm := P.begin_time G.a.g G.a.d h input
    have ht'' : beginAll G.a.g G.a.d (h+1) input=
        beside y (beginAll G.a.g G.a.d h ((J.env I,0,vs,G.E.card),y.2)) := by
      rw [beginAll]; exact congrArg (fun b => beside y (beginAll G.a.g G.a.d h b)) eq
    have ha : Held N G.E G (h+1) q 0 (y.1::_) ((u.s ∘ q)::ps) (balance G N q y.1 u+w) :=
      hd ▸ Held.push hb hn hu (Nat.zero_le _) hr
    refine ⟨(u.s ∘ q)::ps,balance G N q y.1 u+w,?_,?_,?_⟩
    · rw [show beginAll G.a.g G.a.d (h+1) ((G.env I,i,vs,G.E.card),l)=_ from ht'']; exact ha
    · rw [show beginAll G.a.g G.a.d (h+1) ((G.env I,i,vs,G.E.card),l)=_ from ht'']
      exact .cons ho he
    · change (P.beginAll G.a.g G.a.d (h+1)).time input+(balance G N q y.1 u+w) ≤ _
      change _ ≤ _ + (P.beginAll G.a.g G.a.d h).time (upper input y)+14*G.a.θ+250 at hm
      rw [show upper input y=_ from eq] at hm
      simp only [initialCost,overhead,hn.setup,hn.fee,hn.base] at hp ⊢
      change (Layer.P.launch G.a.g G.a.d).time input+balance G N q y.1 u ≤ _ at hk
      ring_nf at hp ⊢; omega

theorem delete_spec (a : Held N H G h r d xs rs v) (he : e ∈ H) (hs : H ⊆ G.E)
    (ht : Current G.toBase G.a.n (H.erase e) I)
    (hi : small G N (H.erase e) q (d+lost G.copies r e)) (hl : Trace G.X G.a.n r l q) :
    let input := ((G.env I,xs),e,l)
    let y := deleteAll G.a.g G.a.d h input
    ∃ ps w, Held N (H.erase e) G h q (d+lost G.copies r e) y.1 ps w ∧
      Changes G.X G.a.n rs y.2 ps ∧
      (P.deleteAll G.a.g G.a.d h).time input+w ≤ v+overhead G h := by
  induction a generalizing q l with
  | top hd _ =>
    refine ⟨[],0,.top hd (hd.empty ht.sub hi),.nil,?_⟩
    simp only [P.deleteAll,overhead,time_pair,time_atom,WM.Machine.Op.steps]; omega
  | @push G J h r u d x xs rs v hb hn hx hf _ ih =>
    let input : Task := ((G.env I,x::xs),e,l)
    let y := update G.a.g G.a.d ((G.env I,x),e,l)
    obtain ⟨u',⟨hu,ho,hd,hm⟩,hk⟩ := update_spec hb he ht hx hi hl
    have hm' : Link G (H.erase e) u'.f (d+lost J.copies (u.s ∘ r) e) :=
      by rw [hm]; exact hn.erase hs he hf _
    have hu' := hn.input ht.sub hb.cover (Account.output hu hb) hm'
    obtain ⟨ps,w,hr,hc,hp⟩ := ih (by rw [hn.base]; exact hs) (hn.current ht) hu' (l:=y.2)
      (by rw [hn.base,hn.setup]; exact ho)
    rw [hn.base,hn.setup] at hc
    rw [hn.setup] at hr
    rw [hn.setup] at hp
    have eq : higher input y=((J.env I,xs),e,y.2) := by
      simp only [higher,input,hn.env,List.tail_cons]
    have ht' : deleteAll G.a.g G.a.d (h+1) input=
        beside y (deleteAll G.a.g G.a.d h ((J.env I,xs),e,y.2)) := by
      rw [deleteAll]; exact congrArg (fun b => beside y (deleteAll G.a.g G.a.d h b)) eq
    refine ⟨(u'.s ∘ q)::ps,balance G N q y.1 u'+w,?_,?_,?_⟩
    · rw [show deleteAll G.a.g G.a.d (h+1) ((G.env I,x::xs),e,l)=_ from ht',← hd]
      exact .push hb hn hu hm' hr
    · rw [show deleteAll G.a.g G.a.d (h+1) ((G.env I,x::xs),e,l)=_ from ht']
      exact .cons ho hc
    · have ha := P.delete_time G.a.g G.a.d h input
      change _ ≤ (Layer.P.update G.a.g G.a.d).time ((G.env I,x),e,l)+
        (P.deleteAll G.a.g G.a.d h).time (higher input y)+14*G.a.θ+250 at ha
      rw [eq] at ha
      change (P.deleteAll G.a.g G.a.d (h+1)).time input+_ ≤ _
      change _+balance G N q y.1 u' ≤ _ at hk
      simp only [overhead,hn.setup] at hp ⊢
      ring_nf at hp ⊢; omega

end
end WM.Tower
