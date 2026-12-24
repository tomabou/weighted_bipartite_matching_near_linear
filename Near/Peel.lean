import Near.PeelCode

/-! A column is read only once. Charge the work of the inner scan to
the exact decrease in the number of remaining edges. -/
namespace WM.Near.Peel
open Machine
noncomputable section

structure Live (i : Start) (l : EList) : Prop where
  small : Trie.Bounded i.1.1 src l
  ready : ∀ e ∈ l, Trie.bucket i.1.1 i.1.2 (dst e) = col (dst e) l

variable {l m : EList} {i : Start} {n : ℕ}

theorem Live.next (h : Live i l) (v : ℕ) : Live i (dropCol v l) := by
  refine ⟨fun _ he => h.small _ (mem_drop.mp he).1,?_⟩
  intro e he
  obtain ⟨he,hv⟩ := mem_drop.mp he
  rw [h.ready e he,col,col,Trie.segment,Trie.segment,dropCol,List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases ha : dst a=dst e
  · simp [ha,hv]
  · simp [ha]

theorem Live.remove {r : Rows} (h : Live i l) (hr : Rep i.1.1 r l) (v : ℕ) :
    Rep i.1.1 (clearCol i.1.1 r (col v l)) (dropCol v l) :=
  cleared (hr.perm (partition l v).symm) (fun _ he => h.small _ (mem_col.mp he).1)

theorem output_perm {e : EdgeR} {z w : List Ends} (he : e ∈ m)
    (hp : w.Perm ((m.erase e).map ends ++ ends e :: z)) :
    w.Perm (m.map ends ++ z) := by
  refine hp.trans (List.perm_middle.trans ?_)
  have hh := ((List.perm_cons_erase he).map ends).symm.append_right z
  exact hh

def fee (n k : ℕ) := 700*(n+1)*k

/-- The scan uses the input list as a counter only. An idle iteration
does not consult any column. -/
theorem loop (fuel : EList) (s : State)
    (hl : Live i l) (ha : Alone l m) (hr : Rep i.1.1 s.1 l)
    (hf : m.length ≤ fuel.length) :
    ((fuel.foldl (fun s _ => tick i.1.1 i.1.2 s) s).2).Perm (m.map ends ++ s.2) ∧
    (runScan (fun z a => P.body.run (i,z,a)) fuel s).time ≤
      fee i.1.1 (l.length + fuel.length) + 1 := by
  induction fuel generalizing s l m with
  | nil =>
    have hm : m=[] := List.length_eq_zero_iff.mp (by simpa using hf)
    simp [hm,runScan]
  | cons a f ih =>
    simp only [List.foldl_cons,runScan,Code.value,List.length_cons]
    cases he : Trie.summary s.1.2 with
    | none =>
      have hm := hr.finished hl.small ha he
      have ht : tick i.1.1 i.1.2 s = s := by rw [tick,he]; rfl
      rw [ht]
      obtain ⟨hp,hc⟩ := ih s hl ha hr (by simp [hm])
      have := P.body_idle i s a he
      refine ⟨hp,?_⟩
      unfold fee at *
      rw [← Nat.add_assoc,Nat.mul_succ]
      omega
    | some p =>
      obtain ⟨e,hm,hs,rfl⟩ := hr.forced ha he
      have hb := hl.ready e (ha.sub hm)
      have ht : tick i.1.1 i.1.2 s =
          (clearCol i.1.1 s.1 (col (dst e) l), ends e :: s.2) := by
        rw [tick,he]; simp only [Option.elim,ends,hb]
      have hn : (m.erase e).length ≤ f.length := by
        rw [List.length_erase_of_mem hm]
        rw [List.length_cons] at hf; omega
      have hs' := hl.remove hr (dst e)
      rw [ht]
      obtain ⟨hp,hc⟩ := ih (clearCol i.1.1 s.1 (col (dst e) l),ends e :: s.2)
        (hl.next (dst e)) (ha.smaller hm hs) hs' hn
      refine ⟨output_perm hm hp,?_⟩
      have hu := P.body_active i s a he
      change (P.body.run (i,s,a)).time ≤
        700*(i.1.1+1)*(Trie.bucket i.1.1 i.1.2 (dst e)).length + 400*(i.1.1+1) at hu
      rw [hb] at hu
      have ht' := (partition l (dst e)).length_eq
      rw [List.length_append] at ht'
      unfold fee at hc ⊢
      rw [← ht']
      simp only [Nat.mul_add,Nat.mul_one] at hc hu ⊢
      omega

def bill (n s : ℕ) := 4000*(n+1)*(s+1)

theorem spec (hs : Trie.Bounded n src l) (hd : Trie.Bounded n dst l) (ha : Alone l m) :
    (solve n l).Perm (m.map ends) ∧ P.solve.time (n,l) ≤ bill n l.length := by
  let i : Start := ((n,Trie.group n dst l),l)
  have hi : Live i l := ⟨hs,fun _ he => Trie.bucket_group hd (hd _ he)⟩
  obtain ⟨hp,hc⟩ := loop l (load n l,[]) hi ha (loaded hs) ha.toMatching.length_le_edges
  refine ⟨by simpa only [List.append_nil] using hp,?_⟩
  have h₁ := P.passes_time i
  have h₂ := P.load_time n l
  have h₃ := P.bags_time n l
  unfold P.solve
  scalar_time
  dsimp only [i,fee] at h₁ hc
  unfold bill
  ring_nf at h₁ h₂ h₃ hc ⊢
  omega

end
end WM.Near.Peel
