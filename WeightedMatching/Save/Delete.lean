import WeightedMatching.Save.Reset

namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE Arc L R)
noncomputable section

def allowance (k : ℕ) := 2*(10*k+2)
structure Advice (B : Base) (k n : ℕ) (F : SetE) (Z Y : Verts) (r q : Owners)
    (c : Cache) (S : Verts) (p : ℕ) (l : Edits) : Prop where
  legal : Legal B.X n c l
  valid : Valid B k F Y q (applyEdits c l)
  length : l.length ≤ 2
  work : ∀ m, Save.work m l ≤ volume m S
  spend : stamp k n (applyEdits c l)+(dirty l).length ≤ stamp k n c + allowance k*p
  quiet : ∀ i, i ∉ dirty l → (lit Z r i ↔ lit Y q i)

def removeAt (i j : ℕ) (a t a' t' : ℝ) :=
  refresh i a t ++ (if i=j then [] else refresh j a' t')
def delete (B : Base) (H : SetE) (r : Owners) (c : Cache) (e : Arc) : Edits :=
  let i := r (L e)
  let j := r (R e)
  let x := cut B (H.erase e) r
  removeAt i j (x i) (c i).2 (x j) (c j).2

variable {B : Base} {H F : SetE} {Z Y : Verts} {k n N i j v : ℕ} {r q : Owners} {e : Arc}
  {a : Slot} {c : Cache} {l : Edits}

theorem delete_ok (b : Ruler.Limits B n k N) (hs : H ⊆ B.E)
    (h : Valid B k H Z r c) (hf : Route.Tally.Fit n (names B.X r)) (he : e ∈ H) :
    Advice B k n (H.erase e) Z Z r r c ∅ 0 (delete B H r c e) := by
  let i := r (L e)
  let j := r (R e)
  have h₀ : Shape B k (H.erase e) Z r c :=
    ⟨fun i => (h.rows i).shrink hs (erase_subset ..),h.sep⟩
  obtain ⟨hu,hv⟩ := B.ends _ (hs he)
  let p := check B (H.erase e) r c i
  have ha : Repaired B k n (H.erase e) Z r c i p :=
    repair b ((erase_subset ..).trans hs) h₀ (hf _ (name r hu))
  have hout : ∀ u, u≠i → u≠j → Tight B (H.erase e) r u (c u) := by
    intro u h1 h2
    rw [Tight,erase_cut hs he r h1 h2]; exact h.tight u
  change Advice B k n (H.erase e) Z Z r r c ∅ 0
    (p ++ if i=j then [] else check B (H.erase e) r c j)
  split
  · next hh =>
    rw [List.append_nil]
    exact ⟨ha.legal,ha.finish (fun u h' => hout u h' (hh ▸ h')),ha.length.trans (by decide),
      fun m => by rw [ha.free]; exact Nat.zero_le _,by simpa using ha.spend,fun _ _ => Iff.rfl⟩
  · next hh =>
    let w := check B (H.erase e) r c j
    have hb : Repaired B k n (H.erase e) Z r (applyEdits c p) j w := by
      have hu' := repair b ((erase_subset ..).trans hs) ha.shape (hf _ (name r hv))
      change Repaired _ _ _ _ _ _ _ j (check _ _ _ _ j) at hu'
      rw [check,ha.same (Ne.symm hh)] at hu'; exact hu'
    have hfin : Valid B k (H.erase e) Z r (applyEdits (applyEdits c p) w) := by
      apply hb.finish
      intro u hj
      by_cases hi : u=i
      · subst u; exact ha.tight
      rw [ha.same hi]; exact hout u hi hj
    change Advice B k n (H.erase e) Z Z r r c ∅ 0 (p++w)
    refine ⟨ha.legal.append hb.legal,by rw [apply_append]; exact hfin,?_,?_,?_,fun _ _ => Iff.rfl⟩
    · rw [List.length_append]; have := ha.length; have := hb.length; omega
    · intro m; rw [work_append,ha.free,hb.free]; exact Nat.zero_le _
    · rw [apply_append,dirty_append,List.length_append]; have := ha.spend; have := hb.spend; omega

theorem Advice.frame (ha : Advice B k n F Z Y r q c S p l) (hi : i ∉ dirty l) :
    (lit Z r i ↔ lit Y q i) ∧ (applyEdits c l i).2=(c i).2 :=
  ⟨ha.quiet _ hi,price_same c hi⟩
end
end WM.Save
