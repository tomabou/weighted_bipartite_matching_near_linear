import WeightedMatching.Stage.Replay
import WeightedMatching.Cable.Leaf
namespace WM.Stage.Bottom
open Machine Machine.Code Finset
open Layer (Arc SetE key)
open Cable (Scene)
open Wiring (Log)
open Save (Gains)
open Oracle (Arcs Lists)
noncomputable section

abbrev Param := ℕ × ℕ
abbrev State := Param × Gains × Arcs
def erase (e : Arc) (z : Arcs) := z.filter fun a => !decide (key a=key e)
def impl : Impl Param State where
  start := ⟨fun a => ((a.1,a.2.2),a.2.1),(arg.fst.pair arg.snd.snd).pair arg.snd.fst⟩
  wipe := ⟨Prod.snd,arg.snd⟩
  remove := ⟨fun a => ((a.1.1.1,a.1.1.2.1,erase a.2 a.1.1.2.2),a.1.2),
    let x := arg.fst.fst
    let l := x.snd.snd.filter ((arg.snd.fst.fst.binary arg.fst.snd.fst.fst .eqI).unary .negB)
    (x.fst.pair (x.snd.fst.pair l)).pair arg.fst.snd⟩
  add := ⟨fun a => ((a.1.1.1,a.1.1.2.1,a.2::a.1.1.2.2),a.1.2),
    let x := arg.fst.fst
    (x.fst.pair (x.snd.fst.pair (arg.snd.binary x.snd.snd .cons))).pair arg.fst.snd⟩
  raise := ⟨fun a => ((a.1.1.1,Save.addGain a.1.1.1.1 a.1.1.2.1 a.2.1 a.2.2,a.1.1.2.2),a.1.2),
    let x := arg.fst.fst
    let z := (x.fst.fst.pair (x.snd.fst.pair arg.snd)).seq Save.P.addGain
    (x.fst.pair (z.pair x.snd.snd)).pair arg.fst.snd⟩
  ask := ⟨_,Cable.P.bottom⟩

def fees (p : Limits) : Fees :=
  ⟨20,5,120*(p.m+1),700*(p.n+1),53000*(p.n+1)*(p.m+1)^3⟩
def valid (p : Limits) : Inv State := fun E g _ x v =>
  p.allowed E ∧ Lists E x.2.2 ∧ x.1=(p.n,p.d) ∧ x.2.1=g ∧ v=0

variable {p : Limits} {E : SetE} {z : Arcs} {e : Arc}
theorem erased (hk : Atlas.Keyed E) (hz : Lists E z) (he : e ∈ E) :
    Lists (E.erase e) (erase e z) := by
  refine ⟨hz.unique.filter _,?_⟩
  ext a; simp only [erase,List.mem_toFinset,List.mem_filter,hz.mem,Bool.not_eq_true',
    decide_eq_false_iff_not,mem_erase]
  exact ⟨fun ⟨ha,h⟩ => ⟨fun hh => h (congrArg key hh),ha⟩,
    fun ⟨h,ha⟩ => ⟨ha,fun hh => h (hk _ ha _ he hh)⟩⟩
theorem added (hz : Lists E z) (he : e ∉ E) : Lists (insert e E) (e::z) :=
  ⟨List.nodup_cons.mpr ⟨mt hz.mem.mp he,hz.unique⟩,by rw [List.toFinset_cons,hz.exact]⟩
theorem remove_time (x : State) (l : Log) (e : Arc) :
    impl.remove.code.time ((x,l),e) ≤ 120*(x.2.2.length+1) := by
  unfold impl; dsimp only
  have hh := filter_le (arg (W:=ℝ) (Γ:=Store State × Arc)).fst.fst.snd.snd
    ((arg.snd.fst.fst.binary arg.fst.snd.fst.fst .eqI).unary .negB)
    ((x,l),e) 30 (by intros; scalar_time; omega)
  scalar_time; simp only [arg,fst,snd,binary,unary,time_seq,time_atom,WM.Machine.Op.steps] at hh; omega
theorem spec (hw : Cable.room p.bits p.n) (hd : p.d=p.last) :
    Spec p (fees p) p.m impl (p.n,p.d) (valid p) := by
  refine ⟨by positivity,fun h => h.1,fun h _ => h,?_,?_,?_,?_,?_,?_⟩
  · intro E z s hb hz _ g l
    refine ⟨[],0,rfl,Wiring.Safe.empty _ _ _ _,⟨hb,hz,rfl,rfl,rfl⟩,?_⟩
    unfold impl fees; scalar_time; decide
  · intro E g s x v _ l
    refine ⟨[],rfl,Wiring.Safe.empty _ _ _ _,fun j h₁ h₂ => False.elim (by omega),?_⟩
    unfold impl fees; scalar_time; decide
  · intro E g s x v e h he l
    obtain ⟨hb,hx,ha,hg,rfl⟩ := h
    refine ⟨[],0,rfl,Wiring.Safe.empty _ _ _ _,
      ⟨Atlas.Bounded.sub hb (erase_subset ..),erased ((Atlas.Bounded.toRegular hb).keys) hx he,ha,hg,rfl⟩,?_⟩
    have := remove_time x l e; rw [hx.length] at this
    have := Atlas.Bounded.card hb; unfold fees; simp only [List.length_nil]; omega
  · intro E g s x v e h he hb l
    obtain ⟨_,hx,ha,hg,rfl⟩ := h
    refine ⟨[],0,rfl,Wiring.Safe.empty _ _ _ _,⟨hb,added hx he,ha,hg,rfl⟩,?_⟩
    unfold impl fees; scalar_time; simp only [List.length_nil]; omega
  · intro E g s x v i h _ r l
    obtain ⟨hb,hx,ha,hg,rfl⟩ := h
    refine ⟨[],0,rfl,Wiring.Safe.empty _ _ _ _,⟨hb,hx,ha,?_,rfl⟩,?_⟩
    · simp only [impl,ha,hg]
    · have := Save.P.addGain_time p.n x.2.1 i r
      unfold impl fees; scalar_time; simp only [ha,List.length_nil]; omega
  · intro E g s x v h hg
    obtain ⟨hb,hx,ha,he,_⟩ := h
    have hr := Atlas.Bounded.toRegular hb
    have ht := Atlas.Bounded.card hb
    refine ⟨?_,?_⟩
    · simpa only [impl,ha,he] using Cable.bottom_correct hw hd.le hr hx hg ht p.ports s
    · change Cable.P.bottom.time (x.1,x.2.1,x.2.2)+Cable.length (Cable.bottom x.1.1 x.1.2 x.2.1 x.2.2)≤_
      rw [ha,he,Cable.bottom_length]
      have hl := hx.length.le.trans ht
      have hu := (Cable.P.bottom_time hr hx g p.d).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) 3))
      unfold fees; dsimp only; ring_nf at hu ⊢; omega
end
end WM.Stage.Bottom
