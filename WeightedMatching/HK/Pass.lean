import WeightedMatching.HK.Retreat
import WeightedMatching.HK.Time

/-! The same loop performs the bounded-height pass and the final pass.
A single unit of the analytical potential pays for 800 machine steps. -/
namespace WM.HK
open Machine Machine.Code

variable {W : Type}

abbrev Pass (W : Type) := Config × ℕ × Control W

def search (x : Config) (n : ℕ) (c : Control W) (s : RAM W) : Result W :=
  effLoop (fun _ : Config => n) (fun _ => c)
    (fun a t => tick a.1 a.2 t) x s

namespace P
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def body : Cmd W (fun (x : Pass W × Control W) s => HK.tick x.1.1 x.2 s) :=
  Cmd.onInput (arg.fst.fst.pair arg.snd) tick

def search : Cmd W (fun (x : Pass W) s => HK.search x.1 x.2.1 x.2.2 s) :=
  .loop (n := fun x : Pass W => x.2.1) (z := fun x => x.2.2) arg.snd.fst arg.snd.snd body

theorem body_time (x : Pass W) (c : Control W) (s : RAM W) :
    14+body.time (x,c) s ≤ 800*fee x.1.2.length x.1.1 c (HK.tick x.1 c s).1 := by
  have ht := tick_time x.1 c s
  have := fee_pos x.1.2.length x.1.1 c (HK.tick x.1 c s).1
  unfold body
  cell_time
  omega

variable {G : Instance W} {m : Mode} {c : Control W} {s : RAM W}

def Reserve (G : Instance W) (m : Mode) (d : Control W) (s : RAM W) (n k : ℕ) :=
  Phase G m d s ∧ potential G m d s ≤ n ∧ 800*potential G m d s ≤ k

theorem search_spec (hm : Allowed m) (hc : Phase G m c s) (n : ℕ)
    (hn : potential G m c s ≤ n) :
    (∃ us t, HK.search (config G m) n c s = (.inr us,t) ∧ Ended G m us t) ∧
    search.time (config G m,n,c) s ≤ 800*n+17 := by
  let x : Pass W := (config G m,n,c)
  have hi : Reserve G m c s n (800*n) := ⟨hc,hn,Nat.mul_le_mul_left _ hn⟩
  have hloop := Cmd.loop_spec (arg.snd.fst (Γ := Pass W)) arg.snd.snd body x s
    (Reserve G m) (Ended G m) (800*n) hi
  suffices hh :
      ∀ (a : Control W) (t : RAM W) (n' k : ℕ), Reserve G m a t n' k →
        let r := HK.tick (config G m) a t
        let w := 14+body.time (x,a) t
        0 < n' ∧ w ≤ k ∧
        (∀ b, r.1 = .inl b → Reserve G m b r.2 (n'-1) (k-w)) ∧
        (∀ b, r.1 = .inr b → Ended G m b r.2) by
    obtain ⟨hr,ht⟩ := hloop hh
    refine ⟨hr,ht.trans ?_⟩
    scalar_time
    omega
  intro a t n' k h
  obtain ⟨hph,hp,hk⟩ := h
  have ht := tick_ok hm hph
  have hw : 14+body.time (x,a) t ≤
      800*fee G.l m a (HK.tick (config G m) a t).1 := by
    simpa only [x, config,List.length_range] using body_time x a t
  dsimp only
  unfold Transition at ht
  cases he : HK.tick (config G m) a t with
  | mk b z =>
    rw [he] at ht hw
    cases b with
    | inl b =>
      simp only [Sum.elim] at ht
      have hf := fee_pos G.l m a (.inl b)
      obtain ⟨hb,hb'⟩ := ht
      dsimp only at hw
      refine ⟨by omega,by omega,?_,by simp⟩
      intro d hd
      rw [← Sum.inl.inj hd]
      dsimp only
      exact ⟨hb,by omega,by omega⟩
    | inr us =>
      simp only [Sum.elim] at ht
      simp only [fee,Sum.elim] at hw
      obtain ⟨hb,hb'⟩ := ht
      exact ⟨by omega,by omega,by simp,fun b hd => (Sum.inr.inj hd) ▸ hb⟩

end P
end WM.HK
