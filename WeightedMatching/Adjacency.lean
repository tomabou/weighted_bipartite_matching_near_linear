import WeightedMatching.Main
import WeightedMatching.FlatPay

/-!
# Corollary for adjacency lists (§1)

A row is present for each vertex, including isolated ones. Each record
contains both endpoints. The left rows give the canonical edge-list
order. The right rows contain the same records, possibly permuted.
Only the multiplicities and dimensions matter for the conversion.
-/
namespace WM.Adjacency
open Machine Machine.Code
noncomputable section

abbrev Side := List (Edges ℝ)
abbrev Rows := Side × Side

def linear (a : Rows) : Input ℝ := ((a.1.length,a.2.length),a.1.flatten)

structure Presents (a : Rows) (G : Instance ℝ) : Prop where
  input : linear a = G.input
  copies : a.2.flatten.Perm G.edges

def collect : Code ℝ (fun z : Side => z.flatten) :=
  (arg.flatMap arg.snd).castFun (fun _ => by simp)

/-- Scan both sides, retaining one copy of each edge. -/
def read : Code ℝ linear :=
  (arg.fst.len.pair arg.snd.len).pair ((arg.snd.seq collect).pair (arg.fst.seq collect)).snd

variable {f : FullFn Work}
def runWith (p : Cmd ℝ f) := (Cmd.pure read).seq p
def solve := runWith program

theorem collect_time (a : Side) :
    collect.time a ≤ 53*a.length + 38*a.flatten.length + 7 := by
  rw [collect,time_castFun]
  apply le_trans (flatMap_pay arg arg.snd a 3 0 (by intros; scalar_time; omega))
  simp only [arg,time_atom,Op.steps]
  rw [show a.flatMap (fun v => v) = a.flatten by simp]
  omega

theorem read_time {G : Instance ℝ} {a : Rows} (h : Presents a G) :
    read.time a ≤ 68*G.n + 76*G.m + 40 := by
  have ha := collect_time a.1
  have hb := collect_time a.2
  have hl' := len_le (W:=ℝ) arg.fst a
  have hr' := len_le (W:=ℝ) arg.snd a
  have ⟨⟨he,hf⟩,hg⟩ : (a.1.length=G.l ∧ a.2.length=G.r) ∧ a.1.flatten=G.edges := by
    simpa only [linear,Instance.input,Prod.mk.injEq] using h.input
  rw [hg] at ha
  have := h.copies.length_eq
  simp only [read,time_pair,snd,fst,arg,time_seq,time_atom,Op.steps] at hl' hr' ⊢
  unfold Instance.n Instance.m
  omega

theorem evaluated (p : Cmd ℝ f) (a : Rows) (s : Work) :
    (runWith p).observe a s =
      let r := p.observe (linear a) s
      ⟨r.val, read.time a+1+r.time+3⟩ := by
  simp only [runWith,Cmd.observe,Cmd.run,Code.value,Code.time]

private theorem convert (p : Cmd ℝ f) {B : ℕ} (h : Solves p (fun n m => B*rate n m))
    (hi : ∀ (G : Instance ℝ) (s t : Work), p.observe G.input s = p.observe G.input t) :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : Rows) (G : Instance ℝ), Presents a G →
      ∃! r : Run (Answers ℝ), (∀ s : Work, (runWith p).observe a s=r) ∧
        CorrectAnswers G r.val ∧ r.time ≤ C*(1+G.n+G.m*Nat.sqrt G.n) := by
  refine ⟨B+200,by omega,fun a G ha => ?_⟩
  obtain ⟨r,⟨he,hc,ht⟩,_⟩ := h G default
  subst r
  let q := p.observe G.input (default : Work)
  let out : Run (Answers ℝ) := ⟨q.val,read.time a+1+q.time+3⟩
  have hu (s : Work) : (runWith p).observe a s=out := by
    rw [evaluated,ha.input,hi G s default]
  refine ⟨out,⟨hu,hc,?_⟩,fun _ hr => (hr.1 default).symm.trans (hu default)⟩
  have hm := (m_rate G).trans (rate_le _ _)
  have hb := read_time ha
  have ht' : q.time ≤ B*(1+G.m*Nat.sqrt G.n) := ht.trans (Nat.mul_le_mul_left _ (rate_le _ _))
  change read.time a+1+q.time+3 ≤ _
  ring_nf at ht' ⊢
  omega

theorem adjacency_lists :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : Rows) (G : Instance ℝ), Presents a G →
      ∃! r : Run (Answers ℝ), (∀ s : Work, solve.observe a s=r) ∧
        CorrectAnswers G r.val ∧ r.time ≤ C*(1+G.n+G.m*Nat.sqrt G.n) := by
  obtain ⟨_,_,h⟩ := program_spec
  exact convert program h scratch_independent

end
end WM.Adjacency
