import WeightedMatching.Engine.Loop
import WeightedMatching.Chain.Top

/-! Specialize the verified outer loop to the sixteen dynamic levels.
The same width parameter J is used at every input size. -/
namespace WM.Fast
open Root Chain
noncomputable section

def size (J L : ℕ) : Engine.Size := ⟨n L,bits L,ports J,levels,L,2^L,K J L⟩
def cost (J L : ℕ) := (size J L).total (rate J L)
def cfg (J L r : ℕ) := (size J L).cfg r
abbrev Args := ℕ × ℕ × ListE × ListE
def run (J : ℕ) (i : Args) :=
  Engine.execute levels (system J) (cfg J i.1 i.2.1,data J i.1,i.2.2)

variable {J L : ℕ} {G : Graph} {m : ListE}

theorem places (h : Good J L) (hg : G.m+G.n≤2^L) (hs : Simple G) :
    (size J L).layout G := by
  refine ⟨hs,⟨h.large,rfl,?_,K_pos ..,h.cap⟩,?_,?_,h.room⟩
  · rw [Scale.size_edges]; exact (Nat.le_add_right _ _).trans hg
  · exact (Nat.le_add_left _ _).trans hg
  · change 2*L+1≤Ruler.digits (n L)
    have := h.large; unfold Ruler.digits n; omega

theorem ready (h : Good J L) (hg : G.m+G.n≤2^L) (hs : Simple G) :
    Engine.Ready (size J L) G (rate J L) (system J) (data J L) (holds J L) :=
  ⟨places h hg hs,Nat.succ_pos _,error J L,Nat.cast_le.mpr h.quality,h.spec⟩

theorem complete (h : Good J L) (hg : G.m+G.n≤2^L) (hs : Simple G) (hp : Perfect G m) :
    let i := (cfg J L G.r,data J L,m,G.edges)
    Reduced G (run J (L,G.r,m,G.edges)) ∧
      (Engine.P.execute levels (system J)).time i≤cost J L :=
  (ready h hg hs).complete hp
end
end WM.Fast
