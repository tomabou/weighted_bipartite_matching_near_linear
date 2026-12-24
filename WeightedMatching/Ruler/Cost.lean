import WeightedMatching.Ruler.Programs

namespace WM.Ruler
open Sizing Route
open Repair (Rule bitsOf logOf base)
noncomputable section
def pending (d : ℕ) (p : Rule) := Panel.price p d d + 1000*(bitsOf p+d+1)
def patch (d : ℕ) (p : Rule) := 4*Panel.changeFee p d d +
  2*(Shard.factor p d d (base p)+(pending d p +9000*(bitsOf p+1)))*logOf p
def stepCost (d k : ℕ) (p : Rule) :=
  patch d p+(pending d p+22*bitsOf p+300)+1500*(bitsOf p+d+1)+14000*(bitsOf p+k+1)
def rate (p : Rule) := 100*(logOf p+1)*base p
def unitCost (d k : ℕ) (p : Rule) :=
  ((patch d p+3000*(bitsOf p+d+1))*rate p+2600*(bitsOf p+1))+
    (stepCost d k p+300)*rate p+300
def charge (D : ℕ) (a : Size) :=
  (depth D+1)*(14*root D a.2+250)+500*(a.1+1)
def fee (D : ℕ) (a : Size) :=
  depth D*unitCost (height D) (digits a.1) (law D a) + charge D a +
    4000*(a.1+1)+(800*D+150*a.2+323014)

variable {D n L N : ℕ} {B : Layer.Base}

theorem charge_eq (h : Wide D n L) (b : Limits B n L N) :
    Tower.charge (bottom h b) (depth D)=charge D (n,L) := rfl

theorem enough (h : Wide D n L) (b : Limits B n L N) :
    Tower.prepare (bottom h b) N (depth D)+(800*D+150*L+14*N+323000) ≤ fee D (n,L)*N := by
  let G := bottom h b
  have he : G.unitCost=unitCost (height D) (digits n) (law D (n,L)) := rfl
  have ho : Tower.overhead G (depth D) ≤ charge D (n,L) := Nat.le_add_right _ _
  have hn := b.pos
  have hc := ho.trans (Nat.le_mul_of_pos_right _ hn)
  have ht := Nat.mul_le_mul_left (2000*(n+1)) (show N+1 ≤ 2*N by omega)
  have hf := Nat.le_mul_of_pos_right (800*D+150*L+323000) hn
  change Tower.prepare G N (depth D)+_ ≤ _
  rw [Tower.prepare,Tower.initialCost,he,fee]
  change _+2000*(n+1)*(N+1)+_ ≤ _
  dsimp only; ring_nf at hc ht hf ⊢; omega

end
end WM.Ruler
