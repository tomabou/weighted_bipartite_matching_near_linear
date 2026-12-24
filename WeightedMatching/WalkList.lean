import WeightedMatching.Combinators
/-! A traversal with a fixed external parameter. Both the continuation and
the next cost are exposed by a single equation of the evaluator. -/
namespace WM.Machine.Code
variable {W Γ A B : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {f : Γ × B × A → B}
def traverse (p : Code W f) : Code W (fun u : Γ × B × List A =>
    u.2.2.foldl (fun b a => f (u.1,b,a)) u.2.1) :=
  arg.snd.snd.scan arg.snd.fst ((arg.fst.fst.pair arg.snd).seq p)

theorem traverse_nil (p : Code W f) (x : Γ) (b : B) :
    p.traverse.time (x,b,[]) = 12 := by
  simp only [traverse,time,run,Op.eval_eq,Op.steps,arg,fst,snd,runScan]
theorem traverse_cons (p : Code W f) (x : Γ) (b : B) (a : A) (l : List A) :
    p.traverse.time (x,b,a::l) =
      p.time (x,b,a)+p.traverse.time (x,f (x,b,a),l)+16 := by
  simp only [traverse,time,run,Op.eval_eq,Op.steps,arg,fst,snd,runScan,value]; omega
end WM.Machine.Code
