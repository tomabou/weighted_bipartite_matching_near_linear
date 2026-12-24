import Near.Proof.Labels

namespace WM.Bits.NearProof
open Label (zero)

/-- One abstract evaluation of a scan/loop. The invariant grows by
taking the componentwise maximum until it is preserved by the body. -/
private partial def repeatBody (run : Label → Flow Label) (k : Key)
    (stateful scan : Bool) (h x d acc : Label) : Flow Label := do
  let a := if stateful then acc.l else acc
  let ctx ← pair h (← if scan then pair a d else pure a)
  let b ← if stateful then pair ctx acc.r else pure ctx
  let out ← run b
  let next ← if scan then pure out else if stateful then pair out.l.l out.r else pure out.l
  let larger ← union acc next
  if acc.id != larger.id then return ← repeatBody run k stateful scan h x d larger
  if scan then
    let grades := if stateful then #[x,d,a,acc.r] else #[x,d,a]
    return ← save k acc grades #[(h,d),(h,a),(b,acc)]
  let exit := if stateful then out.l.r else out.r
  let sum ← pair a exit
  let y ← if stateful then pair sum acc.r else pure sum
  let grades := if stateful then #[x,a,exit,d,acc.r] else #[x,a,exit,d]
  return ← save k y grades #[(h,d),(h,a),(b,y)]

partial def infer (g : Graph) (i : Nat) (x : Label) (start : Bool := false) : Flow Label := do
  let k := (i,x.id)
  let n := g[i]!
  if n.op == "given" then
    let j := n.givenId
    let u ← union x ((← get).actual.getD j Label.zero)
    modify fun s => {s with actual := s.actual.insert j u}
    return (← get).sites[i]!.result
  if !start && n.shared then return ← demand i x
  if let some p := (← get).localCache[k]? then return p.result
  let sub (j : Nat) (y : Label) := infer g n.args[j]! y false
  let stay (a : Label) := save k a #[x]
  let arith (a : Label) := save k a #[x,a]
  match n.op with
  | "named" | "cast" | "mcast" | "call" =>
    let a ← sub 0 x
    save k a #[x,a] #[(x,a)]
  | "family" =>
    let a ← sub 0 x
    let b ← sub 1 x
    let y ← union a b
    save k y #[] #[(x,y),(x,y)]
  | "@zero" | "@one" | "@zeroI" | "@oneI" | "@nil" | "@empty" | "@none" | "@flag"
  | "@le" | "@leI" | "@eqI" | "@andB" | "@orB" | "@negB" | "@present"
  | "nat" | "constant" => stay zero
  | "@pass" | "@head?" | "@tail" | "@some" => stay x
  | "@left" | "@divI" => stay x.l
  | "@right" => stay x.r
  | "@plus" | "@minus" | "@plusI" | "@minusI" | "@cons" | "@getD" => arith (← union x.l x.r)
  | "@mulI" | "@times" => arith (x.l.product x.r)
  | "@quotient" => arith (← union x.l x.r.incr)
  | "powI" | "powW" => arith x.incr
  | "@parts" => stay (← pair x (← pair x x))
  | "@node" => arith (← union x.l (← union x.r.l x.r.r))
  | "inl" | "inr" | "mpure" | "mleft" | "mright" =>
    let u ← match n.op with
      | "mpure" => pure x.l
      | "mleft" => pair x.l x.r.l
      | "mright" => pair x.l x.r.r
      | _ => pure x
    let a ← sub 0 u
    let y ← match n.op with
      | "inl" => pair a zero
      | "inr" => pair zero a
      | "mpure" => pair a x.r
      | "mleft" => pair a.l (← pair a.r x.r.r)
      | _ => pair a.l (← pair x.r.l a.r)
    save k y #[x,a] #[(u,a)]
  | "pair" | "seq" | "mseq" | "mbind" =>
    let a ← sub 0 x
    let u ← match n.op with
      | "pair" => pure x
      | "mbind" => pair (← pair x.l a.l) a.r
      | _ => pure a
    let b ← sub 1 u
    let y ← if n.op=="pair" then pair a b else pure b
    save k y #[x,a,b] #[(x,a),(u,b)]
  | "mread" => stay (← pair x.r x.r)
  | "mwrite" =>
    let o ← union x.r x.l.r
    save k (← pair zero o) #[x,o]
  | "branch" | "caseOpt" | "caseSum" | "mbranch" | "mcaseOpt" | "mcaseSum" =>
    let stateful := n.op.startsWith "m"
    let h := if stateful then x.l else x
    let a ← sub 0 h
    let extend (v : Label) := do
      let z ← pair h v
      if stateful then pair z x.r else pure z
    let u ← if n.op.endsWith "Sum" then extend a.l else pure x
    let v ← if n.op.endsWith "Sum" then extend a.r
      else if n.op.endsWith "Opt" then extend a else pure x
    let y ← union (← sub 1 u) (← sub 2 v)
    save k y #[x,a,y] #[(h,a),(u,y),(v,y)]
  | "scan" | "mscan" | "loop" | "mloop" =>
    let stateful := n.op.startsWith "m"
    let h := if stateful then x.l else x
    let d ← sub 0 h
    let z ← sub 1 h
    let acc ← if stateful then pair z x.r else pure z
    repeatBody (sub 2) k stateful (n.op.endsWith "scan") h x d acc
  | _ => panic! s!"Unknown instruction {n.op}"

partial def solve (g : Graph) : Flow Unit := do
  if (← get).active.isEmpty then
    let more := (← get).pending
    if more.isEmpty then return
    modify fun s => {s with active := more.reverse,pending := []}
  let i := (← get).active.head!
  modify fun s => {s with active := s.active.tail!,current := i,localCache := {}, rounds := s.rounds+1}
  let x := (← get).sites[i]!.input
  let y ← infer g i x true
  let old := (← get).sites[i]!
  let result ← union old.result y
  let fresh := {old with result,scheduled := false}
  modify fun s => {s with sites := s.sites.insert i fresh}
  if result.id != old.result.id then
    for j in old.readers do schedule j
  if fresh.input.id != x.id then schedule i
  solve g

def analyze (g : Graph) (roots : Array Nat) (inputs : Array Label)
    (params : Array (Label × Label)) : Flow Unit := do
  for n in g, i in [:g.size] do
    if n.op == "given" then
      let (x,y) := params[n.givenId]!
      modify fun s => {s with sites := s.sites.insert i {input:=x,result:=y}}
  for i in roots, x in inputs do
    modify fun s => {s with sites := s.sites.insert i {input:=x}}
    schedule i
  solve g

end WM.Bits.NearProof
