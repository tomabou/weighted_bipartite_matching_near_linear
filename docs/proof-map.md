# From the paper to Lean

[English paper](../paper/main.pdf) · [Main theorem](../BinaryNear/Main.lean#L312) · [Verification guide](../verification/near/README.md) · [Index for offline reading](../NearProofIndex.html)

The starting point for reading the result without the library conventions is [`Interface.edge_list`](../Tests/Interface.lean#L70). The fully quantified theorem is [`WM.weighted_bipartite_matching_strong`](../BinaryNear/Main.lean#L312). The tables link mathematical arguments to proof locations. A row can refer to several lemmas or a stronger invariant used internally.

## Results in the manuscript

| Paper | What to check | Formal entry points |
|---|---|---|
| Theorem 1 | One program and one constant before all real inputs. Rational answers and one common trace. | [`sharper_for_plan`](../BinaryNear/Main.lean#L260), [integrated theorem](../BinaryNear/Main.lean#L312), [`rational_run`](../Tests/Interface.lean#L162) |
| Section 2 | Permitted arithmetic, loops and individual cell accesses. | [Pure code](../WeightedMatching/Code.lean), [stateful code](../WeightedMatching/RAM/Code.lean), [observations](../BitBound/Trace.lean) |
| Theorem 2 | Compose the initial filter, all binary calls and extraction. | [Rounds](../BinaryNear/Rounds.lean), [cost of the implementation](../BinaryNear/Process.lean#L93) |
| Lemma 3 | Enumerate residues and isolate one member of a small set. | [`single`](../BinaryNear/Buckets.lean#L71), [prime count](../Near/Primes.lean) |
| Lemma 4 | Keep a separating price on the final survivors for each test. | [`retained_witness`](../BinaryNear/Trials.lean#L89), [`trials_spec`](../BinaryNear/Trials.lean#L127), [separation](../BinaryNear/Sparse.lean) |
| Lemma 5 | Bound the number of edges and charge successful unions. | [`Separates.sparse`](../BinaryNear/Sparse.lean#L253), [`merge_spec`](../BinaryNear/Merge.lean#L177), [`single_round`](../BinaryNear/Rounds.lean#L24) |
| Theorem 6 | Start without a supplied matching and obtain tightness on every surviving edge. | [Seed](../Near/Seed.lean), [`exit`](../BinaryNear/Tight.lean#L19), [`P.certified`](../BinaryNear/Reduce.lean#L26), [`Branches.filtering`](../Tests/Branches.lean#L17) |
| Lemma 7 | General stage recurrence, including changes of gain, edge edits, queries and amortized rebuilding. | [Growth](../WeightedMatching/Growth), [Chain](../WeightedMatching/Chain), [plan](../Near/Family.lean), [size test](../Near/Test.lean), [accounting](../Near/Account.lean) |
| Proposition 8 | Choose a branch based on size and prove the power bound at every size. | [Elementary method](../BinaryNear/Quick.lean#L46), [dispatch](../BinaryNear/Dispatch.lean), [`uniform`](../BinaryNear/Time.lean#L34) |
| Corollary 9 | Separate input length and the number of distinct pairs. | [`BySupport.uniform`](../Tests/Support.lean#L156), [`both_scales`](../Tests/Support.lean#L216) |
| Lemma 10 | Bound rational magnitudes and shared denominators at each operation. | [Window](../BitBound/Window.lean), [arithmetic](../BitBound/Arithmetic.lean) |
| Lemma 11 | Fixed ranks for arbitrary depth. | [Forest](../Near/Grades.lean), [stages](../Near/StageGrades.lean), [`certified`](../BinaryNear/Certified.lean#L29) |
| End of Section 6 | Eliminate scratch dependence, reduce fractions and lift the two powers using $4k\ge12$. | [Invariance](../Near/Trace/Invariance.lean), [`trace_bits` and `lift_power`](../BinaryNear/Main.lean#L224) |

The formal argument for Lemmas 4–5 uses the impossibility of connecting the endpoints of a separated edge by a short alternate path. No explicit contracted graph or search for a short cycle is charged to the program. The graph in the paper is a proof device.

## Following the program

1. [`binaryProgram`](../BinaryNear/Time.lean#L55) instantiates [`Near.P.both`](../Near/Driver.lean) with the [branching solver](../BinaryNear/Dispatch.lean).
2. [Free](../Near/Free.lean) builds two mirrored copies of the incident vertices and reduces parallel edges. [Adjust](../Near/Adjust.lean) changes the objective for the perfect case.
3. [Test](../Near/Test.lean) proves the gate succeeds eventually. Smaller sizes also have a certified [elementary algorithm](../BinaryNear/Quick.lean).
4. On acceptance [Process](../BinaryNear/Process.lean) calls [Reduce](../BinaryNear/Reduce.lean) with original and binary costs. [TrialCode](../BinaryNear/TrialCode.lean) pays for copies, residue tests and trie operations. [UnionCode](../BinaryNear/UnionCode.lean) accounts for every component search and merge.
5. [PeelCode](../Near/PeelCode.lean) maintains singleton rows and scans each deleted column. [Restore](../Near/Restore.lean) recovers original records.

## Scope of the auxiliary results

The [alternative theorem](../Near/Main.lean#L61) uses reciprocal primes and is discussed in Appendix E of the [Japanese notes](near-linear.ja.pdf). Its proof is separate from Theorem 1. The two constructions share the fixed-depth analysis and several implementation modules. The [earlier proof](../BitBound/Main.lean) and its [original article](https://hexagonmath.org/2612.05948v2) explain the dynamic routines used as local results in Section 4.

The test files give corollaries and reproducibility checks. The main theorem does not import them. For the exact logical dependencies consult [binary-dependencies.tsv](../verification/near/binary-dependencies.tsv) and the [audit](../verification/near/binary-audit.txt).
