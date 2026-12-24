# Verifying the near-linear matching theorem

[Paper](../../paper/main.pdf) · [LaTeX](../../paper/main.tex) · [Integrated theorem](../../BinaryNear/Main.lean#L312) · [Program](../../BinaryNear/Time.lean#L55) · [Recorded audit](binary-audit.txt) · [日本語](README.ja.md)

The paper's main result is [`WM.weighted_bipartite_matching_strong`](../../BinaryNear/Main.lean#L312). **Run `bash verify-binary.sh` to check it.** The name `verify-near.sh` refers to a second construction that uses reciprocal primes. The [parent directory](../README.md) records the earlier $O(1+m\sqrt n)$ result.

## Reproduce the check

Use Bash, Git and [elan](https://github.com/leanprover/elan) from the repository root. The [toolchain](../../lean-toolchain) pins Lean 4.24.0, and the [Lake manifest](../../lake-manifest.json) pins the dependencies. The first build needs network access to obtain missing packages. The cache step downloads prebuilt mathlib dependencies and may be skipped if they are already available. Python 3.9 or later suffices for the auxiliary checks.

~~~sh
bash scripts/cache.sh
bash verify-binary.sh
~~~

The [script](../../verify-binary.sh) stops on failure. It builds `BinaryNear` and checks the type and axiom reports in [BinaryAudit](../../Tests/BinaryAudit.lean), three files of corollaries and the kernel replay. A successful reference run ends with the following line from [binary-kernel.txt](binary-kernel.txt).

~~~text
Kernel replay passed for WM.weighted_bipartite_matching_strong. Axioms #[propext, Classical.choice, Quot.sound]
~~~

For a quick reading of the theorem after the build, use `lake env lean Tests/BinaryAudit.lean`. The optional checks below serve different purposes.

| Command in the repository root | Purpose |
|---|---|
| `sha256sum --check --quiet SHA256SUMS` | Compare the distributed files with the release inventory before regenerating any files. |
| `sha256sum --check --quiet PROOF-SHA256SUMS` | Check the [proof sources, toolchain and verification scripts](../../PROOF-SHA256SUMS). |
| `python3 scripts/verify-versions.py` | Compare installed Lean and the tracked Git checkouts of dependencies with the pinned versions after fetching them. |
| [`bash verify-near.sh`](../../verify-near.sh) | Build and replay the alternative two-pass construction. |
| [`bash verify-examples.sh`](../../verify-examples.sh) | Run the rational instances and a separate Python check of binary isolation. |

## Read the quantified statement

For each real $\varepsilon>0$ the theorem chooses a plan $t$ with integer $k\ge3$ and a positive integer $C$ **before** it quantifies over inputs. The same [`binaryProgram t`](../../BinaryNear/Time.lean#L55) works for all graph sizes and weight magnitudes. The run is unique as an observed pair of answers and operation count. Distinct optimal matchings may tie. All initial scratch states give the same observed run and the same ordered scalar trace. The theorem makes no claim of equality of the final scratch states.

[`Interface.edge_list`](../../Tests/Interface.lean#L70) restates the conclusion using elementary list predicates and the value and time returned by `Cmd.run`. It assumes two side sizes and $m$ records $(i,u,v,c)$ with distinct natural-number identifiers $i$, in-range endpoints $u,v$ and arbitrary real weights $c$. Parallel edges, isolated vertices, unequal side sizes and an empty list are allowed.

| Quantity | Guarantee for one execution |
|---|---|
| First answer | `none` exactly when there is no perfect matching. Otherwise the answer is a minimum-cost perfect matching of original records. |
| Second answer | A maximum-weight matching of original records over all cardinalities, including zero. |
| Operations $T$ | $T\le C(1+m^{1+\varepsilon})$ on the original input. |
| Scalar trace | At most $3T$ entries. Numeric arguments and results, comparison arguments, array indices and loop counters are included. |
| Rational input | Embedding the input into the reals gives the embedded rational answers. One rational list represents the scalar trace for every initial scratch state. |
| Length of a reduced rational in the trace | At most $C(B+1)^{10}$ bits. |
| Sum over the trace | At most $C(B+1)^{11}$ bits, counting each occurrence. |

[`Bits.inputBits`](../../BitBound/Input.lean) counts the binary digits of both side sizes and, for each edge, its identifier, endpoints, absolute reduced numerator and positive denominator, plus one sign bit. Zero has one digit. This defines $B$. A trace entry uses one sign bit and the digits of its absolute reduced numerator and positive denominator.

[`Interface.rational_run`](../../Tests/Interface.lean#L162) also bounds the encoded answers by $4B$ bits. A field of $d$ binary digits receives a prefix of $d-1$ ones and a zero. Every record adds a sign and a continuation bit. Each present list ends with a zero, and one bit tags the optional answer. Each list uses a subset of the input records without repetition. Removing the two side sizes leaves at most $B-2$ bits of input fields per list, so both lists together use at most $4(B-2)+3\le4B$ bits. This corollary counts a representation of the answers. Serialization time, floating-point error and running time in bit operations are outside the result.

## Follow the proof in Lean

[`Code`](../../WeightedMatching/Code.lean) gives the syntax and evaluator for pure programs. [`Cmd`](../../WeightedMatching/RAM/Code.lean) adds state and single-cell array access. Each instruction operates on individual scalars or references. A division costs two steps for the zero test and the selected operation. Lists are scanned one cell at a time. Searches, filtering, merging and recovery are programs with their own bounds. The language has no instruction to evaluate an arbitrary mathematical function, compare whole vectors or initialize a whole array in one step. [`Cmd.trace`](../../BitBound/Trace.lean) observes the chosen evaluation path for the length proof. The program need not retain this history.

| Part of the argument | Where to inspect it |
|---|---|
| Reduce both objectives to feasible simple instances | [Driver](../../Near/Driver.lean), [Free](../../Near/Free.lean) and [Adjust](../../Near/Adjust.lean) cover the two calls, the mirror construction, parallel edges and reconstruction. |
| Select the branch | [Dispatch](../../BinaryNear/Dispatch.lean), [Test](../../Near/Test.lean) and [Quick](../../BinaryNear/Quick.lean) give the size test, its cost, eventual success and the small-instance bound. |
| Preserve the optimal face | [Seed](../../Near/Seed.lean), [Family](../../Near/Family.lean), [Tight](../../BinaryNear/Tight.lean) and [Reduce](../../BinaryNear/Reduce.lean#L26) establish `P.certified`. Every retained edge satisfies a common price-difference identity, even if no optimal matching uses it. |
| Isolate with binary costs | [TrialCode](../../BinaryNear/TrialCode.lean) and [UnionCode](../../BinaryNear/UnionCode.lean) account for testing and merging. [Sparse](../../BinaryNear/Sparse.lean), [Merge](../../BinaryNear/Merge.lean) and [Rounds](../../BinaryNear/Rounds.lean#L24) give the progress bound. |
| Recover original records | [PeelCode](../../Near/PeelCode.lean) and [Restore](../../Near/Restore.lean) maintain column adjacency lists and degree-one rows. |
| Sum the costs | [Account](../../Near/Account.lean#L52), [Process](../../BinaryNear/Process.lean#L93) and [Time](../../BinaryNear/Time.lean) lead to `uniform` and `program_spec`. |
| Bound the same program's scalars | [Certified](../../BinaryNear/Certified.lean#L29) establishes `SafeM`. [Invariance](../../Near/Trace/Invariance.lean) handles the initial store. [Main](../../BinaryNear/Main.lean#L224) combines `trace_bits`, `lift_power` and `sharper_for_plan`. |

The [plan](../../Near/Family.lean#L17) sets $H=16k$, $J=96k$ and $p=4k$. The operation bound has the integral form $T^p\le A_k(m+1)^{p+1}$. Taking $p\varepsilon\ge1$ gives the claimed exponent. For the bit bounds, set $X=\max(B+1,T)$. [`trace_bits`](../../BinaryNear/Main.lean#L224) bounds a value by $(4\cdot4^9+3)X^9$ bits and the sum by $3(4\cdot4^9+3)X^{10}$. Since $m\le B$ and $p\ge 10$, [`lift_power`](../../BinaryNear/Main.lean#L239) bounds $X^a$ by $(A_k+1)^a(B+1)^{a+1}$ for $a=9,10$. This explains both exponents in the theorem.

The weaker [binary-isolation theorem](../../BinaryNear/Main.lean#L61) uses the same construction for $k\ge1$ with a degree-18 bound per scalar. The [alternative theorem](../../Near/Main.lean#L61) uses two reductions and reciprocal primes. It is described in Appendix E of the [detailed Japanese proof](../../docs/near-linear.ja.pdf). The main program uses binary auxiliary costs after the initial reduction on the original weights.

## Interpret the verification records

The reference [versions](versions.txt) list Lean, Lake and nine external dependency revisions. The [build](build.txt) used the external dependencies in a separate directory with no project build products. The [rebuild](rebuild.txt) also completed 2,610 jobs for `BinaryNear` and `Near`. The [default build](default.txt) completed 2,620 jobs including the earlier libraries. The [hashes of 712 compiled files](compiled.sha256) document the comparison of the reference builds. Other environments can produce different bytes. The [earlier source inventory](upstream-proof.sha256) is retained for provenance.

[`Tools/Replay.lean`](../../Tools/Replay.lean) traverses the target's dependencies. It excludes `BitBound.Proof` and `Near.Proof` metaprograms and `unsafe` or `partial` declarations only after checking that the target does not depend on them. It rejects project axioms and direct uses of `sorryAx` in the declarations it replays. Starting with the imported external modules, it resubmits project declarations in dependency order via `Lean.Kernel.Environment.addDeclCore`. It checks types and values against the originals, including the constructors and recursors regenerated by the kernel. This check trusts the same Lean kernel and the imported external libraries. It does not replay Lean or mathlib itself.

| Reference run | Binary costs, main result | Reciprocal primes, alternative |
|---|---:|---:|
| Project modules imported | 704 | 694 |
| Project declarations rechecked | 19,596 | 19,203 |
| Project declarations reachable from the target | 15,439 | 15,154 |
| Modules containing reachable declarations | 664 | 654 |
| Statements and axiom reports | [Audit](binary-audit.txt) | [Audit](near-audit.txt) |
| Kernel replay | [Record](binary-kernel.txt) | [Record](near-kernel.txt) |
| Declaration inventory | [TSV](binary-dependencies.tsv) | [TSV](near-dependencies.tsv) |

Both target theorems use only `propext`, `Classical.choice` and `Quot.sound`. Each TSV row gives the module, declaration and a Boolean indicating reachability from the target. There is no header. A `false` entry was still replayed. For instance, [`binary_costs`](../../BinaryNear/Main.lean#L17) independently states that every test cost is zero or one.

To reproduce the inventories after building both libraries, copy each `dependencies.tsv` before running the next command. Sort rows before comparing if the emission order differs.

~~~sh
lake env lean --run Tools/Replay.lean --binary --dependencies
cp dependencies.tsv binary-dependencies.tsv
lake env lean --run Tools/Replay.lean --near --dependencies
cp dependencies.tsv near-dependencies.tsv
~~~

## Additional checks

These files use the libraries as clients. The integrated theorem does not import the tests.

- [Interface report](interface.txt) checks the axiom dependencies of [`edge_list` and `rational_run`](../../Tests/Interface.lean).
- [Support report](support.txt) covers [`BySupport.both_scales`](../../Tests/Support.lean#L216). For $d$ distinct endpoint pairs, each simple instance has at most $4d$ edges. The bound is $O_k(1+m+d^{1+\delta})$ when $4k\delta\ge1$. Using $d\le m$ and $d\le\min(m,n)^2$ gives $O_k(1+m\min(m,n)^\varepsilon)$ when $2k\varepsilon\ge1$. Every positive $k$ also gives $O_k(1+m\sqrt n)$.
- [Branch report](branches.txt) covers [`filtering`, `both` and `unbounded`](../../Tests/Branches.lean). One sufficiently large level supports all eligible subinstances, including the cost of the size test. Both optimization calls take the dynamic branch on inputs with sufficiently large matchings. Such inputs exist at arbitrarily large sizes.
- [Rational tests](examples.txt) use [BinaryChecks](../../Tests/BinaryChecks.lean). For $4m\le2^{7600}$ a lemma identifies the specialized real run with the full run, including final store and time. The rational test program checks 786 instances at each of $k=1,3$ with two initial stores, for 3,144 runs compared with exhaustive enumeration.
- [Isolation tests](isolation.txt) use [Isolation.py](../../Tests/Isolation.py). The test replaces the reduction by enumeration and price computation. Of 262,420 small weighted graphs, 237,313 were feasible. The test checked optimality and uniqueness in 14,003 isolation cases, including cases with edge deletions.

The small examples exercise the implementation on concrete data. The asymptotic result follows from the general Lean proof, including the large branch.

## Offline reading

The [source index](../../NearProofIndex.html) embeds the source text for offline navigation. To regenerate it, run these commands in a working copy. The index is independent of the kernel replay.

~~~sh
lake build BinaryNear Near
lake env lean --run Tools/Index.lean > /tmp/weighted-matching-refs.tsv
python3 scripts/proof-index-near.py /tmp/weighted-matching-refs.tsv
~~~

The [Japanese notes](README.ja.md) also describe how to regenerate the [short Japanese proof](../../docs/short-proof.ja.pdf) and the [detailed version](../../docs/near-linear.ja.pdf).
