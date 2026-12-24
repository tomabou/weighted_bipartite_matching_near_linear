# Strongly Polynomial Weighted Bipartite Matching in $O_\varepsilon(m^{1+\varepsilon})$ Operations by Binary Isolation

**Kazuki Matoya** · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](BinaryNear/Main.lean#L312) · [Proof map](docs/proof-map.md) · [Verification](verification/near/README.md) · [日本語](README.ja.md)

For every fixed $\varepsilon>0$, one deterministic program takes the two side sizes and a list of $m$ numbered edges with arbitrary real weights. It computes both answers in **$O_\varepsilon(1+m^{1+\varepsilon})$ unit-cost operations**.

| Output | Guarantee |
|---|---|
| Minimum-cost perfect matching | Returns original edge records, or `none` exactly when a perfect matching is impossible. |
| Maximum-weight matching | Maximizes total weight over all cardinalities, including zero. |

Parallel edges, ties, negative costs, isolated vertices, unequal sides and empty inputs are allowed. Identifiers are distinct natural numbers. Endpoints are in range. The program fixes the recursion depth before it receives any input.

## Main theorem

[`WM.weighted_bipartite_matching_strong`](BinaryNear/Main.lean#L312) connects the answers, operation count and rational bit bounds to the same [costed program](BinaryNear/Time.lean#L55). The time bound is independent of the weights and of their separation. The answers, charge and ordered arithmetic trace are independent of the initial scratch contents.

For rational data of binary length $B$, the trace contains at most $3T$ numbers, where $T$ is the charge. Reduced numerator, positive denominator and sign together take $O_\varepsilon((B+1)^{10})$ bits per number. Counting all occurrences gives $O_\varepsilon((B+1)^{11})$ bits in total. The [rational evaluation theorem](Tests/Interface.lean#L162) also bounds the two encoded answers together by $4B$ bits.

The model counts scalar arithmetic and comparisons, natural index operations, reference operations and individual array accesses. The cost of composite operations is derived from this syntax. The exponents count operations with exact arithmetic. Bit-operation time, floating-point error and machine-level implementations are outside the theorem.

## What changes from the earlier algorithm

The [earlier paper](https://hexagonmath.org/2612.05948v2) used two unweighted matching searches. Here a demand initialization removes the first one. Repeated filtering at binary costs removes the second one. Each filter expresses every surviving cost as a price difference, even on edges in no perfect matching. A block of residue tests rules out short cycles after contracting a surviving forest. At most three quarters of the edges outside the forest remain outside it after the merge scan.

The bounds are asymptotic. With $k\ge3$ and $4k\varepsilon\ge1$ the program satisfies $T^{4k}\le A_k(m+1)^{4k+1}$. Its constants can be very large. Every feasible simple subproblem with at most $2^{7600}$ edges uses the elementary augmenting path branch. The [branch results](Tests/Branches.lean) also give arbitrarily large inputs using the dynamic branch for both objectives. The [support bound](Tests/Support.lean#L216) separates the linear scan cost from the cost on distinct endpoint pairs.

## Verify the proof

From the repository root use Git, Bash and [elan](https://github.com/leanprover/elan). The toolchain pins Lean 4.24.0, and `lake-manifest.json` pins Mathlib and its dependencies. The cache command needs network access on a fresh checkout.

~~~sh
bash scripts/cache.sh
bash verify-binary.sh
~~~

The [reference replay](verification/near/binary-kernel.txt) rechecked 19,596 project declarations in the Lean kernel. The main theorem reaches 15,439 of these from 664 modules. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [verification guide](verification/near/README.md) for the trust boundary and supplemental tests.

| Optional command | Purpose |
|---|---|
| `sha256sum --check --quiet PROOF-SHA256SUMS` | Check the proof inputs identified in the paper. |
| `sha256sum --check --quiet SHA256SUMS` | Check the full release before regenerating files. |
| `bash verify-examples.sh` | Run the rational test cases and the independent small-graph experiment. |
| `bash verify-near.sh` | Check the separate two-pass construction in Appendix E of the detailed Japanese notes. |
| `bash verify.sh` | Check the predecessor theorem in the retained libraries. |

## Read and reproduce

- [Paper and build instructions](paper/README.md) · [Theorem by theorem](docs/proof-map.md) · [Source index](NearProofIndex.html), which opens locally after download.
- [Short Japanese proof](docs/short-proof.ja.pdf) · [Detailed Japanese notes](docs/near-linear.ja.pdf), with additional implementation arguments and the alternative construction.
- The base is [`tomabou/bi_matching_strong` at `d7a6045`](https://github.com/tomabou/bi_matching_strong/tree/d7a60450574ab857397865a1bceada6787fdeb0a). The earlier libraries `WeightedMatching/` and `BitBound/` are included. `Near/` and `BinaryNear/` contain the new development.
- The [citation file](CITATION.cff) describes the manuscript. When citing a proof check, also give the Git revision or the digest of [PROOF-SHA256SUMS](PROOF-SHA256SUMS). The manuscript discloses the use of AI assistance.
