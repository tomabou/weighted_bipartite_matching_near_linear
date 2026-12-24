# Reproducing the earlier $O(1+m\sqrt n)$ proof

For the current paper, follow the [near-linear verification guide](near/README.md) and run `bash verify-binary.sh`. The records below concern [the earlier theorem](../BitBound/Main.lean#L42). The current default `lake build` also builds both near-linear libraries.

[Japanese verification notes](README.ja.md) · [Theorem](../BitBound/Main.lean#L42) · [Program](../WeightedMatching/Main.lean#L17) · [Test cases](../Tests/Checks.lean)

Run the following in Bash from a fresh checkout with Git and elan. The dependency cache is optional. A first build without the cache may take substantially longer.

```sh
export LEAN_NUM_THREADS=4
bash scripts/cache.sh
bash verify.sh
```

The build and replay were tested on Linux with 16 GiB of memory. Allow tens of minutes for an uncached project build with prebuilt dependencies. The replay process used about 6.2 GiB of resident memory in a reference run. These figures describe the proof checker. The time projection inside the theorem counts arithmetic and comparison operations of the matching program.

## Recorded checks

| Record | What it establishes |
|---|---|
| [versions.txt](versions.txt) | Versions of Lean, Lake and the nine Git dependencies pinned by the manifest |
| [build.txt](build.txt) | A project build from source using external dependency caches, 2,494 jobs |
| [audit.txt](audit.txt) | The theorem statements and axiom dependencies reported by [Audit.lean](../Audit.lean) |
| [replay.txt](replay.txt) | 19,269 declarations rechecked, with 16,029 declarations from 656 modules reachable from the full theorem |
| [core.txt](core.txt) | Separate replay of 16,770 declarations for the arithmetic bound without the numerical certificate library |
| [dependencies.tsv](dependencies.tsv) | Module, declaration name and reachability from the full theorem, including generated declarations |
| [checks.txt](checks.txt) | Branch lemmas and rational checks against exhaustive enumeration |

The logs record reference runs. Scheduling, elapsed times and declaration order can differ. For individual checks use

```sh
lake build
lake env lean Audit.lean
lake env lean --run Tools/Replay.lean --core
lake env lean --run Tools/Replay.lean --dependencies
lake env lean --run Tests/Checks.lean
```

The optional `--dependencies` flag writes `dependencies.tsv` in the current directory. Sort rows before comparing if the order differs. The normal [verification script](../verify.sh) runs the full replay once without flags.

## Trust and scope

The [replay tool](../Tools/Replay.lean) traverses the proof dependencies, rejects unfinished proofs, custom axioms and logical dependencies on the generator, then resubmits project declarations in dependency order in an environment containing only the external imports. It uses the same version of the Lean kernel and trusts the imported Lean and mathlib dependencies. It also rechecks auxiliary declarations outside the dependency closure of the integrated theorem. The main theorem's axiom list is `propext`, `Classical.choice` and `Quot.sound`.

The two earlier libraries comprise 664 Lean files. Two root files contain imports only, and five modules implement certificate generation. Of the 657 modules with logical declarations, the [adjacency-list corollary](../WeightedMatching/Adjacency.lean) is the only one outside the closure of the full theorem. The [offline index](../ProofIndex.html) displays 8,605 source entries in this snapshot. Kernel counts include additional declarations such as constructors, recursors, equation lemmas and 1,987 generated subproofs. The HTML is a static snapshot. Editing Lean files does not regenerate it.

[Checks.agreement](../Tests/Checks.lean) proves equality of runs over the reals, including the final store and cost, for the small specialization whenever $4m\le2^{7600}$. Numerical tests instantiate that specialization with rational arithmetic. They cover ten individual cases, 256 four-state assignments on a two-by-two graph and 512 edge supports on a three-by-three graph. Each input uses two initial scratch states. The comparison procedure enumerates all subsets and checks feasibility and both optimum values. It runs outside the charged matching program. The general proof covers the dynamic branch. `Checks.large` and `Checks.unbounded` show that the size tests eventually pass and that arbitrarily large feasible simple examples exist.

## Identifying this version

From the repository root, on Linux, run

```sh
sha256sum --check --quiet PROOF-SHA256SUMS
sha256sum PROOF-SHA256SUMS
sha256sum --check --quiet SHA256SUMS
```

These commands check the current release. The [earlier proof inventory](near/upstream-proof.sha256) records the files used for the original result. Hashes identify a snapshot and are independent of the proof's logical validity.
