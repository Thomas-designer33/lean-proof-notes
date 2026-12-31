# Checking A403651 and RealBound

Use the official Lean 4.37.1 distribution. Work in the directory containing this file. A few machines use a different default shell for redirection. Use PowerShell 7.4 or later, or a POSIX shell, for the binary export commands.

## Integer results without external dependencies

```sh
lean -j14 -DwarningAsError=true A403651.lean
```

For kernel replay and independent checking of the integer proof, use verification.txt. The project uses the convention that sequence 0 is the first element. The theorem index_iff equates membership of a prefix with an inequality on its rank.

## Real powers and asymptotics

Use Git and Lake. The supplied manifest pins mathlib v4.37.1 and its dependency revisions. The first run can fetch several gigabytes of library artifacts. Check available space first. Lake and the cache tool may also write to a user cache directory by default.

```sh
lake update
lake build +A403651:olean
lake env lean -j14 -DwarningAsError=true -o .lake/build/lib/lean/RealBound.olean RealBound.lean
lake env leanexport RealBound -- Greedy.real_bounds Greedy.exact_order Greedy.conjectured_error > RealBound.export
leanchecker --from-export RealBound.export
nanoda_bin RealBound-nanoda.json
```

The integer proof and the real corollary were checked with the pinned packages available locally. The two Lake elaboration commands were also run with package paths redirected to those local checkouts. The published manifest contains public Git URLs only. A fresh network download by Lake on a second machine was not tested. If there is a cache miss, the upstream mathlib cache tool supports fetching just the Mathlib modules imported at the top of RealBound.lean.

## Interpreting the checks

Each record names the exported target declarations. Each independent check includes the transitive dependencies of those targets. The two totals overlap. The permitted logical axioms are propext, Classical.choice and Quot.sound. Local checks do not establish priority or peer review.
