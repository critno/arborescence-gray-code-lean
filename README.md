# A Lean 4 proof of path-prescribed Gray listings of rooted out-arborescences

## Statement

Let G be any finite directed multigraph with labelled arcs, let r be a vertex, and let P be any simple directed path starting at r. Suppose there exists a spanning out-arborescence rooted at r. Then there is a list of all spanning out-arborescences rooted at r, each appearing exactly once, whose first member contains P. Between any two consecutive members, exactly one nonroot vertex changes its incoming arc; every other incoming arc is unchanged.

Arc labels are compared, not just ordered endpoint pairs. Parallel arcs with the same tail and head remain distinct. Arbitrary loops and arcs directed into r are permitted in the input graph. There is no hypothesis of strong connectivity, bounded indegree, acyclicity, simplicity, or a supplied decomposition. Only the first tree is constrained by P.

**Read `Explicit.lean` first.** The theorem `Knuth.explicit_listing` gives the conclusion directly in terms of list membership, positions i and i+1, and equality/inequality of selected labels at each head. Its only hypotheses are that P is a simple path from r and that at least one rooted out-arborescence exists. The theorem `Knuth.unrestricted` drops the path requirement and also permits an empty list when there are no such trees.

This is an existence theorem. It does not prescribe both endpoints, claim a cyclic listing, formalize a running-time or space bound, or verify an implementation.

## Correspondence with the manuscript

The main existence result of *Prescribed Starts in a Pivot Gray Code for Directed
Arborescences* is `Knuth.general` in [General.lean](General.lean).
For comparison with the theorem as written in the paper, the expanded statement
`Knuth.explicit_listing` in [Explicit.lean](Explicit.lean) is easier to read:

| In the manuscript | In `Knuth.explicit_listing` |
| --- | --- |
| Finite directed multigraph with distinguishable arcs | `Digraph (Fin nv) (Fin ne)`, with an arc label in `Fin ne` |
| Prescribed simple directed path from the root | `Walk G r y path` and no repeated vertex |
| Every rooted out-arborescence appears exactly once | `L.Nodup` and the membership equivalence with reaching the root by parent steps |
| A single incoming arc changes at the same head | At each pair of consecutive positions, the labels differ at one nonroot vertex and agree at all others |
| The first tree contains the prescribed path | Every label on the path occurs in the first parent map |

The build uses only Lean's bundled libraries. For a short check of the theorem
statements and their transitive axiom dependencies, run
`lake build Knuth` and then `lake env lean Explicit.lean`.
The full clean-build audit below also checks the supporting theorems.

## Reproduction

Use Lean **4.19.0** and Python 3. The only external Lean import is the bundled `Std`; Mathlib is not required.

```sh
lean --version
python3 verify-continuation.py
```

The script builds every local Lean module in topological order with a fresh temporary directory as its Lean search path. A separate Lean invocation uses `Lean.collectAxioms` on all locally defined theorem declarations. It fails if any theorem depends on an axiom outside `propext`, `Classical.choice`, `Quot.sound`. The reported count includes generated auxiliary theorems.

To inspect the declarations interactively or from Lake:

```sh
lake build Knuth
lake env lean Explicit.lean
```

Running Lean on `Knuth.lean` alone is insufficient: that module states the target proposition but is not the final proof.

## What to inspect

1. **Model.** In `Knuth.lean`, the graph consists of maps from a finite label type to tails and heads. A `ParentMap` chooses a label of the required head for every nonroot vertex. `Valid` says repeated parent steps reach r; `valid_iff_reach` gives the equivalent condition of reachability from r by selected arcs. `RootPath`, `Extends`, `Exchange` and `ListsAll` specify the path, containment, legal moves and listing. `GeneralKnuth` states the target with the hypothesis that P is feasible. `feasible_root_path` shows this follows from existence of any rooted tree and the simple-path condition.
2. **Top-level proof.** In `General.lean`, `Knuth.general : Knuth.GeneralKnuth` is a closed theorem; `Knuth.path_prescribed` unfolds its listing specification. The final proof supplies `Circle.single_entry` to `general_of_single`. No parity oracle or structural decomposition is an assumption of the result.
3. **Reduction.** `BoundedInduction`, `RootPeel`, `Forced`, `Pruning`, `HardCases` and `PathOverlay` reduce a putative counterexample by induction on a vertex count plus an upper bound on the number of trees. `FailureSplit` studies the smaller graph with an extra root arc removed. The row-walk and separator modules construct the actual splices on the two tracks; see `SpineSeparator`, `TwinAlternative`, `OuterNeighbor`, `CrossSeparator`, `NonInitial`, `EvenRows`, and `EvenBlocked`.
4. **Nonspanning maximal path.** `TwoCases` and `ThreeElimination` treat the remaining obstruction with precisely three rows and two off-path vertices. The monotone order of legal assignments on a chain is proved in `ChainOrder`, and the three-layer construction is in `EnumThree` and `Codebook`.
5. **Spanning path, rich suffix.** `Across`, `Heavy`, `CutFrame` and the arm modules identify a fixed prefix and two arms. `BinaryFrame` rules out a third incoming label at the distinguished head by monotonicity of the changed coordinates. `ArmOrders` constructs two listings meeting at a common endpoint. `Gate`, `Rotated`, `GainOrder`, `SplitSlice`, `Weave`, and `AllRows` construct a listing of changing sets of legal assignments by alternating between complementary slices. `MainGate` and `HeavyClosure` decode these assignments into trees and prove `FailureSplit.heavy`.
6. **Spanning path, complementary case.** The reference-arc induction culminates in `Reference.endpoint` in `RefEndpoint`. For a reference ray plus a single cycle, the proof uses `CircleBinary`, `CircleRay`, `CircleCycle` and `CircleContract`. The case of one possible entry vertex is resolved by an exact product in `CircleProduct` and `CircleUnique`. The induction in `CircleInduction` combines the alternatives, using the already-established smaller-instance result, not the target theorem as an assumption.

The older supplementary modules `ParitySeamMulti` and `TrackSwitch` are audited with the rest of the package but are not needed as imports of the final theorem.

## Optional kernel replay

```sh
lake build Knuth
python3 verify-kernel.py
```

This second check gathers the transitive proof dependencies of all local theorem declarations and uses Lean 4.19's `Environment.replay` to recheck them, in module order, over a fresh environment importing only Std. At module boundaries the full checked kernel environment is preserved while the elaborator's local name index is reset, so that private equation lemmas of the same short name in different modules do not collide. New axioms, unsafe declarations and partial declarations are rejected in this proof closure. The script checks that every declaration in the closure, including the final results, is present after replay. This uses the same Lean kernel, not a second proof assistant, and does not check compiler-generated code outside the proof closure.
