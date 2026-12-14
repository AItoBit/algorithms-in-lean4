# Topic 23 · Top-Down Algorithm Design Techniques

[Functional Programming with Haskell — Topic 23 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-23.html)

This chapter applies four design techniques to sorting, search and optimization. The executable examples include the 92 solutions of the eight-queens problem and a legal 20-move path for the lecture's sliding puzzle.

| Technique | Implementation and verified properties |
| --- | --- |
| Divide and conquer | Both merge sort and quicksort return a sorted permutation, including repeated values. Subproblems have decreasing rank. |
| State-space search | Depth-first search finds precisely the paths that first reach a goal within its depth limit. The proofs cover queen placement and knapsack feasibility. The chosen knapsack candidate has maximum value among generated candidates. |
| Best-first search | Insertion preserves the priority order. Reported puzzle solutions use legal moves and reach the target. |
| Hill climbing | Coin change returns permitted denominations with the requested total. Prim's result has the required edge count and uses input edges. |

The knapsack allows repeated items, uses exact rational values and checks for positive weights and nonnegative values. Ties follow the ordering of the source tuples. Prim reads the first matching parallel edge. Budgeted searches preserve pending work when the limit is reached. The proofs do not establish a shortest puzzle path, a globally minimum coin count or the general optimality of the Prim implementation.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe top_down_tests
lake env lean Audit.lean
```

[TopDown.lean](TopDown.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 23). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 23](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-23.html). The original lecture notes are available in Spanish.
