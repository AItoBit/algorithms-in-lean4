# Topic 24 · Dynamic Programming

[Functional Programming with Haskell — Topic 24 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-24.html)

The common idea is to fill a table in an order that makes every dependency available. `dynamic_get` describes each entry. The induction rule `dynamic_spec` lets a proof relate the table to a recursive specification.

| Problem | Computation and proof |
| --- | --- |
| Fibonacci | Direct recursion, tabulation and an on-demand stream of consecutive pairs agree at every index. |
| Matrix-chain multiplication | The table and divide-and-conquer recursion return the same plan. Its cost is attainable and minimal among all parenthesizations described by `Feasible`. Ties favor the leftmost split. |
| All-pairs shortest paths | Floyd–Warshall reconstructs routes. Each stage returns valid minimum-cost routes for the inductive path relation `Allowed`, which permits intermediate vertices up to that stage. |
| Traveling salesman | Held–Karp stores remaining vertices in a bit mask. Each step clears the visited vertex. A successful result is a minimum-cost tour under `Tour`, starting and ending at the last vertex. |

## Worked examples

For dimensions `[30, 1, 40, 10, 25]`, the best plan is `A1 × ((A2 × A3) × A4)`. It takes **1,400** scalar multiplications. The three products cost 400, 250 and 750. The tests enumerate all five parenthesizations, correcting the value 1,040 in section 3.4 of the lecture. Splitting at `k` gives the disjoint intervals `[i, k]` and `[k+1, j]`.

The six-vertex example has an optimal tour **6 → 4 → 1 → 3 → 2 → 5 → 6** of cost **20**. The tests also check all 15 unordered vertex pairs and compare small generated tours with exhaustive enumeration.

Vertices start at 1. Edge costs are natural numbers, `none` denotes a missing edge and `some 100` is an actual cost. The Floyd–Warshall proof uses the staged path relation throughout. Equivalence with an independent definition of arbitrary graph walks is outside its scope.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe dp_tests
lake env lean Audit.lean
```

[DynamicProgramming.lean](DynamicProgramming.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 24). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 24](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-24.html). The original lecture notes are available in Spanish.
