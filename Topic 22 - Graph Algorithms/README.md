# Topic 22 · Graph Algorithms

[Functional Programming with Haskell — Topic 22 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-22.html)

The chapter implements directed and undirected weighted graphs using adjacency vectors and matrices. Both expose a common graph interface. Supply a duplicate-free list of vertices containing all endpoints, in ascending order for the endpoint comparison in §3.3. Weights can be zero. A missing edge has weight `none`. For parallel assignments the vector looks up the first matching edge and the matrix retains the last.

## Traversals and spanning trees

- Lean proves that the two depth-first traversals agree. For a graph's vertex enumeration without duplicates, DFS and BFS visit exactly the reachable vertices, with no repetitions.
- `Cut.safe_edge` proves the exchange theorem in §3 for integer weights. A minimum crossing edge can extend the chosen edges when some minimum spanning tree already contains them and none crosses the cut.
- `Graph.kruskal_size` and `Graph.prim_size` prove the number of edges in a successful result. The programs report failure on disconnected inputs. Tests check spanning and equal total weight on 100 connected graphs with edges. The general optimality of the two executable implementations is not proved here.

## A boundary case for the property test

`singleton_loop_counterexample` proves that §3.3 fails if loops on a one-vertex graph are allowed. The graph is connected and has an edge, but the two trees have no edges, so collecting their endpoints gives the empty list. `generate_loop_free` shows why the lecture's generator never produces that counterexample.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe graph_tests
lake env lean Audit.lean
```

[Graphs.lean](Graphs.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 22). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 22](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-22.html). The original lecture notes are available in Spanish.
