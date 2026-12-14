# Topic 16 · The Priority Queue Abstract Data Type

[Functional Programming with Haskell — Topic 16 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-16.html)

The smallest value has highest priority. For example, `PriorityQueue.ofList [3,1,7,2,9]` prints `CP [1,2,3,7,9]`. Inserting another 3 keeps both copies.

## What Lean checks

- The seven laws in §1.2 hold for queues over a decidable linear order. Insertion commutes. Once `x` has been inserted, inserting `y ≥ x` leaves the first value unchanged and commutes with removing that value.
- `first?` and `rest?` return `none` on an empty queue. Insertion passes equal values before placing the new one.
- `valid_iff` proves that comparing adjacent values checks the order of every pair. Insertion, removal and the list generator preserve the invariant. `first_is_minimum` proves that the first value of a valid nonempty queue is a minimum.
- `ofList_perm` proves that the generator preserves all multiplicities. Tests also compare the output to merge sort.

The heap implementation from §2.2 is covered in [Topic 20](../Topic%2020%20-%20The%20Heap%20Abstract%20Data%20Type/).

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe priority_queue_tests
lake env lean Audit.lean
```

[PriorityQueues.lean](PriorityQueues.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 16). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 16](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-16.html). The original lecture notes are available in Spanish.
