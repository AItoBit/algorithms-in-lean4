# Topic 20 · The Heap Abstract Data Type

[Functional Programming with Haskell — Topic 20 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-20.html)

A leftist heap keeps the least key at the root and a short path along the right children. For example, `Heap.ofList [6,1,4,8]` has rank 2 and preorder traversal `[1,4,8,6]`.

## What Lean checks

- `Heap.valid` tests heap order. `Heap.Leftist` separately requires correct stored ranks and the shorter branch on the right. `rank_correct` proves that the stored rank equals the shortest distance to an empty subtree.
- Merging, inserting and removing the minimum preserve the corresponding invariants. `items_merge` tracks multiplicity. `minimum_is_least` and `minimum_le_next` justify extracting the keys in increasing order with ties allowed.
- `Heap.same?` compares sorted traversals. Its proposition `Heap.Same` means that the traversals are permutations. This equality ignores shape and preserves repeated keys. Lean's structural equality also compares ranks and children.
- The priority queue in §4 packages a heap with both invariant proofs. All seven priority queue laws hold. Empty observations and removals use `none`. For the list-based implementation, see [Topic 16](../Topic%2016%20-%20The%20Priority%20Queue%20Abstract%20Data%20Type/).

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe heap_tests
lake env lean Audit.lean
```

[Heaps.lean](Heaps.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 20). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 20](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-20.html). The original lecture notes are available in Spanish.
