# Topic 19 · The Binary Search Tree Abstract Data Type

[Functional Programming with Haskell — Topic 19 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-19.html)

The binary search tree stores each key once. A key in the left subtree must be smaller than its parent, and every key in the right subtree must be larger. `valid_iff_sorted` characterizes this invariant by a strictly increasing inorder traversal.

## What Lean checks

- `ofList` inserts from right to left. Its inorder traversal is the input with duplicates removed and the remaining values sorted.
- `fromSorted` splits at the upper median. It preserves the input list under inorder traversal and gives a valid search tree for strictly increasing inputs. `height_fromSorted_le` proves that its height is minimal even when compared with any tree containing at least as many nodes.
- Insertion and deletion preserve validity. When both children are present, deletion extracts the successor and removes it in one descent. `erase_insert` proves the structural identity `erase x (insert x t) = erase x t` from §1.2, restoring the missing first argument in the test in §3.3.
- Membership agrees with the inorder traversal on valid trees. `minimum?` returns `none` on an empty tree. On a nonempty valid tree, the result belongs to the tree and bounds all keys from below.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe tree_tests
lake env lean Audit.lean
```

[SearchTrees.lean](SearchTrees.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 19). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 19](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-19.html). The original lecture notes are available in Spanish.
