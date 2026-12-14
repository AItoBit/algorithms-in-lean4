# Topic 17 · The Set Abstract Data Type

[Functional Programming with Haskell — Topic 17 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-17.html)

A set is determined by its members. The three representations illustrate how a storage choice changes insertion, equality and display.

| Representation | Display after inserting the example from right to left | Equality |
| --- | --- | --- |
| `DuplicateSet` | `{2,5,1,3,7,5,3,2,1,9,0}` | Mutual inclusion |
| `DistinctSet` | `{7,5,3,2,1,9,0}` | Mutual inclusion |
| `OrderedSet` | `{0,1,2,3,5,7,9}` | Structural comparison |

## What Lean checks

`SetModel.laws` derives the eight properties of §3.3 from a membership specification. Each implementation proves that specification and the laws. The erase-after-insert theorem covers equal and unequal keys. For membership after insertion, Lean checks the full equation `contains y (insert x s) = (decide (x = y) || contains y s)`, placing the entire disjunction on the right as described in the text.

The duplicate-free implementations carry proofs of their invariants. `OrderedSet.canonical` proves that strictly increasing lists with the same members are identical. `mem_prefix` and `remove_eq_filter` justify stopping early in an ordered list.

## Comparison costs

Let n and m denote the stored list lengths, with constant-time element comparisons.

| Operation | Unordered with duplicates | Unordered without duplicates | Ordered without duplicates |
| --- | --- | --- | --- |
| Empty or emptiness check | O(1) | O(1) | O(1) |
| Insert | O(1) | O(n) | O(n) |
| Erase or membership | O(n) | O(n) | O(n) |
| Equality | O(1 + nm) | O(1 + nm) | O(1 + min(n,m)) |

The `Cost` namespace models element comparisons. The proofs bound search by n, mutual inclusion by 2nm, and structural comparison by min(n,m). The table summarizes algorithmic costs under this model. It does not measure compiled runtime or allocation.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe set_tests
lake env lean Audit.lean
```

[Sets.lean](Sets.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 17). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 17](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-17.html). The original lecture notes are available in Spanish under [CC BY-NC-SA 2.5 ES](https://creativecommons.org/licenses/by-nc-sa/2.5/es/).
