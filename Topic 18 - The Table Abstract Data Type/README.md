# Topic 18 · The Table Abstract Data Type

[Functional Programming with Haskell — Topic 18 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-18.html)

A table associates keys with values. The same four laws are checked for functions, association lists and bounded arrays. Table equality in `TableOps.Same` means that lookups agree at every key.

## What Lean checks

- A later write to the same key takes precedence. Writes to distinct keys commute. A write to a writable key can be read back and preserves the values at all other keys.
- `FunctionTable` and `AssocTable` use the first occurrence of a repeated key. The lecture's pair-removal comparison agrees with permutation on duplicate-free lists, including tables built by the generator. Repeated identical pairs can break reflexivity, so the comparison is exposed as `samePairs`.
- `BoundedArray` keeps its bounds after a write. A single write outside the interval leaves the array unchanged. A batch with an invalid key returns `none`. For repeated array keys, the last write wins.
- `Ix` supports inclusive ranges and zero-based offsets, including rectangular products. The examples cover squares, a character vector, a multiplication matrix, Fibonacci numbers, accumulation and histograms. Both histogram implementations are proved to return the occurrence count at each in-range index.

## An example with a missing value

The input `[(4,89),(1,90),(2,67)]` has bounds `(1,4)` by the minimum and maximum rule in §3.3. Index 3 is in range but has no initial value. Its lookup returns `none`, and writing to it succeeds. Index 5 is outside the array. This corrects the bounds printed in the notes and explains why read-after-write requires an in-range key for arrays.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe table_tests
lake env lean Audit.lean
```

[Tables.lean](Tables.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 18). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 18](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-18.html). The original lecture notes are available in Spanish.
