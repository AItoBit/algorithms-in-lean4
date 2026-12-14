# Topic 26 · Programming Fractals with Haskell and Gloss

[Functional Programming with Haskell — Topic 26 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-26.html)

Explore six recursive pictures at levels **0 through 6**. The gallery starts with the trunk and the first two branching steps. Change the level to compare how quickly the six drawings grow. The dragon curve is a solution to the exercise at the end of the lecture.

## Open the gallery

Download [gallery.html](gallery.html) or open the copy in a local checkout. The file runs offline in a browser. To regenerate it from this directory, run `lake exe fractal_tests --gallery`.

## What Lean checks

The primitive counts hold for every natural depth `n`. The finite range in the viewer keeps the drawings practical to display.

| Drawing | Number of primitives at depth n | At depth 6 |
| --- | --- | ---: |
| Five-branch tree | 1 + 5 + ⋯ + 5ⁿ | 19,531 |
| Tree with changing color | Same as the plain tree | 19,531 |
| Koch curve | 4ⁿ | 4,096 |
| Koch snowflake | 3 × 4ⁿ | 12,288 |
| Sierpiński triangle | 3ⁿ | 729 |
| Dragon curve | 2ⁿ | 64 |

A recursive layer stores a child and a list of transformations. The SVG renderer can reuse that child. The tests independently expand the copies and compare their counts with the formulas. The proofs establish structural counts. Coordinates and colors use floating-point arithmetic.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe fractal_tests
lake env lean Audit.lean
```

[Fractals.lean](Fractals.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 26). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 26](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-26.html). The original lecture notes are available in Spanish.
