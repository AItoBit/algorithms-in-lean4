# Topic 27 · Creating Animations with Haskell and Gloss

[Functional Programming with Haskell — Topic 27 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-27.html)

An animation maps elapsed seconds to a picture. The same Lean expression describes both a frame sampled with `Scene.frame` and the program that draws the scene on a browser canvas. The origin is at the center, positive y points up, and positive angles turn clockwise.

## Open the gallery

Download [gallery.html](gallery.html) or open the copy in a local checkout. The file runs offline in a browser. To regenerate it from this directory, run `lake exe animation_tests --gallery`.

Select a scene, pause playback, drag the time slider or restart at zero. Try the moving circle at 18 seconds to see it reach the center. The viewer respects the browser's reduced-motion preference.

| Scene | Motion |
| --- | --- |
| Rotating square | A 100 × 100 square rotates 60° per second. |
| Moving circle | A red disk of radius 25 moves along `x = 50t − 900`. |
| Expanding circle | The radius is `800 × abs(sin(t / 4))` so it stays nonnegative during contraction. |
| Orbit | Translate the disk 400 units first, then rotate the result 60° per second. |
| Clock | The minute hand turns 0.1° per second and the second hand turns 6° per second. |
| Animated tree | Two smaller copies move in opposite directions at each of seven levels. |
| Fractal clocks | Each of five levels places three smaller rotating clocks around the origin. |

## What Lean checks

Every expanded frame has zero unresolved references. For any time, the tree has **127 branch rectangles** and three background bars. The clock fractal has **363 circles**. The general size formulas hold at every depth. The tests sample all seven scenes at 100 reproducible times, checking the five basic motions and the validity of the expanded drawing data. The browser renderer and floating-point trigonometry are outside the formal proofs.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe animation_tests
lake env lean Audit.lean
```

[Animations.lean](Animations.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 27). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 27](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-27.html). The original lecture notes are available in Spanish.
